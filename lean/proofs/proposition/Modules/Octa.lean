import Mathlib

-- Bloch matrix lemmas adapted from ElonSG, CC12, under CC BY 4.0.
-- https://github.com/lean4human/L4H-20261211-222229-CC12-SharpUniformEfficiencyForLossyQubitMeasurements/blob/7f255db4c0211def8cc8c9c9dc0f32538a58fcdc/lean/proofs/proposition/Modules/Bloch.lean
-- https://creativecommons.org/licenses/by/4.0/
-- Removed the previous model, retained the positivity argument and added signed axes.

namespace Loss
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev V := Fin 3 → ℝ
abbrev Q := Matrix (Fin 2) (Fin 2) ℂ
def dot (x y : V) := ∑ i, x i * y i
def B (x : V) : Q :=
  !![(x 2 : ℂ), (x 0 : ℂ) - (x 1 : ℂ) * Complex.I;
     (x 0 : ℂ) + (x 1 : ℂ) * Complex.I, -(x 2 : ℂ)]
def P (x : V) : Q := (1/2:ℂ) • ((1:Q) + B x)
lemma selfDot (x : V) : dot x x = ∑ i, x i^2 := by simp [dot,sq]
lemma negB (x : V) : B (-x) = -B x := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [B] <;> ring
lemma subB (x y : V) (a b : ℝ) : B (a • x - b • y) = (a:ℂ) • B x - (b:ℂ) • B y := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [B] <;> ring
lemma herm (x : V) : (B x)ᴴ = B x := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [B] <;> ring
lemma sqB (x : V) : B x * B x = (dot x x : ℂ) • (1:Q) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [B,dot,Fin.sum_univ_three,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma scale {A : Q} (h : A.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    ((a:ℂ) • A).PosSemidef := h.smul (show (0:ℂ) ≤ (a:ℂ) from Complex.nonneg_iff.mpr ⟨ha,rfl⟩)

lemma cone (a : ℝ) (x : V) (ha : 0 ≤ a) (h : dot x x ≤ a^2) :
    ((a:ℂ) • (1:Q) + B x).PosSemidef := by
  rcases ha.eq_or_lt with he|he
  · subst a
    have hx : x = 0 := by
      funext i
      rw [selfDot] at h
      have hu := single_le_sum (s:=univ) (f:=fun j => x j^2)
        (fun j _ => sq_nonneg _) (mem_univ i)
      change x i = 0
      nlinarith
    have hz : B 0 = 0 := by ext i j : 1; fin_cases i <;> fin_cases j <;> simp [B]
    simpa [hx,hz] using (PosSemidef.zero : (0:Q).PosSemidef)
  let A : Q := (a:ℂ) • (1:Q) + B x
  have hp := (posSemidef_self_mul_conjTranspose A).add
    (scale (PosSemidef.one : (1:Q).PosSemidef) (sub_nonneg.mpr h))
  have ha' : Aᴴ=A := by simp [A,herm]
  have heq : A*Aᴴ + ((a^2-dot x x:ℝ):ℂ) • (1:Q) = ((2*a:ℝ):ℂ) • A := by
    rw [ha']
    unfold A
    simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      sqB, Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
    module
  rw [heq] at hp
  have hm := scale hp (inv_nonneg.mpr (show 0 ≤ 2*a by positivity))
  rw [smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ (by positivity),Complex.ofReal_one,one_smul] at hm
  exact hm

lemma projPos {x : V} (h : dot x x=1) : (P x).PosSemidef := by
  have he := cone 1 x (by norm_num) (by rw [h];norm_num)
  rw [Complex.ofReal_one,one_smul] at he
  simpa [P] using scale he (by norm_num : (0:ℝ) ≤ 1/2)

lemma dotNeg (x : V) : dot (-x) (-x) = dot x x := by simp [dot]

abbrev A := Fin 3 × Bool
def e (i : Fin 3) : V := fun j => if i=j then 1 else 0
def orient (b : Bool) (x : V) : V := if b then x else -x
def axis (a : A) := orient a.2 (e a.1)
def sign (a : A) (x : V) := if 0 ≤ x a.1 then a.2 else !a.2
def q (x : ℝ) := (15+5*x^2)/32
def eta : ℝ := 25/48

lemma qbound (x : ℝ) (h : x^2 ≤ 1) :
    0 ≤ q x ∧ q x ≤ 1 ∧ 2*q x*(1-|x|/4) ≤ 15/16 := by
  have a : |x| ≤ 1 := by nlinarith [sq_abs x]
  have b := mul_nonneg (abs_nonneg x) (mul_nonneg (sub_nonneg.mpr a)
    (show 0 ≤ 3-|x| by linarith))
  unfold q
  rw [← sq_abs x]
  refine ⟨by positivity,by nlinarith [sq_abs x],?_⟩
  linarith

lemma axisDot (a : A) (x : V) :
    dot (axis a) (orient (sign a x) x) = |x a.1| := by
  rcases a with ⟨i,b⟩
  by_cases h : 0 ≤ x i
  · cases b <;> simp [axis,orient,sign,h,abs_of_nonneg h,dot,e]
  · cases b <;> simp [axis,orient,sign,h,abs_of_neg (lt_of_not_ge h),dot,e]

lemma unitOr {x : V} (hx : dot x x=1) (b : Bool) :
    dot (orient b x) (orient b x)=1 := by cases b <;> simp [orient,dotNeg,hx]
lemma unitAxis (a : A) : dot (axis a) (axis a)=1 :=
  unitOr (by simp [dot,e]) _

lemma dist (x y : V) (hx : dot x x=1) (hy : dot y y=1) (t : ℝ) :
    dot ((1/4:ℝ) • x - t • y) ((1/4:ℝ) • x - t • y) =
      1/16 + t^2 - t/2 * dot x y := by
  simp only [dot,Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
  linear_combination hx/16+t^2*hy

def W (a : A) : Q := (1/6:ℝ) • ((1:Q)+(1/4:ℝ) • B (axis a))
def T (a : A) (x : V) : Q := (q (x a.1)/6) • ((1:Q)+B (orient (sign a x) x))

lemma Tpos (a : A) {x : V} (hx : dot x x=1) : (T a x).PosSemidef := by
  have hp := cone 1 _ (by norm_num) ((unitOr hx (sign a x)).le.trans (by norm_num))
  rw [Complex.ofReal_one,one_smul] at hp
  have hh := scale hp (show 0 ≤ q (x a.1)/6 by unfold q; positivity)
  simpa only [T,Complex.coe_smul] using hh

lemma Npos (a : A) {x : V} (hx : dot x x=1) : (W a - T a x).PosSemidef := by
  have he : x a.1 ^ 2 ≤ 1 := by
    rw [selfDot] at hx
    exact (single_le_sum (s:=univ) (f:=fun j => x j^2)
      (fun j _ => sq_nonneg _) (mem_univ a.1)).trans hx.le
  obtain ⟨_,hu,hb⟩ := qbound (x a.1) he
  have hp := cone (1-q (x a.1)) ((1/4:ℝ) • axis a - q (x a.1) • orient (sign a x) x)
    (sub_nonneg.mpr hu) (by
      rw [dist _ _ (unitAxis a) (unitOr hx _),axisDot]
      nlinarith)
  have hg := scale hp (by norm_num : (0:ℝ) ≤ 1/6)
  convert hg using 1
  rw [subB]
  ext i j : 1
  simp [W,T,Matrix.smul_apply,Complex.real_smul]
  <;> ring

end
end Loss
