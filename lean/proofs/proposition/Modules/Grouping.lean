import Octa

namespace Loss
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

def effect (η : ℝ) (r : V) (b : Option Bool) : Q :=
  match b with
  | none => (1-η) • (1:Q)
  | some s => (η/2) • ((1:Q) + (if s then B r else -B r))

lemma totalW : ∑ a, W a = 1 := by
  have h (i : Fin 3) : ∑ s, W (i,s) = (1/3:ℝ) • (1:Q) := by
    rw [Fintype.sum_bool]
    simp only [W,axis,orient,if_true,Bool.false_eq_true,if_false,negB]
    module
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  rw [Fin.sum_univ_three]
  module

lemma pairClick (i : Fin 3) (x : V) (s : Bool) :
    (∑ b : Bool, if s=sign (i,b) x then T (i,b) x else 0) =
    (q (x i)/6) • ((1:Q) + (if s then B x else -B x)) := by
  rw [Fintype.sum_bool]
  by_cases h : 0 ≤ x i <;> cases s <;> simp [sign,h,T,orient,negB]

lemma totalClick (x : V) (hx : dot x x=1) (s : Bool) :
    (∑ a, if s=sign a x then T a x else 0) = effect eta x (some s) := by
  rw [Fintype.sum_prod_type]
  simp_rw [pairClick, ← Finset.sum_smul]
  unfold effect
  congr 1
  rw [selfDot,Fin.sum_univ_three] at hx
  rw [Fin.sum_univ_three]
  unfold eta q
  linarith

lemma totalT (x : V) (hx : dot x x=1) : ∑ a, T a x = eta • (1:Q) := by
  calc
    _ = (∑ a, if true=sign a x then T a x else 0) +
        (∑ a, if false=sign a x then T a x else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      cases sign a x <;> simp
    _ = _ := by
      rw [totalClick x hx true,totalClick x hx false]
      simp only [effect,if_true,Bool.false_eq_true,if_false]
      module

variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Bool
def guess (r : Fin n → V) (a : A) : Word n := fun y => sign a (r y)
def group (r : Fin n → V) (β : Word n) (H : A → Q) :=
  ∑ a, if β=guess r a then H a else 0

lemma groupSum (r : Fin n → V) (H : A → Q) : ∑ β, group r β H = ∑ a, H a := by
  unfold group
  rw [sum_comm]
  simp

lemma groupSub (r : Fin n → V) (β : Word n) (H K : A → Q) :
    group r β (fun a => H a - K a) = group r β H - group r β K := by
  unfold group
  rw [← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  split <;> simp

lemma groupPos (r : Fin n → V) (β : Word n) (H : A → Q) (h : ∀ a, (H a).PosSemidef) :
    (group r β H).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply Finset.sum_nonneg
  intro a _
  split
  · exact Matrix.nonneg_iff_posSemidef.mpr (h a)
  · exact le_rfl

def clicks (r : Fin n → V) (β : Word n) (y : Fin n) := group r β (fun a => T a (r y))

def E (r : Fin n → V) (β : Word n) (b : Option Bool) (y : Fin n) :=
  match b with
  | none => group r β W - clicks r β y
  | some s => if s = β y then clicks r β y else 0

lemma sumRow (r : Fin n → V) (β : Word n) (y : Fin n) :
    (∑ b, E r β b y) = group r β W := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  cases h : β y <;> simp [E,h]

lemma sumCol (r : Fin n → V) (h : ∀ y, dot (r y) (r y)=1)
    (b : Option Bool) (y : Fin n) : (∑ β, E r β b y) = effect eta (r y) b := by
  cases b with
  | none =>
    simp only [E,clicks,Finset.sum_sub_distrib,groupSum,totalW,totalT _ (h y),effect]
    module
  | some s =>
    rw [← totalClick _ (h y) s]
    have expand (β : Word n) : E r β (some s) y =
        ∑ a, if s = β y then (if β=guess r a then T a (r y) else 0) else 0 := by
      by_cases e : s=β y <;> simp [E,e,clicks,group]
    simp_rw [expand]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    have e (β : Word n) :
        (if s = β y then (if β=guess r a then T a (r y) else 0) else 0) =
        (if β=guess r a then (if s=sign a (r y) then T a (r y) else 0) else 0) := by
      by_cases hb : β=guess r a
      · subst β; simp [guess]
      · simp [hb]
    simp_rw [e]
    simp

lemma feasible (r : Fin n → V) (h : ∀ y, dot (r y) (r y)=1) :
    ∃ (D : Word n → Option Bool → Fin n → Q) (M : Word n → Q),
      let starPart := fun β y => M β - D β none y
      (∀ β b y, (D β b y).PosSemidef) ∧
      (∀ y, (∑ β, ∑ b, D β b y) = 1) ∧
      (∀ β y, (∑ b, D β b y) = M β) ∧
      (∀ b y, (∑ β, D β b y) = effect eta (r y) b) ∧
      (∀ β y, (starPart β y).PosSemidef) ∧
      (∀ β y (s : Bool), D β (some s) y = if s = β y then starPart β y else 0) := by
  have hp (β : Word n) (y : Fin n) : (clicks r β y).PosSemidef :=
    groupPos _ _ _ (fun a => Tpos a (h y))
  refine ⟨E r,fun β => group r β W,?_,?_,sumRow r,sumCol r h,?_,?_⟩
  · intro β b y
    cases b with
    | none =>
      simp only [E,clicks,← groupSub]
      exact groupPos _ _ _ (fun a => Npos a (h y))
    | some s =>
      simp only [E]
      split
      · exact hp _ _
      · exact PosSemidef.zero
  · intro y
    simp_rw [sumRow,groupSum,totalW]
  · intro β y
    simpa [E] using hp β y
  · intro β y s
    simp [E]

end
end Loss
