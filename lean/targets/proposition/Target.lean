import Mathlib

open scoped BigOperators ComplexOrder Matrix MatrixOrder

def wishpool_target_prop : Prop :=
  let QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
  let isUnit := fun (v : Fin 3 → ℝ) => (∑ j : Fin 3, (v j) ^ 2) = 1
  let axisAngle := fun (m r : Fin 3 → ℝ) =>
    Real.arccos (abs (∑ j : Fin 3, m j * r j))
  let hasAperture := fun (n : ℕ) (r : Fin n → Fin 3 → ℝ) (θ : ℝ) =>
    ∃ m : Fin 3 → ℝ, isUnit m ∧
      (∀ y : Fin n, axisAngle m (r y) ≤ θ / 2) ∧
      (∀ u : Fin 3 → ℝ, isUnit u → ∃ y : Fin n, θ / 2 ≤ axisAngle u (r y))
  let pauliCombination := fun (r : Fin 3 → ℝ) =>
    (!![(r 2 : ℂ), (r 0 : ℂ) - (r 1 : ℂ) * Complex.I;
        (r 0 : ℂ) + (r 1 : ℂ) * Complex.I, -(r 2 : ℂ)] : QubitMatrix)
  let lossyEffect := fun (η : ℝ) (r : Fin 3 → ℝ) (b : Option Bool) =>
    match b with
    | none => (1 - η) • (1 : QubitMatrix)
    | some sign =>
      (η / 2) • ((1 : QubitMatrix) +
        (if sign = true then pauliCombination r else -pauliCombination r))
  let jointlyMeasurable := fun (n : ℕ) (r : Fin n → Fin 3 → ℝ) (η : ℝ) =>
    ∃ (E : (Fin n → Bool) → Option Bool → Fin n → QubitMatrix)
      (W : (Fin n → Bool) → QubitMatrix),
      let starPart := fun (β : Fin n → Bool) (y : Fin n) => W β - E β none y
      (∀ β b y, (E β b y).PosSemidef) ∧
      (∀ y, (∑ β : Fin n → Bool, ∑ b : Option Bool, E β b y) = 1) ∧
      (∀ β y, (∑ b : Option Bool, E β b y) = W β) ∧
      (∀ b y, (∑ β : Fin n → Bool, E β b y) = lossyEffect η (r y) b) ∧
      (∀ β y, (starPart β y).PosSemidef) ∧
      (∀ β y (s : Bool),
        E β (some s) y = if s = β y then starPart β y else 0)
  ∀ θ : ℝ, 0 ≤ θ → θ < Real.pi →
    ∀ η : ℝ, 1 / (1 + Real.sin (θ / 2)) < η → η ≤ 1 →
      ∃ (n : ℕ) (r : Fin n → Fin 3 → ℝ), 0 < n ∧
        (∀ y, isUnit (r y)) ∧ hasAperture n r θ ∧ ¬ jointlyMeasurable n r η
