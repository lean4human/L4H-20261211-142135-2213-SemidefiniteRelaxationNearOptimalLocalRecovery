import Mathlib

def wishpool_target_prop : Prop :=
  ∃ factor : ℝ, 1 ≤ factor ∧
    ∀ n m k : ℕ,
      let H := EuclideanSpace ℝ (Fin n)
      let Y := EuclideanSpace ℝ (Fin m)
      let Z := EuclideanSpace ℝ (Fin k)
      ∀ (P : H →ₗ[ℝ] H) (Λ : H →ₗ[ℝ] Y) (Q : H →ₗ[ℝ] Z)
        (y : Y) (ε : ℝ),
        let feasible : Set H := {f | ‖P f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ ε}
        let penalty (c d : ℝ) (f : H) : ℝ :=
          c * ‖P f‖ ^ 2 + d * ‖y - Λ f‖ ^ 2
        let admissible (c d t : ℝ) : Prop :=
          0 ≤ c ∧ 0 ≤ d ∧
            (∀ h : H, ‖Q h‖ ^ 2 ≤ c * ‖P h‖ ^ 2 + d * ‖Λ h‖ ^ 2) ∧
            (∀ (h : H) (s : ℝ),
              0 ≤ c * ‖P h‖ ^ 2 + d * ‖Λ h + s • y‖ ^ 2 +
                (t - d * ‖y‖ ^ 2) * s ^ 2)
        let objective (c d t : ℝ) : ℝ := c * ε ^ 2 + d * ε ^ 2 - d * ‖y‖ ^ 2 + t
        0 < ε → feasible.Nonempty →
        (∀ h : H, P h = 0 → Λ h = 0 → h = 0) →
        ∀ (c d t : ℝ) (u : H),
          admissible c d t →
          (∀ c' d' t' : ℝ, admissible c' d' t' →
            objective c d t ≤ objective c' d' t') →
          (∀ g : H, penalty c d u ≤ penalty c d g) →
          ∀ (z : Z) (r : ℝ), 0 ≤ r →
            (∀ f ∈ feasible, ‖Q f - z‖ ≤ r) →
            ∀ f ∈ feasible, ‖Q f - Q u‖ ≤ factor * r
