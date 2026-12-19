import Target

private lemma inner_complete_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    (c * α / (c + α)) * ‖b‖ ^ 2 ≤ c * ‖a‖ ^ 2 + α * ‖a + b‖ ^ 2 := by
  have hca : 0 < c + α := by linarith
  have hnn : 0 ≤ ‖a + (α / (c + α)) • b‖ ^ 2 := sq_nonneg _
  have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * @inner ℝ E _ a b + ‖b‖ ^ 2 := norm_add_sq_real a b
  have h2 : ‖a + (α / (c + α)) • b‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * (α / (c + α)) * @inner ℝ E _ a b + (α / (c + α)) ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h3 : c * ‖a‖ ^ 2 + α * ‖a + b‖ ^ 2 - (c * α / (c + α)) * ‖b‖ ^ 2 =
      (c + α) * ‖a + (α / (c + α)) • b‖ ^ 2 := by
    rw [h1, h2]
    field_simp [ne_of_gt hca]
    ring
  nlinarith

private lemma norm_add_sq_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v₁ v₂ : E) {t : ℝ} (ht : 0 < t) :
    (1 - t) * ‖v₁‖ ^ 2 - (t⁻¹ - 1) * ‖v₂‖ ^ 2 ≤ ‖v₁ + v₂‖ ^ 2 := by
  have hnn : 0 ≤ ‖v₁ + t⁻¹ • v₂‖ ^ 2 := sq_nonneg _
  have h1 : ‖v₁ + v₂‖ ^ 2 = ‖v₁‖ ^ 2 + 2 * @inner ℝ E _ v₁ v₂ + ‖v₂‖ ^ 2 := norm_add_sq_real v₁ v₂
  have h2 : ‖v₁ + t⁻¹ • v₂‖ ^ 2 =
      ‖v₁‖ ^ 2 + 2 * t⁻¹ * @inner ℝ E _ v₁ v₂ + (t⁻¹) ^ 2 * ‖v₂‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h3 : ‖v₁ + v₂‖ ^ 2 - ((1 - t) * ‖v₁‖ ^ 2 - (t⁻¹ - 1) * ‖v₂‖ ^ 2) =
      t * ‖v₁ + t⁻¹ • v₂‖ ^ 2 := by
    rw [h1, h2]
    field_simp [ne_of_gt ht]
    ring
  nlinarith

private lemma lin_bound_on_ker_orth {n m k : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ (LinearMap.ker A)ᗮ, ‖B h‖ ^ 2 ≤ C * ‖A h‖ ^ 2 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker A
  let A' : Kᗮ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := A.comp Kᗮ.subtype
  have hA'_inj : Function.Injective A' := by
    intro x y hxy
    have hsub : x.1 - y.1 ∈ K := by
      change A (x.1 - y.1) = 0
      rw [map_sub]
      have : A x.1 = A y.1 := hxy
      rw [this, sub_self]
    have horth : x.1 - y.1 ∈ Kᗮ := Submodule.sub_mem _ x.2 y.2
    have hinner : @inner ℝ _ _ (x.1 - y.1) (x.1 - y.1) = 0 :=
      (Submodule.mem_orthogonal K (x.1 - y.1)).mp horth (x.1 - y.1) hsub
    have hzero : x.1 - y.1 = 0 := inner_self_eq_zero.mp hinner
    exact Subtype.ext (sub_eq_zero.mp hzero)
  let e : Kᗮ ≃ₗ[ℝ] LinearMap.range A' := LinearEquiv.ofInjective A' hA'_inj
  let f : LinearMap.range A' →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((B.comp Kᗮ.subtype).comp e.symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖f‖ ^ 2, sq_nonneg _, ?_⟩
  intro h hh
  let x : Kᗮ := ⟨h, hh⟩
  let y : LinearMap.range A' := ⟨A' x, x, rfl⟩
  have hfy : f y = B h := by
    change B (e.symm y).1 = B h
    have : e.symm y = x := e.symm_apply_apply x
    rw [this]
  have hle : ‖B h‖ ≤ ‖f‖ * ‖y‖ := by
    rw [← hfy]
    exact f.le_opNorm y
  have hy : ‖y‖ = ‖A h‖ := rfl
  rw [hy] at hle
  nlinarith [norm_nonneg (B h), norm_nonneg (A h), norm_nonneg f]

private lemma quad_expand_at_min {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (Λ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (u : EuclideanSpace ℝ (Fin n))
    (hmin : ∀ g, c * ‖P u‖ ^ 2 + d * ‖y - Λ u‖ ^ 2 ≤ c * ‖P g‖ ^ 2 + d * ‖y - Λ g‖ ^ 2)
    (g : EuclideanSpace ℝ (Fin n)) :
    c * ‖P g‖ ^ 2 + d * ‖y - Λ g‖ ^ 2 =
      (c * ‖P u‖ ^ 2 + d * ‖y - Λ u‖ ^ 2) + c * ‖P (g - u)‖ ^ 2 + d * ‖Λ (g - u)‖ ^ 2 := by
  let v := g - u
  have hquad : ∀ τ : ℝ,
      0 ≤ 2 * τ * (c * @inner ℝ _ _ (P u) (P v) - d * @inner ℝ _ _ (y - Λ u) (Λ v)) +
        τ ^ 2 * (c * ‖P v‖ ^ 2 + d * ‖Λ v‖ ^ 2) := by
    intro τ
    have h := hmin (u + τ • v)
    have hp : ‖P (u + τ • v)‖ ^ 2 =
        ‖P u‖ ^ 2 + 2 * τ * @inner ℝ _ _ (P u) (P v) + τ ^ 2 * ‖P v‖ ^ 2 := by
      rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hl : ‖y - Λ (u + τ • v)‖ ^ 2 =
        ‖y - Λ u‖ ^ 2 - 2 * τ * @inner ℝ _ _ (y - Λ u) (Λ v) + τ ^ 2 * ‖Λ v‖ ^ 2 := by
      have heq : y - Λ (u + τ • v) = (y - Λ u) - τ • Λ v := by
        rw [map_add, map_smul]; abel
      rw [heq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hp, hl] at h
    linarith
  have hlin : c * @inner ℝ _ _ (P u) (P v) - d * @inner ℝ _ _ (y - Λ u) (Λ v) = 0 := by
    by_contra hne
    set L := c * @inner ℝ _ _ (P u) (P v) - d * @inner ℝ _ _ (y - Λ u) (Λ v)
    set A := c * ‖P v‖ ^ 2 + d * ‖Λ v‖ ^ 2
    have hA : 0 ≤ A := add_nonneg (mul_nonneg hc (sq_nonneg _)) (mul_nonneg hd (sq_nonneg _))
    have hpos : 0 < A + 1 := by linarith
    have h := hquad (-L / (A + 1))
    have hcalc : 2 * (-L / (A + 1)) * L + (-L / (A + 1)) ^ 2 * A =
        -(L ^ 2 * (A + 2)) / (A + 1) ^ 2 := by
      field_simp [ne_of_gt hpos]; ring
    rw [hcalc] at h
    have hL2 : 0 < L ^ 2 := sq_pos_of_ne_zero hne
    have hnum : 0 < L ^ 2 * (A + 2) := mul_pos hL2 (by linarith)
    have hden : 0 < (A + 1) ^ 2 := sq_pos_of_pos hpos
    have hneg : -(L ^ 2 * (A + 2)) / (A + 1) ^ 2 < 0 := by
      rw [neg_div]; exact neg_lt_zero.mpr (div_pos hnum hden)
    linarith
  have hg : g = u + v := by dsimp only [v]; abel
  have hp : ‖P g‖ ^ 2 = ‖P u‖ ^ 2 + 2 * @inner ℝ _ _ (P u) (P v) + ‖P v‖ ^ 2 := by
    rw [hg, map_add, norm_add_sq_real]
  have hl : ‖y - Λ g‖ ^ 2 = ‖y - Λ u‖ ^ 2 - 2 * @inner ℝ _ _ (y - Λ u) (Λ v) + ‖Λ v‖ ^ 2 := by
    have heq : y - Λ g = (y - Λ u) - Λ v := by rw [hg, map_add]; abel
    rw [heq, norm_sub_sq_real]
  rw [hp, hl]
  linarith

private lemma case_c_zero {n m k : ℕ}
    (P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (Λ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin m)) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (u : EuclideanSpace ℝ (Fin n))
    (hQbound : ∀ h, ‖Q h‖ ^ 2 ≤ 0 * ‖P h‖ ^ 2 + d * ‖Λ h‖ ^ 2)
    (hmin : ∀ g, 0 * ‖P u‖ ^ 2 + d * ‖y - Λ u‖ ^ 2 ≤ 0 * ‖P g‖ ^ 2 + d * ‖y - Λ g‖ ^ 2)
    (hmaster : ∀ c' M : ℝ, 0 ≤ c' →
      (∀ g, M ≤ c' * ‖P g‖ ^ 2 + d * ‖y - Λ g‖ ^ 2) →
      M - (0 * ‖P u‖ ^ 2 + d * ‖y - Λ u‖ ^ 2) ≤ c' * ε ^ 2) :
    ∃ u' : EuclideanSpace ℝ (Fin n), ‖P u'‖ ≤ ε ∧ Λ u' = Λ u ∧ Q u' = Q u := by
  let K := LinearMap.ker Λ
  let W := K.map P
  let w := W.starProjection (P u)
  rcases W.starProjection_apply_mem (P u) with ⟨v, hvK, hPv⟩
  refine ⟨u - v, ?_, ?_, ?_⟩
  · have horthW : P (u - v) ∈ Wᗮ := by
      rw [map_sub, hPv]
      exact W.sub_starProjection_mem_orthogonal (P u)
    obtain ⟨C, hC0, hC⟩ := lin_bound_on_ker_orth Λ P
    by_contra hgt
    push Not at hgt
    have hsq : ε ^ 2 < ‖P (u - v)‖ ^ 2 := by nlinarith [norm_nonneg (P (u - v))]
    let s : ℝ := (‖P (u - v)‖ ^ 2 - ε ^ 2) / (2 * ‖P (u - v)‖ ^ 2)
    have hPu'_pos : 0 < ‖P (u - v)‖ ^ 2 := by nlinarith
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have hs1 : s < 1 := by
      rw [div_lt_one (by linarith)]; nlinarith
    have hinv_ge : 0 ≤ s⁻¹ - 1 := by
      have : 1 ≤ s⁻¹ := (one_le_inv₀ hs0).mpr (le_of_lt hs1)
      linarith
    let α : ℝ := d / ((s⁻¹ - 1) * C + 1)
    have hden_pos : 0 < (s⁻¹ - 1) * C + 1 := by nlinarith
    have hα0 : 0 < α := div_pos hd hden_pos
    have hM : ∀ g, (0 * ‖P u‖ ^ 2 + d * ‖y - Λ u‖ ^ 2) + α * (1 - s) * ‖P (u - v)‖ ^ 2 ≤
        α * ‖P g‖ ^ 2 + d * ‖y - Λ g‖ ^ 2 := by
      intro g
      have hexp := quad_expand_at_min P Λ y le_rfl (le_of_lt hd) u hmin g
      let h := g - (u - v)
      let h1 := K.starProjection h
      have hh1 : h1 ∈ K := K.starProjection_apply_mem h
      let h2 := h - h1
      have hh2 : h2 ∈ Kᗮ := K.sub_starProjection_mem_orthogonal h
      have hLh : Λ (g - u) = Λ h2 := by
        have h1eq : g - u = h2 + (h1 - v) := by dsimp only [h, h2]; abel
        have h1v : Λ (h1 - v) = 0 := by rw [map_sub, hh1, hvK, sub_self]
        rw [h1eq, map_add, h1v, add_zero]
      have hPg_eq : P g = (P (u - v) + P h1) + P h2 := by
        have : g = ((u - v) + h1) + h2 := by dsimp only [h, h2]; abel
        rw [this, map_add, map_add]
      have hinner0 : @inner ℝ _ _ (P (u - v)) (P h1) = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal W (P (u - v))).mp horthW (P h1) ⟨h1, hh1, rfl⟩
      have hnorm_sum : ‖P (u - v) + P h1‖ ^ 2 = ‖P (u - v)‖ ^ 2 + ‖P h1‖ ^ 2 := by
        rw [norm_add_sq_real, hinner0]; ring
      have hlow := norm_add_sq_lower (P (u - v) + P h1) (P h2) hs0
      rw [← hPg_eq, hnorm_sum] at hlow
      have hPh2 := hC h2 hh2
      have hαC : α * (s⁻¹ - 1) * C ≤ d := by
        have h1' : α * ((s⁻¹ - 1) * C + 1) = d := div_mul_cancel₀ d (ne_of_gt hden_pos)
        nlinarith
      have hα_mul : α * ((1 - s) * (‖P (u - v)‖ ^ 2 + ‖P h1‖ ^ 2) - (s⁻¹ - 1) * ‖P h2‖ ^ 2) ≤
          α * ‖P g‖ ^ 2 := mul_le_mul_of_nonneg_left hlow (le_of_lt hα0)
      have hC_mul : α * (s⁻¹ - 1) * ‖P h2‖ ^ 2 ≤ α * (s⁻¹ - 1) * (C * ‖Λ h2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hPh2 (mul_nonneg (le_of_lt hα0) hinv_ge)
      have hD_mul : α * (s⁻¹ - 1) * C * ‖Λ h2‖ ^ 2 ≤ d * ‖Λ h2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hαC (sq_nonneg _)
      have hdrop : 0 ≤ α * (1 - s) * ‖P h1‖ ^ 2 := by
        have : 0 ≤ α * (1 - s) := mul_nonneg (le_of_lt hα0) (by linarith)
        exact mul_nonneg this (sq_nonneg _)
      rw [hLh] at hexp
      linarith
    have hres := hmaster α _ (le_of_lt hα0) hM
    have hle1 : (1 - s) * ‖P (u - v)‖ ^ 2 ≤ ε ^ 2 := by nlinarith
    have hs_mul : s * ‖P (u - v)‖ ^ 2 = (‖P (u - v)‖ ^ 2 - ε ^ 2) / 2 := by
      dsimp only [s]
      have hne : ‖P (u - v)‖ ≠ 0 := ne_of_gt (by linarith)
      field_simp [hne]
    nlinarith
  · rw [map_sub, hvK, sub_zero]
  · have hqv := hQbound v
    rw [hvK, norm_zero] at hqv
    have hQv : Q v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (Q v)])
    rw [map_sub, hQv, sub_zero]

private lemma case_d_zero {n m k : ℕ}
    (P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (Λ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin m)) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (u : EuclideanSpace ℝ (Fin n))
    (hQbound : ∀ h, ‖Q h‖ ^ 2 ≤ c * ‖P h‖ ^ 2 + 0 * ‖Λ h‖ ^ 2)
    (hmin : ∀ g, c * ‖P u‖ ^ 2 + 0 * ‖y - Λ u‖ ^ 2 ≤ c * ‖P g‖ ^ 2 + 0 * ‖y - Λ g‖ ^ 2)
    (hmaster : ∀ d' M : ℝ, 0 ≤ d' →
      (∀ g, M ≤ c * ‖P g‖ ^ 2 + d' * ‖y - Λ g‖ ^ 2) →
      M - (c * ‖P u‖ ^ 2 + 0 * ‖y - Λ u‖ ^ 2) ≤ d' * ε ^ 2) :
    ∃ u' : EuclideanSpace ℝ (Fin n), ‖y - Λ u'‖ ≤ ε ∧ P u' = P u ∧ Q u' = Q u := by
  let K := LinearMap.ker P
  let W := K.map Λ
  let w := W.starProjection (y - Λ u)
  rcases W.starProjection_apply_mem (y - Λ u) with ⟨v, hvK, hLv⟩
  refine ⟨u + v, ?_, ?_, ?_⟩
  · have horthW : y - Λ (u + v) ∈ Wᗮ := by
      have hsub : y - Λ (u + v) = (y - Λ u) - w := by rw [map_add, hLv]; abel
      rw [hsub]
      exact W.sub_starProjection_mem_orthogonal (y - Λ u)
    obtain ⟨C, hC0, hC⟩ := lin_bound_on_ker_orth P Λ
    by_contra hgt
    push Not at hgt
    have hsq : ε ^ 2 < ‖y - Λ (u + v)‖ ^ 2 := by nlinarith [norm_nonneg (y - Λ (u + v))]
    let s : ℝ := (‖y - Λ (u + v)‖ ^ 2 - ε ^ 2) / (2 * ‖y - Λ (u + v)‖ ^ 2)
    have hLu'_pos : 0 < ‖y - Λ (u + v)‖ ^ 2 := by nlinarith
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have hs1 : s < 1 := by
      rw [div_lt_one (by linarith)]; nlinarith
    have hinv_ge : 0 ≤ s⁻¹ - 1 := by
      have : 1 ≤ s⁻¹ := (one_le_inv₀ hs0).mpr (le_of_lt hs1)
      linarith
    let β : ℝ := c / ((s⁻¹ - 1) * C + 1)
    have hden_pos : 0 < (s⁻¹ - 1) * C + 1 := by nlinarith
    have hβ0 : 0 < β := div_pos hc hden_pos
    have hM : ∀ g, (c * ‖P u‖ ^ 2 + 0 * ‖y - Λ u‖ ^ 2) + β * (1 - s) * ‖y - Λ (u + v)‖ ^ 2 ≤
        c * ‖P g‖ ^ 2 + β * ‖y - Λ g‖ ^ 2 := by
      intro g
      have hexp := quad_expand_at_min P Λ y (le_of_lt hc) le_rfl u hmin g
      let h := g - (u + v)
      let h1 := K.starProjection h
      have hh1 : h1 ∈ K := K.starProjection_apply_mem h
      let h2 := h - h1
      have hh2 : h2 ∈ Kᗮ := K.sub_starProjection_mem_orthogonal h
      have hPh : P (g - u) = P h2 := by
        have h1eq : g - u = h2 + (h1 + v) := by dsimp only [h, h2]; abel
        have h1v : P (h1 + v) = 0 := by rw [map_add, hh1, hvK, add_zero]
        rw [h1eq, map_add, h1v, add_zero]
      have hLg_eq : y - Λ g = ((y - Λ (u + v)) + (-Λ h1)) + (-Λ h2) := by
        have : g = ((u + v) + h1) + h2 := by dsimp only [h, h2]; abel
        rw [this, map_add, map_add]; abel
      have hinner0 : @inner ℝ _ _ (y - Λ (u + v)) (-Λ h1) = 0 := by
        rw [inner_neg_right, real_inner_comm]
        rw [(Submodule.mem_orthogonal W (y - Λ (u + v))).mp horthW (Λ h1) ⟨h1, hh1, rfl⟩, neg_zero]
      have hnorm_sum : ‖(y - Λ (u + v)) + (-Λ h1)‖ ^ 2 = ‖y - Λ (u + v)‖ ^ 2 + ‖Λ h1‖ ^ 2 := by
        rw [norm_add_sq_real, hinner0, norm_neg]; ring
      have hlow := norm_add_sq_lower ((y - Λ (u + v)) + (-Λ h1)) (-Λ h2) hs0
      rw [← hLg_eq, hnorm_sum, norm_neg] at hlow
      have hLh2 := hC h2 hh2
      have hβC : β * (s⁻¹ - 1) * C ≤ c := by
        have h1' : β * ((s⁻¹ - 1) * C + 1) = c := div_mul_cancel₀ c (ne_of_gt hden_pos)
        nlinarith
      have hβ_mul : β * ((1 - s) * (‖y - Λ (u + v)‖ ^ 2 + ‖Λ h1‖ ^ 2) - (s⁻¹ - 1) * ‖Λ h2‖ ^ 2) ≤
          β * ‖y - Λ g‖ ^ 2 := mul_le_mul_of_nonneg_left hlow (le_of_lt hβ0)
      have hC_mul : β * (s⁻¹ - 1) * ‖Λ h2‖ ^ 2 ≤ β * (s⁻¹ - 1) * (C * ‖P h2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hLh2 (mul_nonneg (le_of_lt hβ0) hinv_ge)
      have hD_mul : β * (s⁻¹ - 1) * C * ‖P h2‖ ^ 2 ≤ c * ‖P h2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hβC (sq_nonneg _)
      have hdrop : 0 ≤ β * (1 - s) * ‖Λ h1‖ ^ 2 := by
        have : 0 ≤ β * (1 - s) := mul_nonneg (le_of_lt hβ0) (by linarith)
        exact mul_nonneg this (sq_nonneg _)
      rw [hPh] at hexp
      linarith
    have hres := hmaster β _ (le_of_lt hβ0) hM
    have hle1 : (1 - s) * ‖y - Λ (u + v)‖ ^ 2 ≤ ε ^ 2 := by nlinarith
    have hs_mul : s * ‖y - Λ (u + v)‖ ^ 2 = (‖y - Λ (u + v)‖ ^ 2 - ε ^ 2) / 2 := by
      dsimp only [s]
      have hne : ‖y - Λ (u + v)‖ ≠ 0 := ne_of_gt (by linarith)
      field_simp [hne]
    nlinarith
  · rw [map_add, hvK, add_zero]
  · have hqv := hQbound v
    rw [hvK, norm_zero] at hqv
    have hQv : Q v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (Q v)])
    rw [map_add, hQv, add_zero]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨2, by norm_num, ?_⟩
  intro n m k H Y Z P Λ Q y ε feasible penalty admissible objective hε _ _ c d t u hadm hopt hmin z r hr hcover f hf
  rcases hadm with ⟨hc0, hd0, hQbound, hSdp⟩
  have hmaster : ∀ c' d' M : ℝ, c ≤ c' → d ≤ d' →
      (∀ g, M ≤ c' * ‖P g‖ ^ 2 + d' * ‖y - Λ g‖ ^ 2) →
      M - (c * ‖P u‖ ^ 2 + d * ‖y - Λ u‖ ^ 2) ≤ (c' - c) * ε ^ 2 + (d' - d) * ε ^ 2 := by
    intro c' d' M hcc' hdd' hM
    have htu : d * ‖y‖ ^ 2 - (c * ‖P u‖ ^ 2 + d * ‖y - Λ u‖ ^ 2) ≤ t := by
      have h1 := hSdp u (-1)
      have hnorm : ‖Λ u + (-1 : ℝ) • y‖ = ‖y - Λ u‖ := by
        rw [neg_one_smul, ← sub_eq_add_neg, norm_sub_rev]
      rw [hnorm] at h1
      nlinarith
    have hadm' : admissible c' d' (d' * ‖y‖ ^ 2 - M) := by
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · intro h
        have hq := hQbound h
        nlinarith [sq_nonneg ‖P h‖, sq_nonneg ‖Λ h‖]
      · intro h s
        by_cases hs : s = 0
        · subst hs
          simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          nlinarith [sq_nonneg ‖P h‖, sq_nonneg ‖Λ h‖]
        · let g : H := (-s⁻¹) • h
          have hPg : P h = (-s) • P g := by
            simp [g, map_smul, smul_smul, hs]
            abel
          have hLg : Λ h + s • y = s • (y - Λ g) := by
            simp [g, map_smul, smul_smul, hs]
            abel
          have hPg_norm : ‖P h‖ ^ 2 = s ^ 2 * ‖P g‖ ^ 2 := by
            rw [hPg, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
          have hLg_norm : ‖Λ h + s • y‖ ^ 2 = s ^ 2 * ‖y - Λ g‖ ^ 2 := by
            rw [hLg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          have hMg := hM g
          rw [hPg_norm, hLg_norm]
          nlinarith [sq_nonneg s]
    have hopt' := hopt c' d' (d' * ‖y‖ ^ 2 - M) hadm'
    dsimp only [objective] at hopt'
    linarith
  have hP_le : 0 < c → ‖P u‖ ≤ ε := by
    intro hcpos
    by_contra hgt
    push Not at hgt
    have hsq : ε ^ 2 < ‖P u‖ ^ 2 := by nlinarith [norm_nonneg (P u)]
    let α : ℝ := c * (‖P u‖ ^ 2 - ε ^ 2) / (2 * ε ^ 2)
    have hα : 0 < α := div_pos (mul_pos hcpos (by linarith)) (by positivity)
    have hM : ∀ g, (c * ‖P u‖ ^ 2 + d * ‖y - Λ u‖ ^ 2) + (c * α / (c + α)) * ‖P u‖ ^ 2 ≤
        (c + α) * ‖P g‖ ^ 2 + d * ‖y - Λ g‖ ^ 2 := by
      intro g
      have hexp := quad_expand_at_min P Λ y hc0 hd0 u hmin g
      have hcs := inner_complete_sq (P (g - u)) (P u) hcpos hα
      have hadd : P (g - u) + P u = P g := by rw [← map_add, sub_add_cancel]
      rw [hadd] at hcs
      nlinarith [mul_nonneg hd0 (sq_nonneg ‖Λ (g - u)‖)]
    have hres := hmaster (c + α) d _ (by linarith) le_rfl hM
    have hca : 0 < c + α := by linarith
    have hle1 : c * α * ‖P u‖ ^ 2 / (c + α) ≤ α * ε ^ 2 := by
      rw [div_mul_eq_mul_div] at hres; linarith
    have hle2 : c * α * ‖P u‖ ^ 2 ≤ α * ε ^ 2 * (c + α) := (div_le_iff₀ hca).mp hle1
    have hle3 : c * ‖P u‖ ^ 2 ≤ ε ^ 2 * (c + α) := by nlinarith
    have hα_eq : ε ^ 2 * α = c * (‖P u‖ ^ 2 - ε ^ 2) / 2 := by
      dsimp only [α]; field_simp [ne_of_gt hε]
    nlinarith
  have hL_le : 0 < d → ‖y - Λ u‖ ≤ ε := by
    intro hdpos
    by_contra hgt
    push Not at hgt
    have hsq : ε ^ 2 < ‖y - Λ u‖ ^ 2 := by nlinarith [norm_nonneg (y - Λ u)]
    let β : ℝ := d * (‖y - Λ u‖ ^ 2 - ε ^ 2) / (2 * ε ^ 2)
    have hβ : 0 < β := div_pos (mul_pos hdpos (by linarith)) (by positivity)
    have hM : ∀ g, (c * ‖P u‖ ^ 2 + d * ‖y - Λ u‖ ^ 2) + (d * β / (d + β)) * ‖y - Λ u‖ ^ 2 ≤
        c * ‖P g‖ ^ 2 + (d + β) * ‖y - Λ g‖ ^ 2 := by
      intro g
      have hexp := quad_expand_at_min P Λ y hc0 hd0 u hmin g
      have hcs := inner_complete_sq (-Λ (g - u)) (y - Λ u) hdpos hβ
      have hadd : -Λ (g - u) + (y - Λ u) = y - Λ g := by rw [map_sub]; abel
      rw [hadd, norm_neg] at hcs
      nlinarith [mul_nonneg hc0 (sq_nonneg ‖P (g - u)‖)]
    have hres := hmaster c (d + β) _ le_rfl (by linarith) hM
    have hdb : 0 < d + β := by linarith
    have hle1 : d * β * ‖y - Λ u‖ ^ 2 / (d + β) ≤ β * ε ^ 2 := by
      rw [div_mul_eq_mul_div] at hres; linarith
    have hle2 : d * β * ‖y - Λ u‖ ^ 2 ≤ β * ε ^ 2 * (d + β) := (div_le_iff₀ hdb).mp hle1
    have hle3 : d * ‖y - Λ u‖ ^ 2 ≤ ε ^ 2 * (d + β) := by nlinarith
    have hβ_eq : ε ^ 2 * β = d * (‖y - Λ u‖ ^ 2 - ε ^ 2) / 2 := by
      dsimp only [β]; field_simp [ne_of_gt hε]
    nlinarith
  have finish_from_feas : ∀ u' : H, ‖P u'‖ ≤ ε → ‖y - Λ u'‖ ≤ ε → Q u' = Q u → ‖Q f - Q u‖ ≤ 2 * r := by
    intro u' hPu' hLu' hQu'
    have hf_cov := hcover f hf
    have hu'_cov := hcover u' ⟨hPu', hLu'⟩
    rw [← hQu']
    calc ‖Q f - Q u'‖ = ‖(Q f - z) + (z - Q u')‖ := by congr 1; abel
      _ ≤ ‖Q f - z‖ + ‖z - Q u'‖ := norm_add_le _ _
      _ = ‖Q f - z‖ + ‖Q u' - z‖ := by rw [norm_sub_rev z (Q u')]
      _ ≤ r + r := add_le_add hf_cov hu'_cov
      _ = 2 * r := by ring
  rcases eq_or_lt_of_le hc0 with hc_zero | hc_pos
  · rcases eq_or_lt_of_le hd0 with hd_zero | hd_pos
    · have hQf : Q (f - u) = 0 := by
        have hq := hQbound (f - u)
        rw [← hc_zero, ← hd_zero] at hq
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Q (f - u))])
      rw [← map_sub, hQf, norm_zero]
      linarith
    · subst hc_zero
      obtain ⟨u', hPu', hLu', hQu'⟩ := case_c_zero P Λ Q y hε hd_pos u hQbound hmin
        (fun c' M hc' hM => by
          have := hmaster c' d M hc' le_rfl hM
          linarith)
      exact finish_from_feas u' hPu' (by rw [hLu']; exact hL_le hd_pos) hQu'
  · rcases eq_or_lt_of_le hd0 with hd_zero | hd_pos
    · subst hd_zero
      obtain ⟨u', hLu', hPu', hQu'⟩ := case_d_zero P Λ Q y hε hc_pos u hQbound hmin
        (fun d' M hd' hM => by
          have := hmaster c d' M le_rfl hd' hM
          linarith)
      exact finish_from_feas u' (by rw [hPu']; exact hP_le hc_pos) hLu' hQu'
    · exact finish_from_feas u (hP_le hc_pos) (hL_le hd_pos) rfl
