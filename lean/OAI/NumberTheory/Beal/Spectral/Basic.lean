module

public import OAI.NumberTheory.Beal.Spectral

/-!
Basic lemmas on spectral input data (`OAI.NumberTheory.Beal.Spectral`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Spectral

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter Function
open scoped Matrix

variable {K : Type} [Field K] [NumberField K]

namespace Flag

variable (F : Flag)

section Map
variable {R S : Type*}

theorem map_pivot [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.pivot z) = F.pivot (fun i ↦ f (z i)) := by simp [pivot]

theorem map_cross [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.cross z) = F.cross (fun i ↦ f (z i)) := by simp [cross]

theorem map_slope [Field R] [Field S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.slope z) = F.slope (fun i ↦ f (z i)) := by
  rw [slope, map_div₀, map_cross, map_pivot, slope]

end Map

section Coords

variable {R : Type*} [CommRing R] (a b : R)

theorem det_cast :
    (F.α 0 : R) * F.β 1 - F.α 1 * F.β 0 = 1 := by
  have h := F.det
  rw [Matrix.det_fin_two] at h
  simpa using congrArg (fun z : ℤ ↦ (z : R)) h

theorem α_ne_zero [Nontrivial R] : (fun i ↦ (F.α i : R)) ≠ 0 := by
  intro h
  have hc : ∀ i, (F.α i : R) = 0 := congrFun h
  have hd := F.det_cast (R := R)
  simp [hc] at hd

theorem β_ne_zero [Nontrivial R] : (fun i ↦ (F.β i : R)) ≠ 0 := by
  intro h
  have hc : ∀ i, (F.β i : R) = 0 := congrFun h
  have hd := F.det_cast (R := R)
  simp [hc] at hd

theorem coords (z : Fin 2 → R) (i : Fin 2) :
    z i = F.pivot z * F.α i + F.cross z * F.β i := by
  rw [pivot, cross]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · linear_combination -z 0 * F.det_cast (R := R)
  · linear_combination -z 1 * F.det_cast (R := R)

theorem pivot_coords :
    F.pivot (fun i ↦ a * F.α i + b * F.β i) = a := by
  rw [pivot]
  linear_combination a * F.det_cast (R := R)

theorem cross_coords :
    F.cross (fun i ↦ a * F.α i + b * F.β i) = b := by
  rw [cross]
  linear_combination b * F.det_cast (R := R)

theorem pivot_smul (z : Fin 2 → R) : F.pivot (a • z) = a * F.pivot z := by
  simp [pivot, mul_assoc, mul_sub]

theorem cross_smul (z : Fin 2 → R) : F.cross (a • z) = a * F.cross z := by
  simp only [cross, Pi.smul_apply, smul_eq_mul]
  ring

end Coords

theorem slope_coords {E : Type*} [Field E] {z : Fin 2 → E} (hp : F.pivot z ≠ 0)
    (i : Fin 2) : z i = F.pivot z * (F.α i + F.slope z * F.β i) := by
  rw [mul_add, slope, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ hp]
  exact F.coords _ _

theorem slope_smul {E : Type*} [Field E] (z : Fin 2 → E) {a : E} (ha : a ≠ 0) :
    F.slope (a • z) = F.slope z := by
  rw [slope, pivot_smul, cross_smul, mul_div_mul_left _ _ ha, slope]

theorem fits_iff (v : FinPlace K) (z : Fin 2 → K) :
    F.Fits v z ↔ F.FitsLocal (fun i ↦ v.embedding (z i)) := by
  rw [FitsLocal, ← map_pivot, map_ne_zero_iff _ v.embedding.injective,
    ← map_slope, Fits]

theorem Fits.smul {v : FinPlace K} {z : Fin 2 → K} {F : Flag}
    (h : F.Fits v z) {a : K} (ha : a ≠ 0) :
    F.Fits v (a • z) := by
  rw [Fits, pivot_smul, slope_smul _ _ ha]
  exact ⟨mul_ne_zero ha h.1, h.2⟩

theorem Null.psi_eq_zero {F : Flag} (h : F.Null) (band : Band) :
    F.psi band = 0 := by simp [psi, h.1, h.2.1, h.2.2]

end Flag

theorem max_abv_pos (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) :
    0 < max (v.abv (z 0)) (v.abv (z 1)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact (v.abv.pos hi).trans_le (le_max_left _ _)
  · exact (v.abv.pos hi).trans_le (le_max_right _ _)

theorem exp_neg_delta (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) :
    exp (-delta v z) = max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [delta, neg_neg, exp_log (max_abv_pos v hz)]

theorem delta_smul (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) {a : K} (ha : a ≠ 0) :
    delta v (a • z) = -log (v.abv a) + delta v z := by
  simp only [delta, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← mul_max_of_nonneg _ _ (v.abv.nonneg _),
    log_mul (v.abv.pos ha).ne' (max_abv_pos v hz).ne']
  ring

theorem eventually_delta (z : Fin 2 → K) : ∀ᶠ v in cofinite, delta v z = 0 := by
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_log (z 0)),
    Place.eventually_iff_fin.mp (Place.eventually_log (z 1))] with v h₀ h₁
  rw [delta, neg_eq_zero]
  rcases max_choice (v.abv (z 0)) (v.abv (z 1)) with h | h
  · rw [h]; exact h₀
  · rw [h]; exact h₁

theorem finite_delta (z : Fin 2 → K) : HasFiniteSupport (fun v ↦ delta v z) :=
  eventually_cofinite.mp (eventually_delta z)

namespace Flag

private theorem abv_int_mul_le (v : FinPlace K) (x : K) (i : ℤ) :
    v.abv (x * i) ≤ v.abv x := by
  rw [map_mul]
  exact mul_le_of_le_one_right (v.abv.nonneg _) (v.isNonarchimedean.apply_intCast_le_one (map_zero_le v.abv 1) (map_one v.abv) v.abv.map_neg)

theorem abv_pivot_le (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    v.abv (F.pivot z) ≤ max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [pivot, sub_eq_add_neg]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg]
  exact max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..)

theorem abv_cross_le (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    v.abv (F.cross z) ≤ max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [cross, sub_eq_add_neg, max_comm]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg, mul_comm _ (z 0), mul_comm _ (z 1)]
  exact max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..)

theorem max_abv_eq (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    max (v.abv (z 0)) (v.abv (z 1)) = max (v.abv (F.pivot z)) (v.abv (F.cross z)) := by
  have h (i : Fin 2) : v.abv (z i) ≤ max (v.abv (F.pivot z)) (v.abv (F.cross z)) := by
    rw [F.coords z i]
    exact (v.isNonarchimedean _ _).trans (max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..))
  exact le_antisymm (max_le (h 0) (h 1)) (max_le (F.abv_pivot_le ..) (F.abv_cross_le ..))

variable {F : Flag} {v : FinPlace K} {z : Fin 2 → K}

private theorem vBound_iff {p : Nat.Primes} {E : Type*} [Norm E] {x : E} {e : ℝ} :
    VBound p.val x (e / log p.val) ↔ ‖x‖ ≤ exp (-e) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  rw [VBound, Real.rpow_def_of_pos (zero_lt_one.trans hp), mul_neg,
    mul_div_cancel₀ _ (log_pos hp).ne']

theorem Fits.abv_slope (h : F.Fits v z) : v.abv (F.slope z) ≤ exp (-F.c) := by
  rw [← v.norm_embedding]
  exact (vBound_iff (p := v.resPrime)).mp h.2.val

theorem Fits.der_slope (h : F.Fits v z) (j : Jet v.resPrime.val) :
    ‖j.D (v.embedding (F.slope z))‖ ≤ exp (-F.d) :=
  (vBound_iff (p := v.resPrime)).mp (h.2.der _)

theorem Fits.abv_cross (h : F.Fits v z) :
    v.abv (F.cross z) ≤ exp (-F.c) * v.abv (F.pivot z) :=
  (div_le_iff₀ (v.abv.pos h.1)).mp (by simpa [slope] using h.abv_slope)

theorem Fits.delta_eq (h : F.Fits v z) : delta v z = -log (v.abv (F.pivot z)) := by
  rw [delta, F.max_abv_eq, max_eq_left]
  exact h.abv_cross.trans (mul_le_of_le_one_left (v.abv.nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr F.c_nonneg)))

end Flag

namespace Input

variable (s : Input K)

theorem x_coe_ne_zero : (fun i ↦ (s.x i : K)) ≠ 0 :=
  fun h ↦ s.x_ne_zero (funext fun i ↦ RingOfIntegers.ext (congrFun h i))

theorem slot_ne_zero (τ : Gal(K/ℚ)) : s.L (s.slot τ) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp s.x_coe_ne_zero
  intro he
  refine (map_ne_zero τ).mpr hi ?_
  rw [← s.slot_eq, he]
  rfl

theorem δ_nonneg (v : FinPlace K) : 0 ≤ s.δ v :=
  neg_nonneg.mpr <| log_nonpos (max_abv_pos v s.x_coe_ne_zero).le
    (max_le (v.abv_le_one _) (v.abv_le_one _))

/-- Pivot as an integer of K. -/
def pivot (v : FinPlace K) : 𝓞 K := (s.flag v).pivot s.x

theorem coe_pivot (v : FinPlace K) :
    (s.pivot v : K) = (s.flag v).pivot (fun i ↦ (s.x i : K)) :=
  (s.flag v).map_pivot (algebraMap (𝓞 K) K) _

theorem log_pivot (v : FinPlace K) :
    -log (v.abv (s.pivot v)) = s.δ v := by rw [coe_pivot, δ, (s.fits v).delta_eq]

theorem finite_δ : HasFiniteSupport s.δ := finite_delta _

theorem finite_w : HasFiniteSupport (fun v ↦ (s.flag v).w) :=
  s.finite.subset fun _ hv hn ↦ hv hn.1

theorem finite_psi : HasFiniteSupport (fun v ↦ (s.flag v).psi s.band) :=
  s.finite.subset fun _ hv hn ↦ hv (hn.psi_eq_zero s.band)

theorem exists_bound_w : ∃ t, ∀ v, (s.flag v).w ≤ t := by
  obtain ⟨t, ht⟩ := ((s.finite.image (fun v ↦ (s.flag v).w)).insert 0).bddAbove
  refine ⟨t, fun v ↦ ht ?_⟩
  by_cases hv : (s.flag v).Null
  · exact Or.inl hv.1
  · exact Or.inr ⟨v, hv, rfl⟩

end Input
end OAI.NumberTheory.Beal.Spectral
