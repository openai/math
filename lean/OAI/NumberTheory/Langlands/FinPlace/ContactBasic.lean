module

public import OAI.NumberTheory.Langlands.FinPlace.PlacesContact
public import OAI.NumberTheory.Langlands.PlacesFrobenius

/-!
# Contact and inertia
-/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K) (g h : Gal(K/ℚ))

theorem displacement_smul :
    (h • v).displacement (h * g * h⁻¹) = v.displacement g := by
  unfold displacement
  rw [← (RingOfIntegers.mapRingEquiv h.toRingEquiv).surjective.iSup_comp]
  refine iSup_congr fun x => ?_
  change (h • v.toPlace).abv (h (g (h.symm (h x))) - h x) = _
  rw [h.symm_apply_apply, ← map_sub, Place.abv_smul, h.symm_apply_apply]

theorem contact_smul :
    (h • v).contact (h * g * h⁻¹) = v.contact g := by
  rw [contact, contact, displacement_smul]

theorem contact_conj {d : Gal(K/ℚ)} (hd : d ∈ v.decomp ℚ) :
    v.contact (d * g * d⁻¹) = v.contact g := by
  simpa only [(v.mem_decomp d).mp hd] using v.contact_smul g d

open WithZero WithZeroMulInt in
theorem abv_le_inv_scale {x : 𝓞 K} (hx : x ∈ v.asIdeal) :
    v.toPlace.abv x ≤ (v.scale : ℝ)⁻¹ := by
  have hlt := (v.intValuation_lt_one_iff_mem x).mpr hx
  have he : v.intValuation x ≤ exp (-1) := by
    by_cases hz : v.intValuation x = 0
    · rw [hz]
      exact zero_le
    rw [← exp_log hz, ← exp_zero, exp_lt_exp] at hlt
    rw [← exp_log hz, exp_le_exp]
    omega
  have hn := (toNNReal_strictMono v.one_lt_scale).monotone he
  rw [toNNReal_neg_apply _ exp_ne_zero] at hn
  change _ ≤ v.scale ^ (-1 : ℤ) at hn
  change v.toPlace.abv (algebraMap _ K x) ≤ _
  rw [abv_eq, v.valuation_of_algebraMap]
  rw [zpow_neg, zpow_one] at hn
  exact_mod_cast hn

theorem log_scale_eq :
    Real.log v.scale = logPrime v.p / v.absRamIdx := by
  have hp : (v.scale : ℝ) ^ v.absRamIdx = v.p.val := by exact_mod_cast v.scale_pow
  have hne : (v.absRamIdx : ℝ) ≠ 0 := by exact_mod_cast v.absRamIdx_pos.ne'
  rw [eq_div_iff hne, mul_comm, ← Real.log_pow, hp, logPrime]

variable {g}

theorem displacement_le (hg : g ∈ v.inertia ℚ) :
    v.displacement g ≤ (v.scale : ℝ)⁻¹ :=
  ciSup_le fun x => v.abv_le_inv_scale (hg x)

theorem displacement_lt_one :
    v.displacement g < 1 ↔ g ∈ v.inertia ℚ := by
  refine ⟨fun hd x => ?_, fun hg => lt_of_le_of_lt (v.displacement_le hg) ?_⟩
  · exact (v.abv_int_lt_one_iff _).mp ((v.le_displacement g x).trans_lt hd)
  · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.one_lt_scale)

theorem le_contact (hg : g ∈ v.inertia ℚ) (hne : g ≠ 1) :
    logPrime v.p / v.absRamIdx ≤ v.contact g := by
  rw [← v.log_scale_eq, contact, ← neg_le_neg_iff, neg_neg, ← Real.log_inv]
  exact Real.log_le_log (v.displacement_pos hne) (v.displacement_le hg)

theorem contact_eq_zero (hg : g ∉ v.inertia ℚ) :
    v.contact g = 0 := by
  rw [← displacement_lt_one, not_lt] at hg
  rw [contact, (v.displacement_le_one g).antisymm hg, Real.log_one, neg_zero]

theorem contact_pos :
    0 < v.contact g ↔ g ∈ v.inertia ℚ ∧ g ≠ 1 := by
  constructor
  · exact fun h => ⟨of_not_not fun hg => h.ne' (v.contact_eq_zero hg), by rintro rfl; simp at h⟩
  · rintro ⟨hg, hne⟩
    have := Real.log_pos (show 1 < (v.scale : ℝ) by exact_mod_cast v.one_lt_scale)
    rw [log_scale_eq] at this
    exact this.trans_le (v.le_contact hg hne)

end OAI.NumberTheory.Langlands.FinPlace
