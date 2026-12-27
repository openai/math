module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Valp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable (p : Nat.Primes) {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma valp_le_iff_dvd (x y : LocalInt K) :
    valp p x.val ≤ valp p y.val ↔ x ∣ y := by
  rw [valp_le_valp_iff]
  constructor
  · intro h
    by_cases e : x.val = 0
    · rw [e, norm_zero] at h
      have : y = 0 := Subtype.ext (norm_le_zero_iff.mp h)
      rw [this]; exact dvd_zero _
    · have : ‖y.val / x.val‖ ≤ 1 := by rwa [norm_div, div_le_one (norm_pos_iff.mpr e)]
      exact ⟨⟨_,this⟩,Subtype.ext (mul_div_cancel₀ _ e).symm⟩
  · rintro ⟨z,rfl⟩
    exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) z.2)

lemma valp_eq_iff_associated (x y : LocalInt K) :
    valp p x.val = valp p y.val ↔ Associated x y := by
  rw [le_antisymm_iff, valp_le_iff_dvd, valp_le_iff_dvd]
  exact ⟨fun h ↦ associated_of_dvd_dvd h.1 h.2, fun h ↦ ⟨h.dvd,h.dvd'⟩⟩

lemma valp_eq_zero_iff_isUnit (x : LocalInt K) :
    valp p x.val = 0 ↔ IsUnit x := by
  simpa using valp_eq_iff_associated p x 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
