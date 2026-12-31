module

public import OAI.NumberTheory.Langlands.FinPlace.InertiaNum

/-!
# Contact

Inertia number in natural logarithmic units.
-/

@[expose] public section

noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K) (g h : Gal(K/ℚ))

/-- Inertia number scaled by `log p`. Zero placeholder at identity. -/
def contact : ℝ := -Real.log (v.displacement g)

@[simp] theorem contact_one : v.contact 1 = 0 := by simp [contact]

theorem contact_inv : v.contact g⁻¹ = v.contact g := by
  rw [contact, contact, displacement_inv]

theorem contact_nonneg : 0 ≤ v.contact g :=
  neg_nonneg.mpr (Real.log_nonpos (v.displacement_nonneg g) (v.displacement_le_one g))

theorem contact_eq : v.contact g = logPrime v.p * v.inertiaNum g :=
  have hp : 0 < logPrime v.p := Real.log_pos (by exact_mod_cast v.p.property.one_lt)
  (mul_div_cancel₀ _ hp.ne').symm

theorem displacement_mul_le :
    v.displacement (g * h) ≤ max (v.displacement g) (v.displacement h) := by
  apply ciSup_le
  intro x
  rw [← sub_add_sub_cancel ((g * h) x) (h x) x]
  exact (v.isNonarchimedean ..).trans <|
    max_le_max (v.le_displacement g (h • x)) (v.le_displacement h x)

variable {g h}

theorem displacement_pos (hg : g ≠ 1) : 0 < v.displacement g := by
  by_contra! hv
  have : g.toRingHom = RingHom.id _ := by
    refine IsFractionRing.ringHom_ext (A := 𝓞 K) fun x => ?_
    exact sub_eq_zero.mp (v.toPlace.abv.eq_zero.mp (le_antisymm
      ((v.le_displacement g x).trans hv) (v.toPlace.abv.nonneg _)))
  have hh := DFunLike.congr_fun this
  exact hg (DFunLike.ext _ _ hh)

theorem exp_neg_contact (hg : g ≠ 1) :
    Real.exp (-v.contact g) = v.displacement g := by
  rw [contact, neg_neg, Real.exp_log (v.displacement_pos hg)]

theorem min_contact_le (hne : g * h ≠ 1) :
    min (v.contact g) (v.contact h) ≤ v.contact (g * h) := by
  have hm := v.displacement_pos hne
  rcases le_max_iff.mp (v.displacement_mul_le g h) with hl | hr
  · exact min_le_of_left_le (neg_le_neg (Real.log_le_log hm hl))
  · exact min_le_of_right_le (neg_le_neg (Real.log_le_log hm hr))

end OAI.NumberTheory.Langlands.FinPlace
