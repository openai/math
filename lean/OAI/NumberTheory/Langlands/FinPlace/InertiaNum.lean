module

public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import OAI.NumberTheory.Langlands.PrimeDefs

/-!
# Normalized inertia number

Global finite place convention. Zero at the identity (placeholder for infinite
contact; comparisons of contacts are used only off the diagonal).
-/

@[expose] public section

noncomputable section

open NumberField Set

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K) (g : Gal(K/ℚ))

/-- Largest displacement in absolute value of an integral element. -/
def displacement : ℝ :=
  ⨆ x : 𝓞 K, v.toPlace.abv (g x - x)

/-- Inertia number normalized by `v(p) = 1`. -/
def inertiaNum : ℝ := -Real.log (v.displacement g) / logPrime v.p

private lemma move_le (x : 𝓞 K) : v.toPlace.abv (g x - x) ≤ 1 :=
  v.abv_int_le_one (g • x - x)

lemma le_displacement (x : 𝓞 K) : v.toPlace.abv (g x - x) ≤ v.displacement g :=
  le_ciSup (f := fun x : 𝓞 K => v.toPlace.abv (g x - x))
    ⟨1, forall_mem_range.mpr (move_le v g)⟩ x

lemma displacement_nonneg : 0 ≤ v.displacement g :=
  (v.toPlace.abv.nonneg _).trans (v.le_displacement g 0)

lemma displacement_le_one : v.displacement g ≤ 1 :=
  ciSup_le (move_le v g)

lemma inertiaNum_nonneg : 0 ≤ v.inertiaNum g :=
  div_nonneg
    (neg_nonneg.mpr (Real.log_nonpos (v.displacement_nonneg g) (v.displacement_le_one g)))
    (Real.log_pos (by exact_mod_cast v.p.property.one_lt)).le

@[simp] lemma displacement_one : v.displacement 1 = 0 := by simp [displacement]
@[simp] lemma inertiaNum_one : v.inertiaNum 1 = 0 := by simp [inertiaNum]

lemma displacement_inv : v.displacement g⁻¹ = v.displacement g := by
  unfold displacement
  rw [← (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective.iSup_comp]
  refine iSup_congr fun x => ?_
  change v.toPlace.abv (g.symm (g x) - g x) = _
  rw [g.symm_apply_apply, AbsoluteValue.map_sub]

lemma inertiaNum_inv : v.inertiaNum g⁻¹ = v.inertiaNum g := by
  rw [inertiaNum, inertiaNum, displacement_inv]

end OAI.NumberTheory.Langlands.FinPlace
