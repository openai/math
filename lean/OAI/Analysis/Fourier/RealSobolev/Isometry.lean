module

public import OAI.Analysis.Fourier.RealSobolev.Basic
public import OAI.Analysis.Fourier.WeightedSobolev.PhysicalSpace

/-!
# The physical and weighted-transform models of the same Sobolev space

The identification is onto and preserves distances exactly. Thus an
open ball in the coefficient model includes every physical datum in
the corresponding Fourier ball, with no change of radius.
-/

namespace OAI.Analysis.Fourier.RealSobolev

@[expose] public noncomputable section

open MeasureTheory WeightedSobolev VectorCalculus
open scoped FourierTransform ENNReal Real

variable {m k : ℕ}

theorem weighted_eq (u : SpatialL2 (V m)) :
    weighted 3 m k u =
      fun ξ => Weight.polynomial k ξ • 𝓕 ((ofRealVec ℂ).compLpL 2 volume u) ξ := by
  ext ξ : 1
  have h : Weight.polynomial k ξ = Real.sqrt (1 + (2 * π * ‖ξ‖) ^ 2) ^ k := by
    simp [Weight.val]
  rw [h]
  rfl

/-- Take the physical L² representative, keeping its weighted Fourier membership. -/
def ofWeighted (f : Sobolev k (V m)) : Space 3 m k :=
  ⟨f.toL2, by
    rw [weighted_eq]
    exact ((HartleySpace.fourierDescription_real _ m).range _).mp ⟨f, rfl⟩⟩

theorem ofWeighted_bijective : Function.Bijective (ofWeighted (m := m) (k := k)) := by
  have h := HartleySpace.fourierDescription_real (Weight.polynomial k) m
  constructor
  · intro f g e
    exact h.injective (congrArg Subtype.val e)
  · rintro ⟨u, hu⟩
    rw [weighted_eq] at hu
    obtain ⟨f, hf⟩ := (h.range u).mpr hu
    exact ⟨f, Subtype.ext hf⟩

theorem ofWeighted_isometry : Isometry (ofWeighted (m := m) (k := k)) := by
  intro f g
  change edist (coefficients _ _ (ofWeighted f)) (coefficients _ _ (ofWeighted g)) = edist f g
  rw [edist_eq_enorm_sub, edist_eq_enorm_sub, Lp.enorm_def,
    (HartleySpace.fourierDescription_real _ _).norm (f - g), ← weighted_eq, map_sub]
  apply eLpNorm_congr_ae
  refine (Lp.coeFn_sub _ _).trans ?_
  refine (Filter.EventuallyEq.sub (ofWeighted f).2.coeFn_toLp
    (ofWeighted g).2.coeFn_toLp).trans ?_
  exact (weighted_sub 3 m k f.toL2 g.toL2).symm

/-- An isometric bijection to the full space of spatial L² classes
whose weighted Fourier transform is square integrable. -/
def physicalIsometry (k m : ℕ) : Sobolev k (V m) ≃ᵢ Space 3 m k :=
  ⟨Equiv.ofBijective _ ofWeighted_bijective, ofWeighted_isometry⟩

theorem physicalIsometry_ae (f : Sobolev k (V m)) :
    (physicalIsometry k m f).1 =ᵐ[volume] f :=
  HartleySpace.toL2_ae f

@[simp] theorem physicalIsometry_val_eq_zero {k m : ℕ} (f : Sobolev k (V m)) :
    (physicalIsometry k m f).1 = 0 ↔ f = 0 := by
  rw [← map_zero (HartleySpace.toL2 (w := .polynomial k) (E := V m))]
  exact (HartleySpace.fourierDescription_real _ m).injective.eq_iff

end

end OAI.Analysis.Fourier.RealSobolev
