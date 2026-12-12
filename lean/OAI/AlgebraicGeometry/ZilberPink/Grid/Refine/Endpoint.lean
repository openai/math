module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Radius
import all OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.StackMap
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DiskProducts
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open Arena HodgeBounds DigitWindows OAI.NumberTheory.Transcendence.Schanuel.Circuit BundleLabels
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

omit [Nonempty Arena] in
private theorem podium_family (a : Arena) (t : Therm) (I : Type) [Fintype I] (K : Region) :
    podium a t (I × Bool) K 0 =
      run (K.familyCLabels I).symm.toEquiv
        (packPi fun _ => podium a t (Unit × Bool) K 0) := by
  -- as in PeriodBounds.HodgeBounds.StepChoice
  apply label_injective
  simp only [podium_eq]
  erw [label_run,label_packPi,label_packPi]
  simp only [label_packPi,Fintype.prod_prod_type,Fintype.prod_unique]
  rfl

open Wire.Register

theorem marker : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e) (x : ShortPad e),
    b.Sound x b.Z → ∀ i : Ix, ∀ [Finite i.E], ∀ K,
      Near (r e) ((x.copies i).band K) (K.podium _ rig i) := by
  eventually M =>
  intro _ e b x h i _ K
  have t := ‡heart b
  have n := (h.band K).near (t.foot_sound.band K)
  have l := (Limited.natCast Clip.stem_step.choose).div_huge b.huge.sqrt
  apply ((standard_iff_limited.mp i.standard).sqrt.mul_tiny (n.add l)).of_abs_le
  rw [← add_div,← mul_div_assoc,abs_div,abs_of_pos b.huge.sqrt.pos]
  refine div_le_div_of_nonneg_right ?_ b.huge.sqrt.nonneg
  transfer
  erw [← abs_eq_max_neg,abs_of_nonneg dist_nonneg,
    PadModel.restrict_cfamily,podium_family]
  erw [dist_run,← Nat.card_eq_fintype_card]
  apply dist_packPi_le (add_nonneg dist_nonneg (Nat.cast_nonneg _))
  intro _
  exact (dist_triangle _ _ _).trans (add_le_add le_rfl (Clip.stem_step.choose_spec e _))

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
