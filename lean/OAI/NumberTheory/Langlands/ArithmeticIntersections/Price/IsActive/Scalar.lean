module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ClusterTools
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingAPI
public import OAI.NumberTheory.Langlands.PriceArchAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Upper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice

/-!
# Scalar claims

* Splits and crossings: see `ClusterTools`.
* Upper bound with rate for any set of colors, all widths.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {F : GField} {w : ℝ}

variable {R : Arith} {A : Palette R F} {r : ℝ}
    {X : R.Bundle} {P : Profile F.G → X.Cut}

lemma IsActive.colored_upper [PricingTheory] [ArchPriceTheory] [R.Ambient]
    (h : IsActive A X r w P) (hg : A.Good)
    {L : ℝ} (B : Box L) (s : Set F.G) (hl : B.band.len ≤ 1) :
    -X.d (P (B.colored s)) ≤
      ((r * (B.colored s).moment * (w + B.age * rate F B.band.len) : ℝ) : EReal) := by
  have eq : B.colored s = Profile.colored B.band.lo (B.band.lo + B.band.len) s B.age := by
    rw [FBand.len, add_sub_cancel]
    rfl
  rw [eq]
  apply colored_height_upper s B.band.lo B.band.len_pos hl B.pos.le
    h.mult_nonneg h.width_nonneg _ (d := fun f => -X.d (P f)) (h.priced hg).affine
  · intro f _ hw
    rw [h.toIsSlots.slot_top hw]
    simpa [h.neutral.deg] using EReal.neg_le_neg_iff.mpr X.deg_le_d_top
  · intro hr hw
    exact ArchPriceTheory.formula F (h.spectrum hg hr hw)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
