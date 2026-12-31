module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GaloisAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Backdrop.ProductBackdrop
public import OAI.NumberTheory.Langlands.WireSys.RightAct.WitnessCorrespondence
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Projection
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DetectShift

/-!
# Intermediate systems via witness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections


open Tower WireSys
open scoped Build

theorem productGaloisAPI [Backdrop] [ProductLawsAPI]
    [Transverse.BaseStrongAPI] [Transverse.BaseTailsAPI] [WitnessAPI]
    (eff : EffectiveTheorem.{0}) : ProductGaloisAPI where
  laws T _ J _ := by
    have c := T.continuous_dance (J := J)
    have f := T.faithful_dance (J := J) T.faithful_action
    refine ⟨c, f, fun H h => ?_⟩
    have := targets_transverse (Emb.id (T.prod J))
    have := isCompact_iff_compactSpace.mp h
    exact RightAct.correspondence (T.tails J) (c.comp continuous_subtype_val) eff
      (fun _ _ e => Subtype.ext (f e))

end OAI.NumberTheory.Langlands.FundamentalCurve
