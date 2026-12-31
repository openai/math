module

public import OAI.NumberTheory.Langlands.ED.Code.StarAction
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Code.StarProof.Spokes
import OAI.NumberTheory.Langlands.ED.Code.StarProof.Distance
import OAI.NumberTheory.Langlands.ED.Code.StarProof.Up

/-!
# Star results
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

theorem starLaw [Division] [TorsionData] [Phases] [Division.Laws] [TorsionLaws] [PhaseLaws]
    [Compatible] [UnaryLaws] [InfiniteLaws]
    [PencilExtension.{0}] [SurfaceLaws] : StarLaw where
  stars hT _ ha := {
    spokes := StarProof.spokes ha
    starts := PaidMono.starts hT ha
    ends := PaidEpi.ends hT ha
    paid ok _ hs := StarProof.paid ha ok hs
    short ok _ hs := StarProof.short ha hT ok hs
    lift ok _ hs := StarProof.up ha hT ok hs
    shift hd _ _ r := StarProof.shift ha hd r _ _
    middle hs _ _ h := StarProof.middle ha hs h _ _ (sub_zero _)
  }

end OAI.NumberTheory.Langlands.ED.Code
