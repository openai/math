module

public import OAI.NumberTheory.BSD.C02.Graphs.Defs
public import OAI.NumberTheory.BSD.C02.Boreal.Stable

public section
namespace OAI.NumberTheory.BSD.C02
open HeckeWeil G AR
open Transcendence.Schanuel.CAT UL

class GraphsAPI : Prop where
  stable (F : NF) (C : Set F.Pl) : BorealStable (HasGraphs F C)
  ultra [ResetAPI] {F : NF} {ι : Type 1} (U : Ultrafilter ι) [Free U]
      {C : Set F.Pl} {s : ι → Set F.Pl} {S : ι → Stage F.wt}
      (h : ∀ i, HasGraphs F (s i) (S i)) (hC : ∀ v ∈ C, ∀ᶠ i in U, v ∈ s i) :
    HasGraphs F C (Ultra.stage U S)

end OAI.NumberTheory.BSD.C02
