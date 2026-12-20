module
public import OAI.NumberTheory.BSD.C14.Dual.Link
import OAI.NumberTheory.BSD.Cat.Scale
import OAI.NumberTheory.BSD.C14.Register.BlockEmbed

/-!
# Link rules for infinite joins and meets
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
open Obj OrderDual

variable {C D : Stage} [C.Full] [D.Full] {F : AddFun C D} [F.RExact]
  {X : C.Obj} {x : D.Obj} {l : F.Link X x} {ι : Sort*} {c : ℝ}

section
variable {p : ι → X.Cut} {q : ι → x.Cut}

theorem relCut.iSup_of_scales (hc : F.Scales c) (h : ∀ i, l.relCut (p i) (q i)) :
    l.relCut (⨆ i, p i) (⨆ i, q i) :=
  ((l.embed_of_scales hc).map_iSup _).trans (iSup_congr fun i => (h i).eq)

theorem relCut.iInf_of_scales (hc : F.Scales c) (h : ∀ i, l.relCut (p i) (q i)) :
    l.relCut (⨅ i, p i) (⨅ i, q i) :=
  ((l.embed_of_scales hc).map_iInf _).trans (iInf_congr fun i => (h i).eq)

end

variable {p : ι → X.DCut} {q : ι → x.DCut}

theorem relDCut.iSup_of_scales (hc : F.Scales c) (h : ∀ i, l.relDCut (p i) (q i)) :
    l.relDCut (⨆ i, p i) (⨆ i, q i) :=
  relCut.iInf_of_scales hc fun i => (h i).of_dual

theorem relDCut.iInf_of_scales (hc : F.Scales c) (h : ∀ i, l.relDCut (p i) (q i)) :
    l.relDCut (⨅ i, p i) (⨅ i, q i) :=
  relCut.iSup_of_scales hc fun i => (h i).of_dual

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
