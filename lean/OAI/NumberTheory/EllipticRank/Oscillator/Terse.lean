module
public import OAI.NumberTheory.EllipticRank.Brief.Def
public import OAI.NumberTheory.RankCircuits.ScaleSeq

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Igneous
noncomputable section
open NSA ScaleSeq

/-- Description budget for menus of packet recodings. -/
def terseBudget : Budget := ⟨0, QS 30000⟩

abbrev Terse {I : Obj} (x : I) := Brief terseBudget x

abbrev ThinArrow {I J : Obj} (f : I ⟶ᵢ J) := BriefArrow terseBudget f
