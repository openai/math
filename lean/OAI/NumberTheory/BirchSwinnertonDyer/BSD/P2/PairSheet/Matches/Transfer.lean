module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Reading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Matches.TransferProof


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Matches

universe v u v' u'
open _root_.CategoryTheory CategoryTheory SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [Length C'] [Length.Complete C']

variable {W : PairSheet C} {U : PairSheet C'} {c r : ℝ}

theorem kernel_length (h : W.Matches U c) (hl : W.HasLengths r)
    (D) {P : Rx} (hp0 : 0 ≤ P) :
    size (U.kernel D P) = c * size (W.kernel D P) := by
  exact scale_kernel h hl D hp0

/-- Transfer of sharpness. -/
theorem isSharp (h : W.Matches U c) (hs : W.IsSharp r) : U.IsSharp (c*r) := by
  exact isSharp_proof h hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Matches
