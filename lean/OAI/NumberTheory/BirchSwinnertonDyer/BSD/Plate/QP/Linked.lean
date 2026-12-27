module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Seat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Curve

/-!
# Linked spaces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory


variable {k l : Type} [Field k] [Field l]

namespace QP

/-- Path connected at every embedding. -/
class Linked (X : QP k) : Prop where
  connected (e : k →+* ℂ) : PathConnectedSpace (X.pt e)

lemma connected (X : QP k) [X.Linked] (e : k →+* ℂ) :
    PathConnectedSpace (X.pt e) := Linked.connected e

instance (X : QP k) [X.Linked] (i : k →+* l) : (X.bc i).Linked :=
  ⟨fun e => X.connected (e.comp i)⟩

instance (X : QP k) [X.AffCurve] : X.Linked :=
  ⟨Common.TruncPath.curve_pathConnected X.space⟩

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
