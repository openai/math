module
public import OAI.NumberTheory.BSD.C12.Test.Prim
public import OAI.NumberTheory.BSD.C12.Align
public import OAI.NumberTheory.BSD.C07.Haar.Pin

public section

namespace OAI.NumberTheory.BSD.C12
open RankCircuits.EC

class AlignmentAPI : Prop where
  goal {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
    {a : ℕ} {E : Geo} {v : Fin (4*a) → C11.Multi a}
    (h : G.Standard) (hv : LinearIndependent ℝ v) (prim : s.Prim E v) :
    s.Goal E a

end OAI.NumberTheory.BSD.C12
