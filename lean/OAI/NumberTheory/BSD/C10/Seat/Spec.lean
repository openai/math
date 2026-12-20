module

public import OAI.NumberTheory.BSD.C10.Seat.Match
public import OAI.NumberTheory.BSD.C10.Reactor.Good
public import OAI.NumberTheory.BSD.C11.B.AtlasNice
public import OAI.NumberTheory.BSD.C11.Script.Warps

public section

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage

/-- Restrict profile to the interval, coherently on all sheets
of words formed from it. -/
class SeatAPI : Prop where
  exists_atlas {L M : Stage} [L.Tensor] [M.Tensor] [L.Full] [M.Full]
      [L.TensorFlat] [M.TensorFlat] [L.TensorVol] [M.TensorVol]
      {P : Carrier L M} [P.Good] {I : Idx} [Nonempty I] {X : M.Obj}
      (S : P.Seat I X) (π : P.Profile) (h : S.Ready π) (pg : π.Good) :
    ∃ A, S.Matches π A ∧ A.Horizontal ∧ A.toScript.Warps

end OAI.NumberTheory.BSD.C10
