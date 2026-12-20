module
public import OAI.NumberTheory.BSD.C10.Twins.Display
public import OAI.NumberTheory.BSD.C10.Seat.Match

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness Stage Obj C11

class SpotTheorem : Prop where
  twins {G : PhaseGroup} {D : Deck G} {K : Type} {E : D.Shop K}
      {L : Stage} [L.Tensor]
      {P : Carrier L E.M} {π : P.Profile} (d : π.Display)
      {I : Idx} [Nonempty I] {X : E.M.Obj} {S : P.Seat I X} {A : Atlas X I}
      (h : S.Matches π A) :
    ∃ T : Twins false E I X, T.Good A.toScript ∧ T.Claims A.toScript ∧
      T.Check (fun w s x {_} i g => Horizontal ((A.col w).d s) (A.W w s) x i g)

end OAI.NumberTheory.BSD.C10
