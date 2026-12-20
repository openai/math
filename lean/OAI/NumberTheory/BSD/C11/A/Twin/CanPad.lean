module

public import OAI.NumberTheory.BSD.Central.Deck.Story

@[expose] public section
namespace OAI.NumberTheory.BSD.C11

open HeckeWeil.AR

def CanPad {G : PhaseGroup} {D : Deck G} (s : D.Story) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (P : s.M.Obj) (p : D.A.N.Obj),
    Nonempty (s.old.Link P p) ∧ |P.vol - 1| ≤ ε ∧
    ∃ U : (D.A.nb p).Cut,
      D.Code (D.A.nb p) U ∧ p.vol - len U ≤ ε ∧
      (((D.A.nb p).D.lawOn U).shift 1).absMean ≤ ε

end OAI.NumberTheory.BSD.C11
