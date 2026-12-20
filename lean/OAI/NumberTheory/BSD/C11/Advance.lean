module

public import OAI.NumberTheory.BSD.C10.Top.Available
public import OAI.NumberTheory.BSD.C05.Sep.Tests
public import OAI.NumberTheory.BSD.C11.A.Twin.CanPad
public import OAI.NumberTheory.BSD.Central.UltraSplit.Core
public import OAI.NumberTheory.BSD.C12.Recover.Realization

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11

public class Advance : Prop where
  step (a : ℕ) (ha : 0 < a) {G : PhaseGroup} {D : Deck G}
    (s : D.Story)
    (h : C10.Available s a)
    (sep : Sep.Admissible s.M)
    (pad : CanPad s)
    (sp : s.old.UltraSplit (Rot a)) :
    ∃ (I : Type) (e : D.Screen I), Nonempty (C12.Recover.Realization e a)

end OAI.NumberTheory.BSD.C11
