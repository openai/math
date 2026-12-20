module

public import OAI.NumberTheory.BSD.Central.Deck.PlotStory
public import OAI.NumberTheory.BSD.C10.Sec.ActualAPI
public import OAI.NumberTheory.BSD.C10.Project.Film
public import OAI.NumberTheory.BSD.C10.Twins.Display
public import OAI.NumberTheory.BSD.C10.Reactor.Good

/-!
# Atmosphere for variation

A room is the whole space supporting the varied degree construction,
as well as corresponding horizontal definitions and their realizations.
Here we only expose the properties needed for the final assembly.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness Stage

class RoomAPI : Prop where
  room {G : PhaseGroup} {A D : Deck G}
    (u : A.Plot D)
    (a : Actual A) [a.Full] (k : a.L.KLin Kalg)
    (hl : a.P.Linear (fun _ => u.story.kM.toScalars) k.toScalars)
    {Ω : Sample} (X : XSystem a.engine Ω) :
    ∃ (K : Type) (E : D.Shop K) (c : Carrier a.engine.L E.M)
      (O : Outer X c) (π : c.Profile) (_ : c.Good),
      Nonempty (E.Flashback u.story) ∧
      c.F.Linear k.toScalars E.kM.toScalars ∧
      O.Good ∧ π.Good ∧ O.Film π ∧ Nonempty π.Display

end OAI.NumberTheory.BSD.C10
