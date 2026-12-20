module

public import OAI.NumberTheory.BSD.Central.Deck.Plot
public import OAI.NumberTheory.BSD.Central.Deck.Story
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong

/-!
A plot supplies a story, by composing the two extensions on neutral stages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup} {D P : Deck G}

@[implicit_reducible]
def Plot.story (t : D.Plot P) : P.Story where
  M := D.A.N
  kM := D.k.N
  all_vol r hr := by
    let s := D.A.scaler r hr
    exact ⟨s.U.nobj s.neutral_U, s.rank_U⟩
  old := t.z.F.N.comp t.e.F.N
  linear_old := t.z.linear.N.comp t.e.linear.N

end OAI.NumberTheory.BSD.Deck
