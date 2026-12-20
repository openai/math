module

public import OAI.NumberTheory.BSD.C10.Top.Available
public import OAI.NumberTheory.BSD.C09.Vol.Full
public import OAI.NumberTheory.BSD.Central.Deck.PlotStory

public section

namespace OAI.NumberTheory.BSD.C10

class VariationTheorem : Prop where
  thm {G : PhaseGroup} (A D : Deck G) (u : A.Plot D) (p : C09.Player A) [p.Full] :
    Available u.story p.N.a

end OAI.NumberTheory.BSD.C10
