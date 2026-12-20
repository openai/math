module

public import OAI.NumberTheory.BSD.C07.Melt.Fridge
public import OAI.NumberTheory.BSD.C06.Marked.Spec
public import OAI.NumberTheory.BSD.Central.Arith.Ext

@[expose] public section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C07

open Trial

/-- For prescribed fuels, given arbitrarily many axes, in a common strong
extension obtain systems in which each trial can be thawed; in fact, for
each pair we provide a coherent square of thawings. -/
class Chill [RFClosed] : Prop where
  build {S : ArithSys} {E : Geo} [S.A.Dense] [S.A.Trimmed]
    (h : C06.Marked S E (geoMarkAlg E .E))
    (fuel : Index → S.A.Bundle)
    (hn : ∀ i, (fuel i).Neutral) (hp : ∀ i, 0 < (fuel i).rank) :
    ∃ (T : ArithSys) (e : S.Ext T) (K : ℝ), T.A.Dense ∧ T.A.Trimmed ∧ 0 < K ∧
      ∀ (fuel' : Index → T.A.Bundle), (∀ i, e.F.Link (fuel i) (fuel' i)) →
      ∀ (ι : Type) [Finite ι],
        ∃ F : Fridge T E ι fuel', F.Valid K

end OAI.NumberTheory.BSD.C07
