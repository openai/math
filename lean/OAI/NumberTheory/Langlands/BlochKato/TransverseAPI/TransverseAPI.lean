module

public import OAI.NumberTheory.Langlands.BlochKato.Radar.Valid
public import OAI.NumberTheory.Langlands.BlochKato.Corner
public import OAI.Analysis.Langlands.Age.Valid

/-!
# Transverse calculus result

This API is global. It allows obtaining a radar for each section system.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section

class TransverseAPI : Prop where
  radar {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [SecondCountableTopology G] [T2Space G]
      {B : Surface G} {F : Fam B.D}
      (hb : B.score.Valid) (hfin : B.goodᶜ.Finite)
      (hf : F.Valid) (c : Corners F) :
      ∃ R : Radar F, R.Valid ∧ ∀ σ, c.Lifts σ → R.symm σ

end OAI.NumberTheory.Langlands.BlochKato
