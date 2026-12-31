module

public import OAI.Analysis.Langlands.Age.Valid
public import OAI.NumberTheory.Langlands.BlochKato.Mechanical
public import OAI.NumberTheory.Langlands.BlochKato.Engine.Fine

/-!
# Workshop engine theorem interface

Includes energy, exceptional prism in the replica.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open Analysis.Langlands


open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

/-- Energy-level workshop outputs. -/
structure Output (K : Kit F) : Prop extends K.Mechanical where
  energy : K.engine.Energy
  fine (d : PosReal) : (K.engine.repl d).Fine
  flip (d : PosReal) : (K.engine.repl d).flip.Fine

class OutputAPI : Prop where
  output {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
    {K : Kit F} (h : K.Valid) (rich : Age.Rich G) : K.Output

lemma Valid.output [SecondCountableTopology G] [T2Space G] [OutputAPI]
    {K : Kit F} (h : K.Valid) (rich : Age.Rich G) : K.Output :=
  OutputAPI.output h rich

end OAI.NumberTheory.Langlands.BlochKato.Kit
