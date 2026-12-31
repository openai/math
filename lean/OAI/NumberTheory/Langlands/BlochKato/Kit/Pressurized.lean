module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Power
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid
public import OAI.NumberTheory.Langlands.BlochKato.EngineReplica

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open Section Mark Lab EN

class PowerAPI : Prop where
  power {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
    {K : Kit F} (h : K.Valid) (d : PosReal) : Pump.Power (K.engine.repl d)

lemma Valid.power [PowerAPI] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
    {K : Kit F} (h : K.Valid) (d : PosReal) :
    Pump.Power (K.engine.repl d) :=
  PowerAPI.power h d

end OAI.NumberTheory.Langlands.BlochKato.Kit
