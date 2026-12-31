module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid
public import OAI.NumberTheory.Langlands.BlochKato.EngineReplica
public import OAI.NumberTheory.Langlands.BlochKato.Mirror
public import OAI.NumberTheory.Langlands.BlochKato.Hydrated

/-!
# Workshop interface to Legendre transfer
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

structure Hydration (K : Kit F) : Prop where
  stage : K.engine.Hydrated
  repl (d : PosReal) : (K.engine.repl d).Hydrated
  flip (d : PosReal) : (K.engine.repl d).flip.Hydrated

class HydrationAPI : Prop where
  hydration {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
    {K : Kit F} (h : K.Valid) : K.Hydration

lemma Valid.hydration [SecondCountableTopology G] [T2Space G] [HydrationAPI]
    {K : Kit F} (h : K.Valid) : K.Hydration :=
  HydrationAPI.hydration h

end OAI.NumberTheory.Langlands.BlochKato.Kit
