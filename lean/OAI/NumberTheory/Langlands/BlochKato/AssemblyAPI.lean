module

public import OAI.NumberTheory.Langlands.BlochKato.Insertion
public import OAI.NumberTheory.Langlands.BlochKato.AxisFresh
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Invoice

/-!
# Replica assembly

Stage insertion laws, together with the toolkit of price laws valid at
every kit, yield pulse assembly in each replica.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

variable {L : Type} [Fintype L]

structure Engine.Assembled (E : Engine B) (S : Stencil G L) : Prop where
  insertion : E.Insertion S
  yields : E.YieldLaw S
  axisFresh : E.AxisFresh
  continuous_pay {A} {s : Script B.D A} (hs : s.Valid) :
    Continuous (fun z => E.pay ⟨s,z⟩)

namespace Kit

class AssemblyAPI : Prop where
  assembled {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [SecondCountableTopology G] [T2Space G]
      {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
      {K : Kit F} (h : K.Valid)
      {L : Type} [Fintype L] {S : Stencil G L}
      (i : K.engine.Insertion S) (d : PosReal) :
    (K.engine.repl d).Assembled S

theorem Valid.assembled [SecondCountableTopology G] [T2Space G]
    [AssemblyAPI] {K : Kit F} (h : K.Valid)
    {S : Stencil G L} (i : K.engine.Insertion S) (d : PosReal) :
    (K.engine.repl d).Assembled S :=
  AssemblyAPI.assembled h i d

end Kit
end OAI.NumberTheory.Langlands.BlochKato
