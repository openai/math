module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid
public import OAI.NumberTheory.Langlands.BlochKato.EngineReplica

/-!
# Workshop invoice API

Stage price formula and replica limit law as needed by
the energy branch of the workshop. See also descent for more properties.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

structure Invoice (K : Kit F) : Prop where
  bills {A} {m : Act K.remote A} (h : m.Valid) : K.Bills m (K.pay m)
  zero (A) : K.pay (0 : Act K.remote A) = 0
  pays (d : PosReal) : K.engine.Pays d

class InvoiceAPI : Prop where
  invoice {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
    {K : Kit F} (h : K.Valid) : K.Invoice

lemma Valid.invoice [InvoiceAPI] [SecondCountableTopology G] [T2Space G]
    {K : Kit F} (h : K.Valid) : K.Invoice :=
  InvoiceAPI.invoice h

end OAI.NumberTheory.Langlands.BlochKato.Kit
