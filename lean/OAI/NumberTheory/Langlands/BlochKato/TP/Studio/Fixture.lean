module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Fast
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Compensates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding.BindingJacket
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rendered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Feasible

/-!
# From rectangular to signed slices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Cadre.Equipped (D : Cadre K) (R : Rates K) : Prop where
  rendered : Rendered D.b
  vertical : D.Vertical
  rect (U) : (D.rect U).OK R.catalog.pulse

structure Fixed.Decorated (S : Fixed K) (R : Rates K) : Prop where
  rendered : Rendered S.b
  vertical : S.Vertical
  signed (U) : (S.signed U).OK R.catalog.pulse
  feasible : S.P.Feasible R
  fast : S.P.Fast
  compensates : S.P.Compensates

structure Cadre.Binding.Fixture {D : Cadre K} {P : Packets K}
    (L : D.Binding P) (R : Rates K) : Prop where
  equipped : D.Equipped R
  natural : L.Natural
  decorated : L.fixed.Decorated R
  jacket (U) : (L.jacket U).OK R.catalog.pulse

class HaveFixtures : Prop where
  get : ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {D : Cadre K} {P : Packets K} {R : Rates K} [R.Valid],
    D.Equipped R → P.Feasible R → P.Fast → P.Compensates → ∃ L : D.Binding P, L.Fixture R

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
