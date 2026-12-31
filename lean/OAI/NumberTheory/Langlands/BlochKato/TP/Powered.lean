module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Battery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.MotionProjection

/-!
Battery supply at all epochs. Also imports motion APIs for applications.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Powered (R : Rates K) : Prop where
  battery : ∀ {epochIndex : Unit} [epoch : Epoch epochIndex], BatteryAPI (epoch := epoch) R
  zoom : ∀ {epochIndex : Unit} [epoch : Epoch epochIndex] (E : Point), Nonempty (Zoom (epoch := epoch) E)

end OAI.NumberTheory.Langlands.BlochKato.TP
