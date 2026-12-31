module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Ray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance

/-!
# Horizontal docket input
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Aura ED

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {A : Aura K} {R : Rates K} {I : Batch} {d : Type} [Fintype d]
    {χ : Chime K d}

abbrev Pins (r : A.Rink R χ) (I : Batch) (S : Finset (Place ℚ)) :=
  ∀ x : ℕ, (d → GaussRat) → r.lamp.Slides I → Needle (A.dust I).X S Y.berth x

/-- Pivot gives a raw critical reading at lamp scale. -/
def CriticalRead (h : A.Shines R) (q : QBatch I) (r : A.Rink R χ)
    {S} (pin : Pins r I S) : Prop :=
  ∀ {x p}, r.active x → OnPitch χ p →
    ∀ {l e t}, Den e → (r.lamp.drum I).Rep e t l →
    ∀ {v u i f}, 1 ≤ u → Draw u i → ∀ tf : A.Tableau (perch x Y.berth v u) f,
    ∃ y, (h.lit q tf.high).lightWin.Rep (Flash * e) y ((pin x p l).pivot v u) ∧
      h.toStageLights.Traces q tf y (r.ray I x p v i t)

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
