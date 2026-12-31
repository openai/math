module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Battery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Orb
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance

/-!
# Battery supply
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K}

abbrev Crown.Orb.battery {A : Aura K} {a : A.Sound R}
    {l S} (f : Crown.Orb a l S) (taxed : Pixel.Taxed l S) :
    Battery A R l S f.I :=
  ⟨a, taxed, f.fleet, f.works, f.lease⟩

/-- As in `Summit.ascend`, but take an arbitrary battery size. -/
theorem Crown.Summit.battery [ContactMarginal K] [PrimeDistribution K] [R.Valid]
    (g : Crown.Summit R) (pixel : Pixel.Kit R) (h : SoundAPI) :
    BatteryAPI R := by
  intro A l S stage face taxed I
  have h := h K R A stage
  obtain ⟨m, pol⟩ := g.polish h I
  have q := I.alloySize
  obtain ⟨man, license⟩ := g.lower h.toStageLights q h.rig pixel face (h.clear q)
    (h.air q _) (h.boarded q) pol.bottom
  obtain ⟨det, f, guide, works, _⟩ :=
    g.kinematics h.toShines h.toAlloy I m man pol.ok pol.pays pol.stirs l S taxed
  exact ⟨⟨h, taxed, f, works, license guide det⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP
