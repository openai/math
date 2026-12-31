module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

/-- Linear conditions for the grating calculation. Supports both types of
gratings, high frequencies and the plate. The plate has stronger rate and
width restrictions, even in a wide program. -/
structure GrateShape (w : Width) (b : Skt) : Prop where
  «macro» : Packet.Macro w b
  modes : ∀ i, b i ≠ 0 → Label.isK i ∨ i = Label.plate ∨ i = -Label.plate
  timeD : ∀ i, Label.isD i → TrigonometricField.TSlow .narrow i (b i)
  rateD : ∀ i, Label.isD i →
    TrigonometricField.Rate Frame.ez (fun _ => ‖L‖⁻¹) (TrigonometricField.zenv .narrow i (b i))
  widthD : ∀ i, Label.isD i →
    ∀ x ∈ slab.dom, b i x ≠ 0 → ‖Frame.z x‖ ≤ ‖L‖

/-- Time window for grating programming, in particular silence in the
Early region of the last slab. -/
def GrateWindow (b : Skt) : Prop :=
  ∀ i x, x ∈ slab.dom → b i x ≠ 0 → -(22 * emissionTimescale) ≤ Frame.t x

abbrev gratingCost : Cost where
  lo := 0
  k := ‖A * J / K‖
  d := ‖Ad‖

/-- Allowed grating datum for the engine, in frozen density units.
Reality is imposed separately if needed. -/
structure Grating (w : Width) (b : Skt) : Prop extends GrateShape w b where
  -- For convenience: also follows from the tighter window.
  silent : Packet.Silent b
  window : GrateWindow b
  axis : ∀ i, b i ≠ 0 → Label.m i = 0
  size : Packet.WOver b tWeight Set.univ gratingCost

/-- Plate part, narrow. -/
structure PlateB (b : Skt) : Prop where
  «macro» : Packet.Macro .narrow b
  -- For convenience: also follows from the tighter window.
  silent : Packet.Silent b
  window : GrateWindow b
  modes : ∀ i, b i ≠ 0 → i = Label.plate ∨ i = -Label.plate
  norm_le : ‖b‖ ≤ ‖Ad‖
  rate : ∀ i, TrigonometricField.Rate Frame.ez (fun _ => ‖L‖⁻¹)
    (TrigonometricField.zenv .narrow i (b i))
  width : ∀ i x, x ∈ slab.dom → b i x ≠ 0 → ‖Frame.z x‖ ≤ ‖L‖

theorem GrateShape.of_K {w : Width} {b : Skt} (hm : Packet.Macro w b)
    (hk : ∀ i, b i ≠ 0 → Label.isK i) : GrateShape w b := by
  have hz (i : Label) (hi : Label.isD i) : b i = 0 := by
    by_contra h
    exact hk i h hi.1
  refine ⟨hm, fun i h => .inl (hk i h), ?_, ?_, ?_⟩
  · intro i hi
    rw [hz i hi, TrigonometricField.TSlow, map_zero]
    exact ⟨0, fun _ _ n => by simp⟩
  · intro i hi
    rw [hz i hi, map_zero]
    exact ⟨0, fun _ _ n => by simp⟩
  · intro i hi
    simp [hz i hi]

namespace GratingSpectrum

/-- Localization in speed. -/
structure Detuning (w : Width) (i : Label) (q : 𝓡) : Prop where
  le : ‖w.κ i * q - Label.ω i‖ ≤ w.zMax
  nearK : Label.isK i → ‖q - 1‖ ≤ ‖D‖ / ‖K‖
  nearD : Label.isD i → ‖q - 2‖ ≤ ‖L‖⁻¹

end GratingSpectrum

/-! ## Operator data -/

/-- Profile packets use incoming time `a` globally (same cap as the axial
coordinate), and speed `q`. -/
abbrev ProfilePkt := Packet (zTile.prod qBand.tile)

/-- Grating operators at the ideal level. -/
class GratingSpectrum where
  /-- Incoming profiles, without temporal carriers. -/
  spectra : Skt →L[𝓒] ProfilePkt
  /-- Injection for the engine: free transport. -/
  feed : Skt →L[𝓒] Qpkt
  /-- Frozen-envelope model, cut off outside the region of use. -/
  frost : Skt →L[𝓒] Qpkt

export GratingSpectrum (spectra feed frost)

/-- Injection advected by the background rather than constant speeds,
for the bed on the last interval. -/
class Birth where
  born : Skt →L[𝓒] Qpkt

export Birth (born)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
