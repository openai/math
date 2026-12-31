module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

namespace Compact

abbrev Coord := ((𝓡 × 𝓡) × 𝓡) × 𝓡

/-- Phase for free streaming at axial speed q, temporal frequency ω.
The angular wave is not included, per our packet convention. -/
def phase (i : Label) (t z q : 𝓡) : 𝓡 := Label.ω i * (z / q - t)

/-- Clip the axial variable beyond the relevant range of the free phase. -/
def zclip (z : 𝓡) : 𝓡 :=
  z * ccut (emissionTimescale ^ 2) z

/-- Negative free phase multiplier (clipped at large ‖z‖). -/
def chirp (i : Label) : TrigonometricField qSlab :=
  TrigonometricField.build qSlab fun x =>
    wave (-phase i (Frame.t x) (zclip (Frame.z x)) x.2)

/-- Axial envelope rate for particles. -/
def envRate (w : Width) (x : Coord) : ℝ :=
  max (eraRate w (Frame.t x)) (eraRate w (Frame.t x - Frame.z x / x.2))

/-- Basic conormal axial rate after removing the speed-dependent free phase. -/
def phaseRate (z : 𝓡) : ℝ :=
  ‖B‖ / max 1 ‖z‖

/-- Speed neighborhoods containing the injected beams. -/
def Central (q : 𝓡) : Prop := ‖q - 1‖ < 1 ∨ ‖q - 2‖ < 1

open Classical in
/-- Actual axial rate after removing the speed-dependent free phase. -/
def xRate (w : Width) (z q : 𝓡) : ℝ :=
  max (max (phaseRate z) (zRate w z))
    (if w = .wide ∧ ‖z‖ ≤ ‖emissionTimescale‖ ∧ Central q then w.tRate else 0)

/-- Rate for radial (joint z,q) derivatives. -/
def radialRate (w : Width) (z : 𝓡) : ℝ :=
  if w = .wide ∧ 0 < z then max ‖B‖ (min ‖emissionTimescale‖ ‖z‖) else ‖B‖

/-- Radial direction. In the far field beyond transport distance, test
ordinary speed derivatives instead. -/
def radial (x : Coord) : Coord :=
  (if ‖Frame.z x‖ ≤ ‖emissionTimescale‖ then Frame.z x else 0) • Frame.ez + (0, x.2)

/-- Rate estimate in the radial direction (tests powers of a constant
directional derivative at each point). -/
def Radial (w : Width) (f : TrigonometricField qSlab) : Prop :=
  ∃ A, ∀ x ∈ qSlab.dom, TrigonometricField.RateAt (radial x) (radialRate w (Frame.z x)) f x A

/-- Speed derivative rate after removing the free phase. Useful for
extracting scalar profiles. -/
def qRate (w : Width) (z q : 𝓡) : ℝ :=
  max (radialRate w z) (if ‖z‖ ≤ ‖emissionTimescale‖ then ‖z‖ * xRate w z q else 0)

/-- Conditions on a single coefficient. Both ordinary symbol rates (t,z) and
free-gauge rates are used. No time support or size is part of the definition. -/
structure Symbol (w : Width) (i : Label) (f : TrigonometricField qSlab) : Prop where
  t : TrigonometricField.TSlow w i f
  z : TrigonometricField.Rate Frame.ez (envRate w) (TrigonometricField.zenv w i f)
  far : ∀ x ∈ qSlab.dom, ‖emissionTimescale‖ < ‖Frame.z x‖ → w.κ i ≠ 0 → f x = 0
  x : TrigonometricField.Rate Frame.ez (fun y => xRate w (Frame.z y) y.2) (chirp i * f)
  rad : Radial w f

end Compact

/-- Compact-speed packet symbol predicate. -/
def CompactSym (w : Width) (f : Qpkt) : Prop := ∀ i, Compact.Symbol w i (f i)

theorem CompactSym.t {w} {f : Qpkt} (hf : CompactSym w f) : Packet.TSlow w f :=
  fun i => (hf i).t

/-! ## Speeds, travel, weights -/

namespace Compact

def speedFld : TrigonometricField qSlab :=
  TrigonometricField.build qSlab fun x => x.2

/-- Speed-coordinate packet, i.e. `q` in the compact lanes. -/
def speed : Qpkt := Pack.single 0 speedFld

/-- Horizontal travel derivative at the reference speed. -/
def travel : Qpkt →L[𝓒] Qpkt :=
  Packet.dt + (ContinuousLinearMap.mul 𝓒 Qpkt speed).comp Packet.dz

theorem travel_apply (f) : travel f = Packet.dt f + speed * Packet.dz f := rfl

theorem travel_mul (f g) :
    travel (f * g) = travel f * g + f * travel g := by
  rw [travel_apply, travel_apply, travel_apply, Packet.pd_mul, Packet.pd_mul]
  ring

/-- Admissible startup weights: either the particle weight or 1. -/
class Weight (u : Coord → Wt) : Prop where
  cases : u = pWeight ∨ u = 1

instance : Weight pWeight := ⟨.inl rfl⟩
instance : Weight 1 := ⟨.inr rfl⟩

open HarmonicTransfer.Frame in
theorem same_weight {x y : Coord} {w : Width} (u : Coord → Wt) [Weight u]
    (hx : x ∈ qSlab.dom)
    (hz : ZNear w (z x) (z y)) (ht : ‖t y - t x‖ < ‖Time.rise‖) : u x = u y := by
  rcases Weight.cases (u := u) with rfl | rfl
  · exact pWeight_eq (Panel.t_dom hx) ((norm_sub_rev ..).trans_lt ht) hz
  · rfl

end Compact

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
