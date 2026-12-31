module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IncomingGratingOperators

/-!
# Plate and pilot data

One axisymmetric grating generates our “plate” wave. Two uses:
* quadratic flux to offset the through-flow in the central jet;
* favorable drift at the inner edge (cf. Paper II, “Slow streams and
  the sign of the drift”). For this we set target estimates here,
  describing the axial velocity trace on the graph in terms of a
  `Pilot`: `Tracks`.

We make this prescription before solving for the other wave data;
see `PlateFacts`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

/-- Fields related to the plate-wave prescription and its effect at the inner edge. -/
class Plate where
  /-- Target displacement (to first order at the plate frequency). -/
  data : Skt
  /-- Pilot high temporal axial velocity (approximation). -/
  high : Skt
  /-- Pilot low temporal axial velocity (zero-label). -/
  low : TrigonometricField slab
  /-- Pilot effective drift after averaging the high temporal velocity. -/
  drift : TrigonometricField slab

/-- Admissible grating: to generate `Plate.data` we prescribe its
negative in the frozen density. -/
class PlateLaw [Plate] : Prop where
  legal : PlateB (-Plate.data)
  real : star Plate.data = Plate.data

/-! ## Pilot and axial trace targets -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [Frame X] {b : Tile X}

abbrev pilotErr : ℝ := Real.exp (-Ex.b / 10)

/-- Leading pilot signal for the slow edge solver. `d` is drift, `l` low
temporal velocity contribution, `h` high one. The identity represents
the Stokes drift of the traveling wave (phase speed 2). -/
structure Pilot (d l : TrigonometricField b) (h : Packet b) : Prop where
  d_real : star d = d
  d_emissionTimescale : d.Rate Frame.et (fun _ => ‖emissionTimescale‖⁻¹)
  d_static : ∀ x ∈ b.dom, ¬ Era (Frame.t x) → TrigonometricField.pd Frame.et d x = 0
  d_z : d.Rate Frame.ez (fun x => eRate .narrow (Frame.t x) (Frame.z x))
  d_zL : d.Rate Frame.ez (fun _ => ‖L‖⁻¹)
  d_nonneg : ∀ x ∈ b.dom, 0 ≤ cre (d x)
  d_silent : ∀ x ∈ b.dom, Early (Frame.t x) → d x = 0
  d_far : ∀ x ∈ b.dom, ‖B‖ < ‖Frame.z x‖ → d x = 0
  d_bound : ‖d‖ ≤ ‖U‖ * ‖kd‖
  h_good : Packet.Good .narrow h
  h_low : h.part Label.low = 0
  h_bound : ‖h‖ ≤ ‖Ad‖ * ‖kd‖
  h_travel : ‖Packet.dt h + 2 * Packet.dz h‖ ≤ pilotErr * ‖Ad‖
  drift : (h * h).part Label.low = 2 * (Pack.single 0 d - Pack.single 0 l)

/-- A far-wake allowance (larger than our low-velocity error tolerance
but confined to the zero mode thanks to the support conditions
in `Packet.Good`, with gain from axial differentiation). -/
structure DistantWake (w : Packet b) : Prop where
  good : Packet.Good .narrow w
  sparse : ∀ i x, x ∈ b.dom → ‖Frame.z x‖ ≤ ‖B‖ → w i x = 0
  bound : ∀ i x, x ∈ b.dom →
    ‖w i x‖ ≤ pilotErr / (‖emissionTimescale‖ * zRate .narrow (Frame.z x))

/-- The velocity change v is well captured by the given pilot signals. -/
structure Tracks (l : TrigonometricField b) (h v : Packet b) : Prop where
  bound : ‖v‖ ≤ Real.exp (-0.41)
  high : ‖v.part (fun i => ¬Label.low i) - h‖ ≤ pilotErr * ‖Ad‖
  low : ∃ w : Packet b, DistantWake w ∧
    ‖v.part Label.low - Pack.single 0 l - w‖ ≤ pilotErr * ‖U‖

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
