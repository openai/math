module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.LayerChargingDial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stage
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Itin.PhaseAtlasesOnEachLane


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerCharging

/-! ## Dials compatible with phase memory (Paper II A6/A13) -/

section

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack
variable [Scale] [Params]

open AxisymmetricTransport

/-- Centered angular coordinate in terminal length units. -/
def Dial.beat (d : Dial) (α : 𝓡) : 𝓡 :=
  cbar d.period α / Slot.rStar

/-- Test for licensing a label: axisymmetry and narrow detuning
(allowing the axial frequency to be bent by an azimuthal mode). -/
def Matchstick (q : 𝓡) (i : Label) : Prop :=
  Label.m i = 0 ∧ ∃ j : Label, Label.tl j = Label.tl i ∧ j.2 = i.2 ∧
    ‖Label.k j * q - Label.ω i‖ ≤ ‖rho‖

/-- Dial parameters compatible with phase memory. In particular, high
envelope rate on heated points; there license at least every label
passing the detuning test. -/
structure Pitch (b : Block) (s : Strip) (d : Dial) : Prop where
  qRate : banked b s ∨ padded b s → d.qRate = ‖Bf‖
  bare : ¬(banked b s ∨ padded b s) → d.Bare
  shift : ¬banked b s → d.shift = 0

  rate_hot {q α} : Itin.heat b s q (d.beat α) → d.rate q α = ‖Om / Slot.rStar‖
  rate_cool {q α} : banked b s ∨ padded b s → ¬Itin.heat b s q (d.beat α) →
    d.rate q α = ‖Bf‖ / max (‖Itin.slope b s‖ * stretch) ‖cbar d.period α‖
  rate_ge (q α) : banked b s ∨ padded b s →
    ‖Bf‖ / max (‖Itin.slope b s‖ * stretch) ‖cbar d.period α‖ ≤ d.rate q α

  chi_small {q p} : banked b s → q ∈ qBand.dom → Itin.HotPhase p →
    ∀ᶠ x : 𝓡 × 𝓡 in 𝓝 (q, Slot.rStar * p), d.chi x.1 x.2 = x.1 * x.2
  beat_chi {q α} : banked b s → q ∈ qBand.dom →
    Itin.HotPhase (d.beat α) ∨ Itin.HotPhase (d.beat (d.chi q α) / q) →
    d.beat (d.chi q α) / q = d.beat α
  beat_chi_norm {q} (α) : q ∈ qBand.dom → ‖d.beat (d.chi q α)‖ = ‖d.beat α‖

  license_hot {q α i} : i ∈ d.license q α → i ≠ 0 → Itin.heat b s q (d.beat α)
  license_of_matchstick {q α i} : Itin.heat b s q (d.beat α) →
    Matchstick q i → i ∈ d.license q α
  weight (α i) : (d.weight α).w i = (rampWeight (-d.beat α)).eval i
  weight_itin {q α i} : i ∈ d.license q α →
    (d.weight α).w i = (Itin.weight q (d.beat α)).w i

class Choir.Law [MovingLoop] [Skyline] [Choir] : Prop where
  period (b s) : (dial b s).period = MovingLoop.len ChargingGeometry.calm
  ang (b s) : (dial b s).ang = Skyline.ang b s
  pitch (b s) : Pitch b s (dial b s)

export Choir.Law (pitch)

variable {b : Block} {s : Strip} {d : Dial}

theorem Pitch.tail (hd : Pitch b s d) (hb : .reserve ≤ b) : d.Bare := by
  apply hd.bare
  rw [banked_iff, padded_iff]
  cases b <;> simp <;> exact (by decide : ¬(_ ≤ _)) hb |>.elim

theorem Pitch.qRate_le (hd : Pitch b s d) : d.qRate ≤ ‖Bf‖ := by
  by_cases h : banked b s ∨ padded b s
  · exact (hd.qRate h).le
  · rw [(hd.bare h).qRate_one, norm_cpowN, Real.one_le_exp_iff]
    norm_num [Ex.Bf, Ex.b]

end

/-!
## Density profile constraints during charging and quieting

Paper II A4 and A6. The profile is the excess above a tiny floor. On
the front it is permitted to be very large (useful for perturbations),
but the angular mean must be small. On reserves the full profile must be
small. A stricter test is used for actual densities.
-/

open Analysis.AsymptoticField
open scoped FastPack

section

variable [Scale] [Params] [FarApart] [MovingLoop] [Choir] [Layout]

/-- Excess density input. Independent of base tile
(slot time and imposed loop label), in lifted variables. Tail
bound accounts for velocity squared in physical effects. -/
structure Profile (slow red : Bool) (b : Block) (s : Strip) (M : Echo) : Prop where
  clear : ClearEcho slow (dial b s) M
  mute : slow = true → (dial b s).osc M = 0
  off {x} : x ∈ plain.dom → x.2 ∉ (dial b s).ang → ∀ i α, M i (x, α) = 0
  fixed {y q α} {p p'} : ((p, y), q) ∈ plain.dom → ((p', y), q) ∈ plain.dom →
    ∀ i, M i (((p, y), q), α) = M i (((p', y), q), α)
  front {x} : b < .reserve → x ∈ plain.dom →
    (dial b s).At M x (scalePowerNorm 21000)
  mean : b < .reserve → ‖(dial b s).avg M‖ ≤ scalePowerNorm (-2.9999)
  tail_cap {x} : .reserve ≤ b → x ∈ plain.dom →
    (dial b s).At M x (purse red / max 1 ‖lab b s x.2‖ ^ 2)

/-- Admissibility test in `ProtocolLaw`. `slow` is for plain, slowly
varying solver data; `red` allows larger tail densities. -/
structure Ready (slow red : Bool) (l : Load) : Prop where
  stress : ‖l.1‖ ≤ scalePowerNorm (-100000)
  profile (b s) : Profile slow red b s (l.2 b s)

variable [Protocol] [Skyline]

class ProtocolLaw : Prop where
  valid_iff {slow red l} : Valid slow red l ↔ Ready slow red l
  thread_apply (b s) {x} : x ∈ plain.dom → thread b s x = (Skyline.thread b s x.2 : 𝓒) ^ 2
  thread_clear (b s) : Clear true 1 (thread b s)
  thread_norm (b s) : ‖thread b s‖ ≤ 1

export ProtocolLaw (valid_iff thread_apply thread_clear thread_norm)

theorem Protocol.Valid.ready [ProtocolLaw] {slow red l} (h : Valid slow red l) : Ready slow red l :=
  valid_iff.mp h

end

section

open Skyline

variable [Scale] [Params] [Layout] [Skyline] [ChargingGeometry.Selected]
  [MovingLoop] [Choir] [Choir.Law] [SkylineLaw] {b : Block} {s : Strip}

theorem dial_gate {q} (ha : q ∈ (dial b s).ang) : gate b s q = 1 :=
  SkylineLaw.gate_of_ang (Choir.Law.ang b s ▸ ha)

theorem ang_gate {q} (ha : q ∈ (dial b s).ang) : gate b s q ≠ 0 :=
  (dial_gate ha).trans_ne one_ne_zero

end

/-!
## Positive widths through the charging solver

For actual programs there is a strict pedestal test. The size condition
on the pedestal will also allow interpolation of relative derivative bounds.
-/

variable [Scale] [Params] [FarApart] [MovingLoop]

/-- Strict neighborhood corresponding to the symbol cap. -/
def Dial.Close (d : Dial) (x y : EchoPt) : Prop :=
  plainNear false d.qRate x.1 y.1 ∧ ‖y.2 - x.2‖ < (d.rate x.1.2 x.2)⁻¹

/-- Leading coefficient of density input, including the floor. -/
def pedestal (M : Echo) (x : EchoPt) : 𝓒 := M 0 x + ns (-20000)

structure Firm (d : Dial) (M : Echo) : Prop where
  lower {x} : x ∈ drum.dom → ns (-20000) ≤ cre (pedestal M x)
  lt {x i} : x ∈ drum.dom → i ≠ 0 → ‖M i x‖ < ‖pedestal M x‖
  stable {x y} : x ∈ drum.dom → y ∈ drum.dom → d.Close x y →
    ‖pedestal M x‖ = ‖pedestal M y‖

def Actual [Choir] (l : Load) : Prop := ∀ b s, Firm (dial b s) (l.2 b s)

/-- Analogous output test. -/
structure Positive (d : Dial) (g : Echo) : Prop where
  pos {x} : x ∈ drum.dom → 0 < cre (g 0 x)
  lower {x} : x ∈ drum.dom → scalePowerNorm (-20010) ≤ ‖g 0 x‖
  lt {x i} : x ∈ drum.dom → i ≠ 0 → ‖g i x‖ < ‖g 0 x‖
  stable {x y} : x ∈ drum.dom → y ∈ drum.dom → d.Close x y →
    ‖g 0 x‖ = ‖g 0 y‖

/-- Relative closeness of two density profiles, compared to pedestal. -/
def ClosePop (δ : ℝ) (M M₀ : Echo) : Prop :=
  ∀ x ∈ drum.dom, ∀ i, ‖M i x - M₀ i x‖ ≤ δ * ‖pedestal M₀ x‖

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
