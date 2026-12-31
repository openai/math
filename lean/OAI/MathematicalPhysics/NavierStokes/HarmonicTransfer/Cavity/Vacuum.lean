module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.VacuumBankSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.RestorationCriterion


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set Gap LayerCharging BankJump MovingLoop
open scoped Matrix FastPack

variable [Scale]

abbrev Pool := AsymptoticVector3 → 𝓡 × AsymptoticVector3

/-- Instantaneous data: physical exterior and branches in chart coordinates. -/
abbrev Site := Pool × (Side → Pool)

/-- Family of sites as vacuum. -/
def waterSet (w : Gap.Panel → Site) : Vacuum :=
  (fun s => (w s.1).1 s.2, fun i s => (w s.1).2 i s.2)

variable [Params] [FarApart]

/-- Reference exteriors, solved from jumps prescribed on the actual banks. -/
class Reference where
  site : Offer → 𝓡 → Site

export Reference (site)

/-- The reference exterior in families, allowing auxiliary parameter. -/
def family [Reference] (a : 𝓡 → Offer) : Vacuum :=
  waterSet fun p => site (a p.2) p.1

/-- Area coordinate of the bank. -/
def bank (a : Offer) : Side → Skin
  | .inner => a.1.1
  | .outer => a.1.1 + a.1.2

variable [MovingLoop] [Wind]

/-- Bank height from its area coordinate. -/
def rise (a : Offer) (i : Side) (p : 𝓡 × 𝓡) : 𝓡 :=
  height (p, cre (bank a i p))

/-- Bank position: chart at this height. -/
def bankX (a : Offer) (i : Side) (t : 𝓡) (z : Gap.Label) : AsymptoticVector3 :=
  rev z.2 (chartY ((t, z.1), cre (bank a i (t, z.1))))

section Trace
variable [BankJump]

/-- Both potential traces: inner plus prescribed difference gives outer. -/
def psiTrace (a : Offer) : Side → Skin
  | .inner => BankJump.potential a
  | .outer => BankJump.potential a + a.2.1

/-- Tangential traces: velocity dotted with meridian derivative of position
(normalized in reference arclength, i.e., normalized using g rather than bank length). -/
def cTrace (a : Offer) : Side → Skin
  | .inner => (respond a).1
  | .outer => (respond a).1 + stride a.2.1

/-- Flux traces (per reference arclength and angle). -/
def gTrace (a : Offer) : Side → Skin
  | .inner => (respond a).2
  | .outer => (respond a).2 + a.2.2

/-- Matching potential, tangential velocity, flux. -/
def Matches (w : Site) (a : Offer) (t : 𝓡) : Prop :=
  ∀ (i : Side) (z : Gap.Label),
    let p := (t, z.1)
    let h := rise a i p
    let fluid := w.2 i (coord z h)
    let τ := (g p)⁻¹ • dirDerivWithin univ (1, 0) (bankX a i t) z
    let az := dirDerivWithin univ (0, 1) (bankX a i t) z
    ‖h‖ ≤ ‖r p‖ * scalePowerNorm (-0.84) ∧
    fluid.1 = cre (psiTrace a i p) ∧
    fluid.2 ⬝ᵥ az = 0 ∧
    fluid.2 ⬝ᵥ τ = cre (cTrace a i p) ∧
    fluid.2 ⬝ᵥ az ⨯₃ τ = cre (gTrace a i p)

end Trace

/-- Extra-small flux jump for gradient control. -/
def Strong (a : Offer) (t : 𝓡) : Prop :=
  ∀ x, ‖a.2.2 (t, x)‖ ≤ ‖r (t, x)‖ ^ 2 * scalePowerNorm (-0.99)

/-- Off the reference surface (includes inside and outside). -/
def exterior (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  ∀ z : Gap.Label, rev z.2 (MovingLoop.Y (t, z.1)) ≠ x

/-- Chart from branch to physical coordinates. -/
def world (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  Gap.chart ((t, 0), x)

/-- In the broad aperture (height within T^(-0.05) times radius). -/
def Wide (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  |x 2| < Gap.broad (t, x 0)

/-- Axisymmetry of a branch, with zero azimuthal velocity. -/
def Spins (w : Site) (t : 𝓡) : Prop :=
  ∀ (i : Side) (x h : 𝓡), Wide t ![x, 0, h] →
    ∃ (φ : 𝓡) (v : 𝓡 × 𝓡), ∀ θ, w.2 i ![x, θ, h] = (φ, rev θ v)

/-- Sharp transverse norm. -/
def radial (x : AsymptoticVector3) : ℝ := max ‖x 0‖ ‖x 1‖

/-- Velocity gradient bounds. -/
structure Gentle (w : Site) (t : 𝓡) : Prop where
  physical {x} : exterior t x → ∀ d,
    ‖dirDerivWithin univ d (fun y => (w.1 y).2) x‖ ≤ scalePowerNorm (-0.99) * ‖d‖
  branch (i) {x} : Wide t x → ∀ d,
    ‖dirDerivWithin univ d (fun y => (w.2 i y).2) x‖ ≤
      scalePowerNorm (-0.99) * ‖dirDerivWithin univ d (world t) x‖
  axis {x} : exterior t x → radial (w.1 x).2 ≤ scalePowerNorm (-0.99) * radial x
  tube_axis (i) {x} : Wide t x → radial (w.2 i x).2 ≤ scalePowerNorm (-0.99) * radial (world t x)

/-- Joint jet test directions in time and parameter. -/
def control (slow : Bool) (R : ℝ) (t : 𝓡) : Set Gap.Panel :=
  {d | ‖d.1‖ ≤ (tempo slow t)⁻¹ ∧ ‖d.2‖ ≤ R}

/-- Physical cap: even when transverse width W shrinks, axial width one. -/
def physCap (slow : Bool) (R : ℝ) (t : 𝓡) (W : ℝ) : Set Spot :=
  control slow R t ×ˢ {d : AsymptoticVector3 | ‖d‖ ≤ 1 ∧ ‖d 0‖ ≤ W ∧ ‖d 1‖ ≤ W}

/-- Tube cap: unit angle, arclength normalized meridian, radius-scale height. -/
def tubeCap (slow : Bool) (R : ℝ) (t x : 𝓡) : Set Spot :=
  control slow R t ×ˢ {d : AsymptoticVector3 | ‖d 0‖ ≤ ‖g (t, x)‖⁻¹ ∧ ‖d 1‖ ≤ 1 ∧ ‖d 2‖ ≤ ‖r (t, x)‖}

/-- Allowed potential size (before spatial decay). -/
def psiAmp (t : 𝓡) : ℝ :=
  if ChargingGeometry.join ≤ t then scalePowerNorm (-0.99) else scalePowerNorm 1

/-- Field jet bounds, including spatial decay. -/
structure Bounds (slow : Bool) (R : ℝ) (B : Set Gap.Panel) (V : Vacuum) : Prop where
  phi {p x W} : p ∈ B → exterior p.1 x → 0 < W → (∀ y, W ≤ ‖r (p.1, y)‖) →
    JetBound (physCap slow R p.1 W) (fun s => (V.1 s).1) (p, x)
      (psiAmp p.1 / max 1 ‖x‖)
  vel {p x W} : p ∈ B → exterior p.1 x → 0 < W → (∀ y, W ≤ ‖r (p.1, y)‖) →
    JetBound (physCap slow R p.1 W) (fun s => (V.1 s).2) (p, x)
      (scalePowerNorm (-0.99) / max 1 ‖x‖ ^ 2)
  tube_phi (i) {p x} : p ∈ B → Wide p.1 x →
    JetBound (tubeCap slow R p.1 (x 0)) (fun s => (V.2 i s).1) (p, x) (psiAmp p.1)
  tube_vel (i) {p x} : p ∈ B → Wide p.1 x →
    JetBound (tubeCap slow R p.1 (x 0)) (fun s => (V.2 i s).2) (p, x) (scalePowerNorm (-0.99))

/-- In isolation aperture, thin enough to avoid other passes. -/
def Thin (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  |x 2| < Gap.width (t, x 0)

/-- Physical field domain for base B. -/
def sea (B : Set Gap.Panel) : Set Spot :=
  {s | s.1 ∈ B ∧ exterior s.1.1 s.2}

/-- Both branches in a wide tube; agreement in isolation width. -/
structure Brine (B : Set Gap.Panel) (V : Vacuum) : Prop where
  physical : Fluid Prod.snd (sea B) V.1
  branch (i) : Fluid (fun s => world s.1.1 s.2) (Gap.wide B) (V.2 i)
  per (i) {p x y} : p ∈ B → Wide p.1 x → Wide p.1 y →
    Like 1 (label x) (label y) → x 2 = y 2 → V.2 i (p, x) = V.2 i (p, y)
  agree {i p x} : p ∈ B → Thin p.1 x → onSide i 0 (x 2) →
    V.1 (p, world p.1 x) = V.2 i (p, x)

/-- Results on families, including velocity jump at reference. -/
structure Joint (slow : Bool) (R : ℝ) (B : Set Gap.Panel) (V : Vacuum) : Prop extends
    Bounds slow R B V, Brine B V where
  jump_vel {p} : p ∈ B → ∀ z,
    ‖(V.2 .outer (p, coord z 0)).2 - (V.2 .inner (p, coord z 0)).2‖ ≤
      scalePowerNorm (-0.99) * weight (p.1, z.1)

/-- Window for family estimates: charging times × closed parameter ball. -/
def window (R : ℝ) : Set Gap.Panel := hours.dom ×ˢ {z | ‖z‖ ≤ R}

variable [BankJump] [Reference]

/-- The bank solver comes with vacuum fields.

On `Valid` inputs we get the interface in `BankGood`, matching and
field claims, rigid dependence on input, and joint field claims for
a family analytic in the auxiliary parameter on a slightly bigger
ball than where we run the estimates. -/
class RefGood : Prop where
  bank : BankGood
  match_bank {slow a t} : Valid slow a → t ∈ hours.dom → Matches (site a t) a t
  gentle {slow a t} : Valid slow a → t ∈ hours.dom → Strong a t → Gentle (site a t) t
  spins {slow a t} : Valid slow a → t ∈ hours.dom → Spins (site a t) t
  rig (slow) {t x} : t ∈ hours.dom → exterior t x →
    RigOn (fun a => (site a t).1 x) {a | Valid slow a}
  branch_rig (slow i) {t x} : t ∈ hours.dom → Wide t x →
    RigOn (fun a => (site a t).2 i x) {a | Valid slow a}
  joint {R} {c : 𝓡} {a : 𝓡 → Offer} {slow B} : 0 < R → R < ‖c‖ →
    Disc (fun z => a (c * z)) → (∀ z, ‖z‖ < ‖c‖ → Valid slow (a z)) →
    B ⊆ window R → Joint slow R B (family a)

end HarmonicTransfer.Cavity

end

end OAI.MathematicalPhysics.NavierStokes
