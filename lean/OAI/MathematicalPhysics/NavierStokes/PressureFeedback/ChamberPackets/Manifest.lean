module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.FamilyDefs
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Data
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Lens
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.VX.GevreyBound

/-!
# Visiting the rough chamber

Real input/output vocabulary for the Paper III viscous solver.
Reference, loads, launches, movies; these needn't mention the
approximate equations used to construct the movies. See also:

* `RN.Score`: solver interface and validation preview;
* `VX.License`: eventual license applied in the blowup construction;
* `III.Exact.D`: statement of persistence (also measurable inputs).

**Coarse** through second variation and **unit** (sharp)
through first under extra launch and load hypotheses. For both,
track a narrow voucher rate $W^{-1}$. `VX` for vocabulary used
in presenting the license, `RN` more internal to the solver.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open Set Chamber
open scoped FastNormed FastVector FastPacket ContDiff

namespace VX

/-! ## Bounds relative to the reference flow -/

variable (p : CostBounds) (s : Schedule)

/-- Input smallness price (same as `Entry.tiny`). -/
def small (W : ℝ) := (W ^ 1000)⁻¹

/-- Available precision between earlier prices and $V$. -/
structure Voucher (W : ℝ) : Prop where
  low : p.a 997 ≤ W
  high : W ≤ p.V ^ (0.000001 : ℝ)

/-! ## Wind prices -/

/-- Working region: current nominal image. -/
def workspace {p : CostBounds} (c : Camera p) (f : Staff) (t : ℝ) := f.Y₀ t '' c.work

/-- Buffer on a transported region, with thickness factor (typically 1 or 2). -/
def buffer (p : CostBounds) (f : Staff) (s : Set R3) (thickness : ℝ) (t : ℝ) : Set R3 :=
  {y | ∃ x ∈ s, ‖y - f.Y₀ t x‖ ≤ thickness / p.a 286}

/-- Buffered clearance region (corresponding to the chart core,
not the entire work ball). -/
def zone {p : CostBounds} (c : Camera p) (f : Staff) := buffer p f (c.e '' c.C 1000)

/-- Buffered working region. -/
def perimeter {p : CostBounds} (c : Camera p) (f : Staff) := buffer p f c.work

section

variable {p} (c : Camera p) (f : Staff)

/-- Split `F` into a Gevrey-2 field `g` of radius `p.S⁻¹` and a remainder. On the
buffered workspace the remainder costs at most `D` through order 500. The global estimate
is through order `k` and allows an additional cost of `p.S`. On the clearance region
we also require pointwise smallness. -/
structure Split (thickness : ℝ) (k : ℕ) (F g : Field) (D : ℝ) : Prop where
  gevrey : GevreyBound p.S s g D
  rough : ∀ t ∈ s.I, JetBoundOn 500 1 1 (F t - g t) (perimeter c f thickness t) D
  outer : ∀ t ∈ s.I, JetBoundOn k 1 1 (F t - g t) univ (D + p.S)
  tiny : ∀ t ∈ s.I, ∀ x ∈ zone c f thickness t,
    ‖F t x - g t x‖ ≤ (p.x 10)⁻¹

/-- Space regularity gauge for an ambient. -/
def SpaceCost (k : ℕ) (F : Field) (D : ℝ) : Prop :=
  ∃ g, CxRPer ∞ s.L g s.I ∧ Split s c f 1 k F g D

/-! ## Load packages -/

structure Clean (A : Load) : Prop where
  reg : A.Reg s.L s.I
  div : ∀ t ∈ s.I, coordDivergence (A.H t) = 0

/-- At the base: ambient load close in the Split sense, speed near one
and viscosity near $V^{-2}$. -/
structure Climate (W : ℝ) (A : Load) : Prop extends Clean s A where
  ambient : SpaceCost s c f 96 (A.H - s.H) (small W)
  speed : ∀ t ∈ s.I, |A.σ t - 1| ≤ small W
  visc : ∀ t ∈ s.I, |A.ν t * p.V ^ 2 - 1| ≤ small W

/-- Coarse test for a first or second coefficient load. -/
structure Rider (A : Load) : Prop extends Clean s A where
  ambient : SpaceCost s c f 96 A.H (p.big 928.2)
  speed : ∀ t ∈ s.I, |A.σ t| ≤ p.big 928.2
  visc : ∀ t ∈ s.I, |A.ν t| ≤ p.big 928.2

/-- Load data to order two. Convention throughout:
subscript two is the coefficient, not the derivative. -/
structure Loadout where
  A : Load
  A₁ : Load
  A₂ : Load

/-- Complete coarse load and voucher test. -/
structure Eligible (W : ℝ) (l : Loadout) : Prop where
  voucher : Voucher p W
  climate : Climate s c f W l.A
  first : Rider s c f l.A₁
  second : Rider s c f l.A₂

/-- Sharp credentials for the rescaled first rider.
A proxy wind for pricing the compact momentum is also provided;
regular, but no quantitative time-continuity cost, comparison by primitive. -/
structure Breeze (W : ℝ) (A : Load) (h : Field) : Prop where
  ambient : SpaceCost s c f 0 A.H (p.a 860)
  speed : ∀ t ∈ s.I, |A.σ t| ≤ small W
  visc : ∀ t ∈ s.I, |A.ν t * p.V ^ 2| ≤ p.a 860
  regular : CxRPer ∞ s.L h s.I
  price : ∀ t ∈ s.I, ∀ x, ‖h t x‖ ≤ p.a 955
  prim : ∀ t ∈ s.I, bcNorm 1 (fun x => ∫ u in s.a..t, A.H u x - h u x) ≤ small W

end

/-! ## Outputs -/

/-- Vorticity movies through order two (second again a coefficient). -/
structure Movie where
  w : Field
  w₁ : Field
  w₂ : Field

structure Stock (w : Field) : Prop where
  div : ∀ t ∈ s.I, coordDivergence (w t) = 0
  cost : ∀ t ∈ s.I, bcNorm 20 (w t) ≤ p.big 928.9

/-- If the forcing variation is cut and the variation movie has
returned sufficiently close to zero, it stays small (memory estimate).
This will be proved by a second, small, rough solve with new
entry time. -/
def Restarts (A : Load) (w : Field) : Prop :=
  ∀ d ∈ s.I, (∀ t ∈ Icc d s.b, A.H t = 0 ∧ A.ν t = 0 ∧ A.σ t = 0) →
    ∀ τ, (p.x 0.0000001)⁻¹ ≤ τ →
      (∀ x, ‖w d x‖ ≤ τ) →
      ∀ t ∈ Icc d s.b, bcNorm 5 (w t) ≤ p.big 928.9 * τ ^ (1e-20 : ℝ)

/-- Coarse outputs, to be combined with launch data. -/
structure Revealed (W : ℝ) (l : Loadout) (m : Movie) : Prop where
  quadratic : Quadratic s.L l.A m.w l.A₁ m.w₁ l.A₂ m.w₂ s.I
  stock : Stock p s m.w
  first : Stock p s m.w₁
  second : Stock p s m.w₂
  sup : ∀ t ∈ s.I, ∀ x, ‖m.w t x‖ ≤ p.S ^ (1.111 : ℝ)
  close : ∀ t ∈ s.I, ∀ x, ‖m.w t x - s.w t x‖ ≤ W⁻¹
  velocity : ∀ t ∈ s.I, bcNorm 1 (biotSavart s.L (m.w t) - biotSavart s.L (s.w t)) ≤ W⁻¹
  restart : Restarts p s l.A₁ m.w₁

/-- Compact momentum for the sharp readout.
$Z$ will be the nudge in physical position from the nominal to the
approximate viscous motion. -/
structure Report where
  u : Field
  Z : Field

def voucherError (W : ℝ) := (W ^ 100)⁻¹

/-- Sharp capture of first variation `Ω` by a compact momentum.
Its periodized curl incurs small error. Read the momentum values
at nudged positions `Z`. -/
structure Filed (W : ℝ) (Ω : Field) (r : Report) : Prop where
  smooth : ∀ t ∈ s.I, ContDiff ℝ ∞ (r.u t)
  support : ∀ t ∈ s.I, ∀ x, s.L / 50 < ‖x‖ → r.u t x = 0
  price : ∀ t ∈ s.I, ∀ x, ‖r.u t x‖ ≤ p.a 919
  peak : ∀ t ∈ s.I, ∀ x, ‖Ω t x‖ ≤ p.V * p.a 940
  error : ∀ t ∈ s.I, ∀ x, ‖Ω t x - periodize s.L (curl (r.u t)) x‖ ≤ voucherError W
  map : ∀ t ∈ s.I, ContDiff ℝ ∞ (r.Z t)
  bij : ∀ t ∈ s.I, Function.Bijective (r.Z t)
  nudge : ∀ t ∈ s.I, ∀ y, ‖r.Z t y - y‖ ≤ voucherError W
  deriv : ∀ t ∈ s.I, ∀ y, ‖fderiv ℝ (r.Z t) y - 1‖ ≤ voucherError W

end VX

namespace RN

open VX

/-- Same as `VX.Field`; used for positions, vorticities, momenta, etc. -/
abbrev Wind := FieldOps.Film R3

variable {p : CostBounds}

/-! ## Reference data -/

/-- Nominal setting including the camera geometry and the
exact carry rule for vorticity of the reference. Doesn't yet assert
the motion velocity matches a prescribed field. -/
structure Model (s : Schedule) (c : Camera p) (f : Staff) : Prop where
  ok : c.Ok
  woven : f.Woven c
  a : f.a = s.a
  b : f.b = s.b
  period : s.L = p.low 218
  room (t) {x} : x ∈ c.work → ‖f.Y₀ t x‖ ≤ s.L / 1000
  ambient : CxRPer ∞ s.L s.H s.I
  jet : VX.GevreyBound (p.a 510) s s.H (p.a 510)
  w (t) : s.w t = periodize s.L (carry (f.Y₀ t) f.launch)
  castle (t y) : ‖carry (f.Y₀ t) f.launch y‖ ≤ p.S ^ (1.10 : ℝ)
  castle_jet (t) : JetBoundOn 800 1 1 (carry (f.Y₀ t) f.launch) univ (p.a 880)

/-! ## Launches and tail condition -/

variable (s : Schedule) (c : Camera p)

/-- The launches of this movie are as prescribed. -/
structure Start.Of (D : Start) (m : Movie) : Prop where
  base : m.w s.a = D.u
  first : m.w₁ s.a = D.v
  second : m.w₂ s.a = (2 : ℝ)⁻¹ • D.w

variable (f : Staff)

/-- Small tail of the solutions outside the nominal workspace. -/
def Tails (n : Movie) : Prop :=
  ∀ t ∈ s.I, ∀ x ∈ LayerGeneration.cube 0 s.L, x ∉ workspace c f t →
    ‖n.w t x‖ ≤ (p.x 1.11)⁻¹ ∧ ‖n.w₁ t x‖ ≤ (p.x 1.11)⁻¹ ∧ ‖n.w₂ t x‖ ≤ (p.x 1.11)⁻¹

end RN

namespace VX

open LayerGeneration

/-! ### Launches via the Ascent -/

/-- Launch identity. Layer uses second derivative. -/
abbrev Begins (s : Schedule) (u : Viscous) : Movie → Prop :=
  (RN.Start.atTime s.a u).Of s

end VX

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
