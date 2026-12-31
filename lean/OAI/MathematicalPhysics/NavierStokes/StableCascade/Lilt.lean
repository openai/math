module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.AndVelocityEstimates
public import OAI.Analysis.IncompressibleFlow.Vorticity.Statements
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Capstan
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Well
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Recipe
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising

/-!
# Writing the wake

Physical (uncut) deployment of the Main memory, through writing
(Paper IV §GM). All quantities are in chamber coordinates.

`Pilot`: deterministic operation on actual inputs, at ordinary
scale. Like the recipe it hands off an activation payload. It also
hands off **actual vorticity**, to continue the solution.

`Paid`: successful deployment and fidelity to an authorized model
run; in particular there is no need to set up a separate recursion
for where commands come from while playing the physical machine. The
hypothesis is just that **at the actual inputs**, the chamber recipe
is eligible and has the alleged behavior.

`Wing`: room for analytic secant proofs — of the velocity variation
law when memory probes are active; of slot bills in Paper V.
No need for a recipe over complex payloads; we do the entire call
at raw level.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Lilt

open Analysis.AsymptoticField MemoryGeometry Activation Chamber Set
open scoped FastVector FastNormed ContDiff FastCol

abbrev start : ℝ := 0.13
abbrev stop : ℝ := 0.18
abbrev times := Icc start stop
abbrev side := Ico start stop
abbrev VF := R3 → R3
abbrev ComplexVF := R3 → V 3 ℂ
abbrev order : ℕ := 1000000

/-! ## Common receipt for uncut deployment -/

/-- On either room, over a fixed deployment interval:
the imposed drift, the vorticity itself, and the proxy report.
Compare Duty.Receipt which adds ink assay, and Call which adds
the launch and handoff laws. -/
structure Housed (x : Root) (l r : ℝ) (ν : ℝ → ℝ) (H w : ℝ → VF)
    (radius : ℝ) {L : ℝ} (f : SmTime 1000200 L) (D : ℝ) : Prop where
  viscosity : Visc ν (Icc l r)
  visc_mem : ∀ t ∈ Icc l r, ν t ∈ Icc (x.V ^ (-3 : ℝ)) 1
  drift_reg : CxRPer ∞ x.L H (Icc l r)
  drift_sol : ∀ t ∈ Icc l r, coordDivergence (H t) = 0
  drift_bound : ∀ t ∈ Icc l r, ∀ y, ‖H t y‖ ≤ x.V ^ 2
  drift_pace : ∀ t ∈ Icc l r, bcNorm order (H t) ≤ D
  reg : CxPer ∞ x.L w (Icc l r)
  sol : ∀ t ∈ Icc l r, coordDivergence (w t) = 0
  pde : VorticityEquation ν (induced x.L H w) 0 w (Icc l r)
  bound : ∀ t ∈ Icc l r, ∀ y, ‖w t y‖ ≤ (x.big 990)⁻¹
  pace : ∀ t ∈ Icc l r, bcNorm order (w t) ≤ D
  display : ∀ t ∈ Ico l r, ∀ y, f t y = biotSavart x.L (w t) y - biotSavart radius (w t) y
  off : ∀ t ∉ Ico l r, f t = 0

section
variable {x : Root} {l r : ℝ} {ν : ℝ → ℝ} {H w : ℝ → VF}
  {radius D : ℝ}

lemma Housed.weaken {L} {f : SmTime 1000200 L} {D' : ℝ}
    (h : Housed x l r ν H w radius f D) (le : D ≤ D') : Housed x l r ν H w radius f D' :=
  { h with
    drift_pace := fun t ht => (h.drift_pace t ht).trans le
    pace := fun t ht => (h.pace t ht).trans le }

lemma Housed.fee [Scale] [p : Params] {i} {f}
    (h : Housed (Root.system i) l r ν H w radius f D) (time : l ≤ r) :
    CavityDisplay.Span.Fee ⟨ν, 1, H, w, induced (AmbientField.P i) H w⟩ i l r D radius f where
  visc := h.viscosity.cont
  visc_mem := h.visc_mem
  rate _ _ := continuousWithinAt_const
  rate_le _ _ := show |(1 : ℝ)| ≤ 2 by norm_num
  drift := h.drift_reg
  drift_le := h.drift_bound
  wind _ _ := (congrArg (Add.add _) (one_smul ℝ _)).symm
  whirl := h.reg
  cheap t ht y := (h.bound t ht y).trans (by
    have n : -(p.B 990) ≤ Expo.visc * 0.0000001 :=
      le_trans (neg_nonpos.mpr (p.B_pos _).le) (mul_nonneg (p.B_pos _).le (by norm_num))
    have h := scalePower_mono n i
    rw [scalePower_neg] at h
    exact h)
  sol := h.sol
  pde := h.pde
  ic := h.pace _ ⟨le_rfl, time⟩
  pace := h.drift_pace
  on t ht := funext (h.display t ht)
  off := h.off

end

/-! ## Writing -/

variable [Scale] [Params]

abbrev Bell (i : ℕ) := SmTime order (AmbientField.P i)
abbrev Sky (i : ℕ) := Bell i × ℝ × ℝ
abbrev Fax (i : ℕ) := SmTime 1000200 (AmbientField.P i)
abbrev Mesh [Screens] (i : ℕ) := R.Mesh i
abbrev Cargo [Width] (i : ℕ) := (CascadeTransport.Direct .pass).raw i

variable {i : ℕ}

def breeze (v : Bell i) (t : ℝ) : VF :=
  if t < stop then v t else 0

/-- Viscosity. -/
def visc (a : Sky i) (t : ℝ) : ℝ :=
  ((Root.system i).V ^ 2)⁻¹ * if t < 0.145 then a.2.1 else a.2.2

/-- Imposed drift (velocity = imposed drift + self). -/
def drift [Overture] (a : Sky i) : ℝ → VF :=
  (Overture.main i).H + breeze a.1

/-- Warm handoff: vorticity is the curl of the charged activation,
up to a very small residual. -/
def Restart (x : Root) (m w : VF) : Prop :=
  ∃ r : VF, w = curl (m + r) ∧ SpatiallyPeriodic ∞ x.L r ∧
    bcNorm memoryOrder r ≤ Real.exp (-x.e 290.9)

/-- Main writing engine, including its weather-independent launch.
Ties to the recipe in Pepper. -/
class Pilot [Width] [Screens] where
  launch : ∀ {i}, Cargo i → VF
  whirl : ∀ {i}, Sky i → Cargo i → ℝ → VF
  wake : ∀ {i}, Sky i → Cargo i → Mesh i
  proxy : ∀ {i}, Sky i → Cargo i → Fax i

export Pilot (launch whirl wake proxy)

section
variable [Overture] [Width] [Screens] [Pilot]

local notation "x" => Root.system i

/-- Certificate for the real deployment. -/
structure Call (a : Sky i) (g : Cargo i) : Prop
    extends Housed x start stop (visc a) (drift a) (whirl a g)
      ((x).e 210.6)⁻¹ (proxy a g) ((x).high 947) where
  runs : whirl a g start = launch g
  clean : ∀ y ∈ perBox (x).L, 2 ≤ ‖y‖ → launch g y = 0
  restart : Restart x (wake a g) (whirl a g stop)
  ink : PhysicalCascade.Well.Filled i start stop (visc a) (induced (x).L (drift a) (whirl a g))

abbrev shift (a : Sky i) (v : Bell i) (r : ℝ) : Sky i :=
  (a.1 + r • v, a.2)

abbrev disk := Metric.ball (0 : ℂ) 1

/-- Holomorphic extension through a color: it suffices that on the
real chord we match after taking real parts. -/
def Tints (L : ℝ) (k : ℕ) (B : ℝ) (f : ℝ → VF) : Prop :=
  ∃ g : ℂ → ComplexVF, (∀ z ∈ disk, SpatiallyPeriodic k L (g z)) ∧
    (∀ z ∈ disk, bcNorm k (g z) ≤ B) ∧
    (∀ y, DifferentiableOn ℂ (fun z => g z y) disk) ∧
    (∀ r : ℝ, (r : ℂ) ∈ disk → ∀ y, reVec ℂ (g r y) = f r y)

/-- Both uncut and handoff solutions extend along a weather-cargo
pencil, with seam errors still small. We also have real calls
throughout the chord (useful for seal tail payments). -/
structure Wing (a : ℝ → Sky i) (g : ℝ → Cargo i) : Prop where
  call (r) : |r| < 1 → Call (a r) (g r)
  ink : ∀ t ∈ times, Tints (x).L order ((x).high 929.8) (fun r => whirl (a r) (g r) t)
  color : Tints (x).L (memoryOrder + 5) ((x).high 929.8) (fun r => wake (a r) (g r))
  seam (y) : ∃ u : ℂ → V 3 ℂ, DifferentiableOn ℂ u disk ∧
    (∀ z ∈ disk, ‖u z‖ ≤ Real.exp (-(x).e 290.71)) ∧
    ∀ r : ℝ, ↑r ∈ disk → reVec ℂ (u r) =
      Pilot.whirl (a r) (g r) stop y - curl (Pilot.wake (a r) (g r)) y

open scoped RegularStages.Arrow.RawVS in
structure Receipt (a : Sky i) (g : Cargo i) : Prop extends Call a g where
  wing : ∀ (u : Sky i) (v : Cargo i), ‖u‖ ≤ ((x).high 929.5)⁻¹ → ‖v‖ ≤ ((x).high 929.5)⁻¹ →
    Wing (fun r => a + r • u) (fun r => g + r • v)

end

variable [Overture] [Width] [Screens] [Pilot]

structure Claim (a : ∀ i, Sky i) (g : ∀ i, Cargo i) (o : ControllerOperation.Main.Out.X) : Prop where
  receipt : Ev i, Receipt (a i) (g i)
  proxy : Represents (fun i => proxy (a i) (g i)) o.1
  wake : Represents (fun i => wake (a i) (g i)) o.2

class Paid [CapsuleExposure.Gates] [WakeConstruction.Palette] : Prop where
  writes {s j o a g} : ControllerOperation.Main.Bake s j o →
    Represents a j.1 → Represents g j.2 → Claim a g o

end StableCascade.Lilt

end

end OAI.MathematicalPhysics.NavierStokes
