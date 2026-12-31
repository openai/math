module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.DynamicsStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.LabelRotationAndNodeGeometry
public import Mathlib.Tactic.DeriveFintype
public import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# State space during a fold

For solving it helps to specify exactly which properties of the vector field
are used by each solver step. This file separates the kinetics (instantaneous
rate in the moving pose) from the solver.

Two boxes:
* narrow box, class of states we intend to stay in (including vacancy);
* wide box, for the scaled rates.
In a pose in step $i$, kinetics gives the rate in label coordinates,
*before* multiplying by $μ/q_i$ (actual rate per normalized time). Besides
taking narrow into wide, it must preserve analytic and nearly internal families
and be equivariant.

The solver then gives:
* path through all steps in label coordinates;
* exact symmetry upon finishing any step;
* propagation of the marker;
* terminal sample bounds including increments;
* analytic dependence on input and on each step's normalized time.
For this we only need the kinetics conditions here. In a separate verification,
we recover physical fields and derive what equations and regularity they have.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FoldingLayer.Dyn
open Analysis.AsymptoticField Set

set_option backward.isDefEq.respectTransparency false in
inductive Passive
  /-- Stress weight. -/
  | a
  /-- Marker: cutoff for the physical tangent; 1 on `a` (compatibility). -/
  | g
  /-- Tag cutoff (1 on raw support initially). -/
  | flag
  /-- Tagged initial radius. -/
  | radius
  /-- Tagged initial height. -/
  | height
deriving DecidableEq, Fintype

/-- The state variables, each a scalar field. -/
inductive Var
  /-- Transverse registration. -/
  | eta
  /-- Horizontal covector (=primitive) components, times $q$. -/
  | mer | ang
  /-- Advected scalars (tension weight, cutoff, tag fields). -/
  | ink (p : Passive)
  /-- Angle offset, to recover material angle. -/
  | offset
  /-- Meridional tilt of the material tangent. -/
  | tilt
deriving DecidableEq, Fintype

/-- Odd parity for the meridional flip. -/
def Var.merOdd : Var → Bool
  | .eta | .mer | .tilt => true
  | _ => false

/-- Odd parity for reflecting the angle. -/
def Var.angOdd : Var → Bool
  | .ang | .offset | .tilt => true
  | _ => false

section

variable [Scale]

abbrev State := Lab → (Var → 𝓡)

def State.get (u : State) (k : Var) (x : Lab) : 𝓡 := u x k

def State.alpha (u : State) (x : Lab) : Lab := ![u x .mer, u x .ang, 0]

def State.poseBy (u : State) (g : O2) : State := fun x k =>
  (if k.angOdd then g.sign else 1) * u (turn g⁻¹ x) k

def State.defect (u : State) (x : Lab) : 𝓡 := u x (.ink .a) * (u x (.ink .g) - 1)

def State.Full (u : State) : Prop := ∀ x, u.defect x = 0

structure State.Flat (u : State) : Prop where
  axis (k) : Axisym (u.get k)
  zero (k) (hk : k.angOdd = true) : u.get k = 0

/-- The group-valued test discs we need in varying a pose. -/
def TurnPlot (k : 𝓡 → O2) : Prop :=
  ∃ g : O2, ∃ θ : 𝓡 → 𝓡, Disc θ ∧ (∀ z, ‖z‖ < 1 → ‖θ z‖ < 1) ∧
    k = fun z => O2.proper (θ z) * g

lemma TurnPlot.const (g : O2) : TurnPlot (fun _ => g) :=
  ⟨g, fun _ => 0, .const 0, fun _ _ => by simp, by simp⟩

variable [Params]

/-- Background fixed throughout solving and verifying. -/
class Setup where
  route : Route
  tube : Tube route (ps 1)
  σ : ℝ
  play : 𝓡 → Gesture
  μ : 𝓡
  good : tube.Good
  min : minError ≤ σ
  small : σ < 1
  drive : Drive route play μ

export Setup (route tube σ play μ)

variable [Setup]

def cost (i : 𝓡) : Var → ℝ
  | .eta => σ * ‖route.q i‖⁻¹
  | .tilt | .offset => σ
  | _ => 1

structure Box (i : 𝓡) (c : Var → ℝ) (A : ℝ) (u : State) : Prop where
  con (k) : tube.Layer i (u.get k) (c k)
  eta_v : tube.Layer i (vv (u.get .eta)) A
  blink (x k) : u (blink x) k = (if k.merOdd then -1 else 1) * u x k
  supp_eta {x} (hx : route.level i x < 8) : u x .eta = 0
  supp_ink {x} (hx : route.level i x < 60) (p) : u x (.ink p) = 0
  vacancy {x} (hx : route.level i x < 60) : ccurl univ u.alpha x = 0
  mass_mer : mass (u.get .mer) ≤ ‖route.q i‖ * quiet
  mass_ang : mass (u.get .ang) ≤ ‖route.q i‖ * quiet

abbrev Narrow (i) := Box i (cost i) σ
abbrev Wide (i) := Box i (fun _ => 1) 1

def State.sample (u : State) (i : 𝓡) : Sample where
  eta := u.get .eta
  alpha := (route.q i)⁻¹ • u.get .mer
  a := u.get (.ink .a)
  g := u.get (.ink .g)

/-- One snapshot including its parameters. -/
structure Scene where
  i : 𝓡
  t : 𝓡
  g : O2
  τ : 𝓡
  u : State

namespace Scene

/-- Lab placement by the conjugated pose. -/
def place (s : Scene) (x : Lab) : AsymptoticVector3 :=
  s.g.act ((play s.i).f s.t (route.place s.i (turn s.g⁻¹ x)))

structure Ready (s : Scene) : Prop where
  step : s.i ∈ route.steps
  time : s.t ∈ times
  tension : ‖s.τ‖ ≤ Slot.sigLoose
  box : Narrow s.i s.u

structure Plot (s : 𝓡 → Scene) : Prop where
  ready ⦃z⦄ : ‖z‖ < 1 → (s z).Ready
  step ⦃z⦄ : ‖z‖ < 1 → (s z).i = (s 0).i
  time : WDisc (s 0).t waveWidth (fun z => (s z).t)
  rotation : TurnPlot (fun z => (s z).g)
  tension : Disc fun z => (s z).τ
  state (x) : Disc fun z => (s z).u x

structure Family {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    (s : Z → Scene) (D : Set Z) : Prop where
  ready ⦃z⦄ : z ∈ D → (s z).Ready
  step : NearlyInternalOn (fun z => (s z).i) D
  time : NearlyInternalOn (fun z => (s z).t) D
  action : NearlyInternalOn (fun z => (s z).g) D
  tension : NearlyInternalOn (fun z => (s z).τ) D
  state : NearlyInternalOn (fun p => (s p.1).u p.2) (D ×ˢ univ)

structure Rotates (s s' : Scene) (g : O2) : Prop where
  index : s'.i = s.i
  tension : s'.τ = s.τ
  place (x) : s'.place (turn g x) = g.act (s.place x)
  state : s'.u = s.u.poseBy g

end Scene

/-- What the solver needs from the instantaneous kinetics. -/
structure Works (rhs : Scene → State) : Prop where
  rate {s} (hs : Scene.Ready s) : Wide s.i (rhs s)
  marker {s} (hs : Scene.Ready s) {A : ℝ} (hA : ∀ x, ‖s.u.defect x‖ ≤ A) (x) :
    ‖rhs s x (.ink .a) * (s.u x (.ink .g) - 1) + s.u x (.ink .a) * rhs s x (.ink .g)‖ ≤ A
  plot {s} (hs : Scene.Plot s) (x) : Disc fun z => rhs (s z) x
  ni {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
      {s : Z → Scene} {D} (hs : Scene.Family s D) :
    NearlyInternalOn (fun p => rhs (s p.1) p.2) (D ×ˢ univ)
  rotates {s s'} (hs : Scene.Ready s) (hs' : Scene.Ready s') {g} (h : s.Rotates s' g) :
    rhs s' = (rhs s).poseBy g

structure Trace where
  node : 𝓡 → State
  piece : 𝓡 → 𝓡 → State

structure Admits (τ : 𝓡) (u : State) : Prop where
  tension : ‖τ‖ ≤ Slot.sigLoose
  box : Narrow 0 u
  flat : u.Flat
  full : u.Full

abbrev speed := route.rate (ps 1)

namespace Solver

def factor (i j : 𝓡) (p : Var) := if p = .eta then speed i / speed j else 1

/-- Pass state from seam i to seam j. -/
def pass (i j : 𝓡) (u : State) : State :=
  fun x p => factor i j p * u (tube.pull i j x) p

end Solver

namespace Trace

def scene (f : Trace) (τ i t : 𝓡) : Scene := ⟨i, t, 1, τ, f.piece i t⟩
def last (f : Trace) := (f.node route.N).sample route.N

structure Good (f : Trace) (rhs : Scene → State) (τ : 𝓡) (u : State) : Prop where
  start : f.node 0 = u
  box {i} (hi : i ∈ route.nodes) : Narrow i (f.node i)
  flat {i} (hi : i ∈ route.nodes) : (f.node i).Flat
  last : tube.Last σ f.last
  last_full : f.last.Full

  ready {i} (hi : i ∈ route.steps) {t} (ht : t ∈ times) :
    (f.scene τ i t).Ready
  full {i} (hi : i ∈ route.steps) {t} (ht : t ∈ times) :
    (f.piece i t).Full
  deriv {i} (hi : i ∈ route.steps) {t} (ht : t ∈ times) (x) :
    HasDerivAt (fun s => f.piece i s x) ((μ / route.q i) • rhs (f.scene τ i t) x) t
  ni : NearlyInternalOn (fun p => f.piece p.1 p.2.1 p.2.2) (route.steps ×ˢ times ×ˢ univ)
  time {i} (hi : i ∈ route.steps) {t} (ht : t ∈ times)
      {p} (hp : WDisc t waveWidth p) (x) :
    Disc fun z => f.piece i (p z) x

  enter {i} (hi : i ∈ route.steps) : f.piece i 0 = f.node i
  final_flat {i} (hi : i ∈ route.steps) : (f.piece i 1).Flat
  seam {i} (hi : i ∈ route.steps) : f.node (i + 1) = Solver.pass i (i + 1) (f.piece i 1)

structure Plot (f : 𝓡 → Trace) : Prop where
  last : Sample.Plot (fun z => (f z).last)
  piece {i} (hi : i ∈ route.steps) {t} (ht : t ∈ times) (x) :
    Disc fun z => (f z).piece i t x

end Trace

structure SolvesTrace (rhs : Scene → State) (F : 𝓡 → State → Trace) : Prop where
  good {τ u} (h : Admits τ u) : (F τ u).Good rhs τ u
  plot {τ} {u : 𝓡 → State} (h : ∀ z, ‖z‖ < 1 → Admits (τ z) (u z))
      (ht : Disc τ) (hu : ∀ x, Disc fun z => u z x) :
    Trace.Plot (fun z => F (τ z) (u z))

end

/-!
## Rates and scales in folding kinetics
-/

lemma waveWidth_pos : 0 < waveWidth := Real.exp_pos _
lemma waveWidth_lt_one : waveWidth < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

lemma quiet_pos : 0 < quiet := Real.exp_pos _

section
variable [Params]

/-- Uniform spatial derivative rate bound. -/
abbrev rough := de 2

lemma rough_pos : 0 < rough := Real.exp_pos _
lemma coarse_pos : 0 < coarse := Real.exp_pos _
lemma minError_pos : 0 < minError := Real.exp_pos _
lemma maxClock_pos : 0 < maxClock := Real.exp_pos _

variable [FarApart]

lemma one_lt_rough : 1 < rough := by trop
lemma rough_le_coarse : rough ≤ coarse := by trop
lemma minError_lt_one : minError < 1 := by trop
lemma maxClock_lt : maxClock < minError := by trop

end

variable [Scale]

lemma zero_times : 0 ∈ times := by simp [times]
lemma one_times : 1 ∈ times := by simp [times]

lemma times_add {t} (ht : t ∈ times) {u : 𝓡} (hu : ‖u‖ ≤ 1) : t + u ∈ times :=
  um_add ht hu

lemma times_move {t} (ht : t ∈ times) {t' : 𝓡} (h : ‖t' - t‖ ≤ waveWidth) : t' ∈ times := by
  rw [← add_sub_cancel t t']
  exact times_add ht (h.trans waveWidth_lt_one.le)

variable [Params] [Setup] {i : 𝓡}

lemma full_iff (u : State) (i : 𝓡) : u.Full ↔ (u.sample i).Full := by
  simp only [State.Full, State.defect, mul_eq_zero, sub_eq_zero, or_iff_not_imp_left]
  rfl

lemma routeGood : route.Good := Setup.good.route

lemma sigma_pos : 0 < σ := minError_pos.trans_le Setup.min

lemma frame (hi : i ∈ route.nodes) : Frame (tube.b i) (speed i) :=
  Setup.good.frame hi

lemma speed_ne (hi : i ∈ route.nodes) : speed i ≠ 0 :=
  (routeGood.node hi).rate_ne (cpowN_pos _).ne'

lemma norm_speed_pos (hi : i ∈ route.nodes) : 0 < ‖speed i‖ :=
  norm_pos_iff.mpr (speed_ne hi)

lemma norm_speed (hi : i ∈ route.nodes) : ‖speed i‖ = ‖route.q i‖ * pe 1 := by
  unfold speed ps
  rw [(routeGood.node hi).norm_rate, norm_cpowN]

lemma norm_q_bound (hi : i ∈ route.nodes) : ‖route.q i‖ ≤ de 1 :=
  (routeGood.norm_q_le hi).trans_eq Setup.drive.expansion

lemma norm_speed_le [FarApart] (hi : i ∈ route.nodes) : ‖speed i‖ ≤ rough := by
  trop [norm_speed hi, norm_q_bound hi]

lemma cost_eta_pos (hi : i ∈ route.nodes) : 0 < cost i .eta :=
  mul_pos sigma_pos (inv_pos.mpr (routeGood.node hi).norm_q_pos)

lemma cost_eta_le_sigma (hi : i ∈ route.nodes) : cost i .eta ≤ σ :=
  mul_le_of_le_one_right sigma_pos.le (routeGood.node hi).norm_q_inv_le

lemma cost_min (hi : i ∈ route.nodes) (k) : σ * ‖route.q i‖⁻¹ ≤ cost i k :=
  match k with
  | .eta => le_rfl
  | .tilt | .offset => cost_eta_le_sigma hi
  | .ink _ | .mer | .ang => (cost_eta_le_sigma hi).trans Setup.small.le

lemma cost_pos (hi : i ∈ route.nodes) (k) : 0 < cost i k :=
  (cost_eta_pos hi).trans_le (cost_min hi k)

lemma cost_le (hi : i ∈ route.nodes) (k) : cost i k ≤ 1 :=
  match k with
  | .eta => (cost_eta_le_sigma hi).trans Setup.small.le
  | .tilt | .offset => Setup.small.le
  | .ink _ | .mer | .ang => le_rfl

namespace Scene.Ready
variable {s : Scene} (hs : s.Ready)
include hs

lemma node : s.i ∈ route.nodes := Route.src hs.step

lemma data : route.At s.i := routeGood.node hs.node

lemma frame : Frame (tube.b s.i) (speed s.i) := Dyn.frame hs.node

lemma wave : (play s.i).Good route s.i := Setup.drive.wave hs.step

end Scene.Ready
end HarmonicTransfer.FoldingLayer.Dyn

end

end OAI.MathematicalPhysics.NavierStokes
