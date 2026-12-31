module

public import OAI.Analysis.PotentialTheory.BiotSavart.NewtonianKernel
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameStatement
public import OAI.Analysis.IncompressibleFlow.Cubature.DiffusionStretching
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.LocalizationStatement


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open scoped FastVector
open Set

/-- Geometry budgets, including rig and GH parameters.

B covers geometric costs; Q a sharp price through first derivatives;
P a larger budget (including the inverse viscosity); J a high power of P.
All are before the small tolerances and huge ages and radii. One can
take powers of a large parameter in this order:
`n B Q P J; 1/fine 1/δ 1/h; n^D A n^W R`.
Take R between n^W and n^(2*W) on the power scale.
-/
structure GeoBudget extends PhysicalRecovery.Param where
  n : ℝ
  ε : ℝ
  w : ℕ
  D : ℕ
  K : ℕ
  fine : ℝ
  Lmesh : ℝ
  /-- Residual slack for tiny cross-site curl leakage. -/
  slack : ℝ
  slack_pos : 0 < slack
  slack_le : slack ≤ h / B ^ 20
  D_lt : D < w + 1
  n_lb : 4 ≤ n
  n_le : n ≤ B
  width : 2 ^ (w + 1) ≤ B
  fine_pos : 0 < fine
  fine_le : fine ≤ 1 / P
  vel_tol : δ ≤ fine / B ^ 20
  active_large : B ^ 10 * n ^ D ≤ A
  trace_large : B ^ 10 * n ^ (w + 1) ≤ R
  cover : Real.sqrt R ≤ n ^ (w + 1) / B ^ 10
  tail : P * n ^ D / n ^ (w + 1) ≤ fine / B ^ 20
  mesh_pos : 0 < Lmesh
  ε_pos : 0 < ε
  ε_le_one : ε ≤ 1
  mesh : Real.sqrt Lmesh * (J * P) ^ 1000 ≤ ε

instance : Coe GeoBudget PhysicalRecovery.Param := ⟨GeoBudget.toParam⟩

def GeoBudget.leak (p : GeoBudget) := p.slack / p.B ^ 2 / p.R ^ 2

def GeoBudget.W (p : GeoBudget) : ℕ := p.w + 1

/-- Instantaneous site report.
* q: body vorticity; write b for its Biot-Savart velocity
* r/s: older/younger predictions; r includes the frame boost
* eligible: permissible extension fields, predicting farther on
  the inside than where we trust r
* room, shell: covering geometry
* arena: for local transport and derivative bounds
* inside ⊇ cabin: inward transfer domain
* outside: s-transfer domain
* base: a protected set around the image of the youngest origin,
  used to compare lengths to the epoch radial weight
* measure: control to be used on presenting a velocity
* aim: target predicate on residual curl at this node
-/
structure Site (C : Type) extends Knot where
  q : R3 → R3
  r : R3 → R3
  s : R3 → R3
  eligible : (R3 → R3) → Prop
  room : Set R3
  shell : Set R3
  arena : Set R3
  inside : Set R3
  cabin : Set R3
  outside : Set R3
  base : Set R3
  measure : (R3 → R3) → C
  aim : R3 → R3 → Prop

namespace Site

variable {C : Type} (v : Site C) (p : GeoBudget)

def b : R3 → R3 := biotSavart 0 v.q

def pred : R3 → R3 := v.r + v.b + v.s

def Aimed (u : R3 → R3) : Prop :=
  ∀ x, v.aim x (curl u x - v.q x)

/-- Velocity accuracy is tested on this overlap. -/
def zone := v.inside ∩ v.outside

/-- Input velocity test before consuming the control here; only
required at ages ≤ D. On the cabin the predictions are fixed; on
the longer zone we permit a different incoming prediction. -/
def Ready (u : R3 → R3) : Prop :=
  0 < v.duration →
    (∀ x ∈ v.zone ∩ v.cabin, ‖u x - v.pred x‖ ≤ p.fine) ∧
    ∃ w, v.eligible w ∧ ∀ x ∈ v.zone, ‖u x - (w + v.b + v.s) x‖ ≤ p.fine

/-- Static single-site geometry and size tests. -/
structure OK (age : ℕ) : Prop where
  knot : v.toKnot.Good p.n p.B
  mesh : v.duration ≤ p.Lmesh
  sol : ∀ x, coordDivergence v.b x = 0
  vorticity : curl v.b = v.q
  body : ∀ x, JetBoundAt 3 1 (PhysicalRecovery.d x) v.b x (Real.sqrt p.P / PhysicalRecovery.d x ^ 2)
  sharp : 0 < v.duration →
    ∀ x, JetBoundAt 1 1 (PhysicalRecovery.d x) v.b x (Real.sqrt p.Q / PhysicalRecovery.d x ^ 2)
  higher : HigherDecay v.b
  shell_zone : v.shell ⊆ v.zone
  arena_zone : ∀ x ∈ v.arena, Metric.closedBall x (1 / p.B) ⊆ v.zone
  inside_of_cabin : v.cabin ⊆ v.inside
  size : ∀ x ∈ v.inside, PhysicalRecovery.d x ≤ p.B
  aim_bound : ∀ x ∈ v.shell, ∀ q, v.aim x q → ‖q‖ ≤ p.h / p.B ^ 20
  regular : 0 < v.duration → ∀ x ∈ v.cabin, ‖v.r x‖ ≤ p.P
  protect : ∀ z ∈ v.base, Metric.closedBall z (1 / p.B) ⊆ v.room
  young_base : age = 0 → 0 ∈ v.base
  young_shell : age = 0 → v.room ⊆ v.shell
  young_sing : age = 0 → v.s = 0
  far : age ≠ 0 → ∀ z ∈ v.base, ∀ x ∈ v.zone, 1 / p.B ≤ dist x z

def Peaks : Prop :=
  0 < v.duration ∧
    ∃ x ∈ v.zone ∩ v.cabin, ∃ y ∈ v.zone ∩ v.cabin, 10 / p.Q ≤ ‖v.pred x - v.pred y‖

/-- At launch only: higher seed regularity and admissible initial aims. -/
structure Preloaded : Prop where
  pos : 0 < v.duration
  decay : ∀ x, JetBoundAt p.k 1 (PhysicalRecovery.d x) v.b x (Real.sqrt p.P / PhysicalRecovery.d x ^ 2)
  accepts : ∀ x q, (x ∈ v.zone → ‖q‖ ≤ p.slack) → v.aim x q

/-- Static nearest-neighbor geometry and transfer tests; a=parent. -/
structure Adjacent (p : GeoBudget) (a c : Site C) : Prop where
  sync : a.toKnot.Sync c.toKnot
  cover : ∀ x ∈ a.room, x ∈ a.shell ∨ a.arm.symm.space x ∈ c.room
  base : MapsTo a.arm.space c.base a.base
  inward : MapsTo a.arm.space c.inside a.cabin
  outward : MapsTo a.arm.symm.space a.outside c.outside
  parent_clear : ∀ x ∈ c.inside, ‖a.q (a.arm.space x)‖ ≤ p.leak
  child_clear : ∀ x ∈ a.outside, c.q (a.arm.symm.space x) = 0
  regular : 0 < a.duration → c.eligible (a.arm.vel (a.r + a.b)) ∧
    ∀ x ∈ c.cabin,
    ‖c.r x - a.arm.vel (a.r + a.b) x‖ ≤ p.fine / p.B ^ 20
  singular : 0 < a.duration → ∀ x ∈ a.outside,
    ‖a.s x - a.arm.symm.pull (c.b + c.s) x‖ ≤ p.fine / p.B ^ 20 / PhysicalRecovery.d x

end Site

/-- One column, using ages 0 through W. -/
abbrev Panel (C : Type) := ℕ → Site C

def Panel.knots {C} (g : Panel C) : Knots := fun a => (g a).toKnot

/-!
## Local dynamics: years and the board game

Physical argument, Paper IV (GP, GH, GV, GZ).
One *year* is one age of one slot through the epoch.
Here are conditions on its comparison reports. In particular:

* A target (`Site.aim`) at each node on residual vorticity,
  actual minus local reported curl in slot units. It can encode
  all region-specific margins needed at that node.
* Propagation over one year by a local test (`Site.Renews`),
  using vorticity evolution in the site frame but nothing from
  neighbors.
* Pointwise propagation across an epoch seam (`Site.Survives`,
  `Site.Issues`).

Combine contemporaneous years to get an epoch board.
A strictly causal winning strategy at this board game (see
`Board.Builds`) is the interface for putting together

* how we meet this specification (Slot, GP stability),
* how to derive a physical cascade from it (Construction).
-/

open scoped ContDiff

variable {C : Type}

def GeoBudget.reserve (p : GeoBudget) := p.J * p.P

namespace Site

/-- Target transfer as a slot advances to the next age.
`s` at last node of its year; `t` first node of next year. -/
structure Survives (s t : Site C) : Prop where
  arm : s.arm.still = t.arm.still
  pass (x w : R3) :
    s.aim x (w - s.q x) → t.aim x (w - t.q x)

/-- Target transfer at issue. Here `w` is in parent units. -/
def Issues (s t : Site C) : Prop :=
  ∀ x w, s.aim (s.arm.space x) (w - s.q (s.arm.space x)) →
    t.aim x ((s.arm.l ^ 2 • transp s.arm.R w) - t.q x)

/-- Information usable locally by renewal. At active ages through D one
can test the velocity agrees, and ask for any measurement from it to match
the control that was used. At later ages only the regularity
and residual target are available. -/
structure Obs (s : Site C) (p : GeoBudget) (a : ℕ) (c : C) (u : R3 → R3) : Prop where
  aims : s.Aimed u
  ready : a ≤ p.D → s.Ready p u
  assay : a ≤ p.D → s.measure u = c
  smooth : ContDiff ℝ ∞ u
  sol : ∀ x, coordDivergence u x = 0
  bound : JetBoundOn p.k 1 1 u s.arena p.reserve

/-- One-step vorticity update. -/
def Vort (s : Site C) (p : GeoBudget) (u u' : R3 → R3) : Prop :=
  ∀ x ∈ s.arena, ‖Cubature.defect p.ν s.duration u (curl u) (curl u') x‖ ≤ p.ε * s.duration

/-- Renew residual targets locally using only snapshot assumptions
through the input knots and the one-step vorticity updates. -/
def Renews (p : GeoBudget) (a : ℕ) (s : ℕ → Site C) (c : ℕ → C) (i : ℕ) : Prop :=
  ∀ u : ℕ → R3 → R3,
    (∀ j < i, (s j).Obs p a (c j) (u j)) →
    (∀ j < i, (s j).Vort p (u j) (u (j + 1))) →
      (s i).Aimed (u i)

end Site

/-- Conditions for one year, given also the controls it consumed.
There is no propagation step out of node K. -/
structure Year (p : GeoBudget) (a : ℕ) (s : ℕ → Site C) (c : ℕ → C) : Prop where
  site : ∀ i ≤ p.K, (s i).OK p a
  march : 0 < a → ∀ i < p.K, (s i).March (s (i + 1)).toKnot
  time : a = 0 → (∑ i ∈ Finset.range p.K, (s i).duration) ∈ Icc (1 / 2) 2
  peak : a = 0 → ∃ i < p.K, (s i).Peaks p
  tests : ∀ i ∈ Ioc 0 p.K, Site.Renews p a s c i

/-! ## Solving on whole epochs -/

namespace Board

/-- A legal board, with controls. -/
structure Block (p : GeoBudget) (d : ℕ → Panel C) (cs : ℕ → ℕ → C) : Prop where
  year : ∀ a ≤ p.W, Year p a (fun i => d i a) (fun i => cs i a)
  adjacent : ∀ i ≤ p.K, ∀ a < p.W, Site.Adjacent p (d i (a + 1)) (d i a)

def Start (p : GeoBudget) (d : Panel C) : Prop :=
  ∀ a ≤ p.W, (d a).Preloaded p

def Join (p : GeoBudget) (d d' : Panel C) : Prop :=
  (d 0).Issues (d' 0) ∧ ∀ a < p.W, (d a).Survives (d' (a + 1))

/-- Time order on all nodes: (epoch, knot), start with (0, 0). -/
abbrev Dates := ℕ ×ₗ ℕ

abbrev stamp (e i : ℕ) : Dates := toLex (e, i)

/-- Controls indexed by (epoch, knot), then age. -/
abbrev Controls (C : Type) := Dates → ℕ → C

/-- Prediction protocol for the entire play. Only displays in the
window are used; strict causality there. -/
abbrev Forecast (C : Type) := Controls C → ℕ → ℕ → Panel C

structure Wins (p : GeoBudget) (f : Forecast C) : Prop where
  block (cs e) : Block p (f cs e) (fun i => cs (stamp e i))
  start (cs) : Start p (f cs 0 0)
  more (cs e) : Join p (f cs e p.K) (f cs (e + 1) 0)
  causal {cs ts} (e) : ∀ i ≤ p.K, (∀ j < stamp e i, cs j = ts j) →
    ∀ a ≤ p.W, f cs e i a = f ts e i a

def Builds (p : GeoBudget) : Prop :=
  ∃ (C : Type) (_ : C) (f : Forecast C), Wins p f

end Board
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
