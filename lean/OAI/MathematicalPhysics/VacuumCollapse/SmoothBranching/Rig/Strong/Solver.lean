module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNStrongDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNPolygonStyle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.RigMPotentialDesignAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CellData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAG

/-!
# Strong-step solution (Nd–h)

A ray-optics theorem at the heart of the strong step. `Solver` starts with
a controlled family of players, including fields, cuts and legs realizing
the scaffold, and control of longitudinal shims, lens amplitudes, and
desired covectors at gates.

It finds a simultaneous solution, including

* imposing parabolic bridges with very strong hinges;
* marking links and gates to first order, using actual clock readouts and
  frequencies;
* forcing any ray trapped along a cycle to be *the* bridge, and transitions
  onto and off the cycle to obey a barrier and a peeling condition.

The theorem doesn't refer to layout or shelf control outside of these
conditions, or require the strong family to be smooth (we need just
continuity of the players and controls). Moreover the form of the existence
claim via `Reap` allows a nontrivial parameter set jointly controlling all the
variables. See also `Reap.hit`; a separate degree test (at pin key zero) can
be imposed by the caller.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Code Bichar Set
open Hb hiding Phase
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

/-! ## Requests and controls -/

/-- One player, with gate requests and chosen link cut times. `target` is any
additional residual per gate (used to impose the gate position). -/
structure Scorecard where
  p : Player
  g : Met
  want : Arm → V 3
  target : Gate → V 3
  seat : Link → ℝ

namespace Scorecard

variable (k : Scorecard) (s : Tune)

/-- Time for marking the cord. -/
def time : Cord → ℝ
  | .arm a => k.p.stamp (s.gate a 0)
  | .link e => k.seat e

/-- Desired covector at gate event. -/
def ask (a : Arm) : Phase :=
  (sp (k.p.z (s.gate a 0)), k.want a)

def gateCut (a : Arm) : Cut :=
  k.p.cut (s.armLeg a 0) a.gateSide

/-- Desired chart data at the gate. -/
def aim (a : Arm) : Hb.Phase :=
  (k.gateCut s a).chart (k.ask s a)

def pitch (a : Arm) : ℝ :=
  (k.gateCut s a).omega (k.ask s a)

def budgeted (a : Arm) : ℝ :=
  k.pitch s a / (s.r * s.L)

structure Ready (M : ℝ) (i : Link → ℤ) (d : Desk) : Prop where
  player : k.p.Valid s k.g
  marks : ∀ a ∈ s.c.gates, ∀ j, Out ((Key.place a j).read d) (k.target a j)
  frequency : ∀ a ∈ s.c.arms, k.budgeted s a ∈ Icc M⁻¹ M
  turns : ∀ a ∈ s.c.arms, ∀ θ : V 2, ‖θ‖ ≤ s.b ^ 500000 →
    ∀ j, Out ((Key.turn a j).read d) (((k.aim s a).2 - θ) j)
  seats : ∀ e ∈ s.c.links,
    let t : Tick := ⟨.path (.link e) 0, i e⟩
    s.Step t ∧ k.p.Mid s t (k.seat e)

end Scorecard

/-- A round of strong play. -/
structure Game where
  T : Set Desk
  dial : Desk → Desk
  card : Desk → Scorecard
  index : Link → ℤ

structure Game.Play (G : Game) (s : Tune) (P : Profile) (M β τ : ℝ) : Prop where
  cube : MapsTo G.dial G.T cube
  continuous : ContinuousOn G.dial G.T
  ready : ∀ x ∈ G.T, (G.card x).Ready s M G.index (G.dial x)
  pulses : ∀ x ∈ G.T, (G.card x).p.Pulses s P (s.amp β τ (G.dial x))
    (fun t => (Key.shim (s.rep t)).read (G.dial x))
  player : Player.Family (fun x => (G.card x).p) G.T s (fun x => (G.card x).g)
  gate : ∀ g ∈ s.c.gates, ContinuousOn (fun x => (G.card x).target g) G.T
  want : ∀ a ∈ s.c.arms, ContinuousOn (fun x => (G.card x).want a) G.T
  seat : ∀ e ∈ s.c.links, ContinuousOn (fun x => (G.card x).seat e) G.T

/-! ## Cyclic trapping -/

/-- The ray from `(u,e)` runs along leg `t`, with cut positions bounded at
both ends. Test at its initial end. -/
def Touch (p : Player) (g : Met) (B : ℝ) (u : ℝ) (e : Phase) (t : Tick) : Prop :=
  Lives g u e (p.stamp t) ∧
    ∃ q, ‖q‖ ≤ B ∧ |p.E t q| ≤ B ∧ pRay g u e (p.stamp t) = normed (p.start t q)

namespace Trap

variable (s : Tune) (p : Player) (g : Met) (j : Node)

def running (u : ℝ) (e : Phase) (I : Set ℤ) : Prop :=
  ∀ i ∈ I, Touch p g s.box u e ⟨.cy j, i⟩

/-- Enter via non-cycle leg, just before cycle leg `a`. -/
def entry (u : ℝ) (e : Phase) (a : ℤ) : Prop :=
  ∃ t, s.Step t ∧ ¬ t.row.Cycle ∧ s.place t.succ = ⟨.cy j, a⟩ ∧ Touch p g s.box u e t

/-- Exit just after cycle leg `a`. -/
def exit (u : ℝ) (e : Phase) (a : ℤ) : Prop :=
  ∃ t, s.Step t ∧ ¬ t.row.Cycle ∧ s.place t = ⟨.cy j, a + 1⟩ ∧ Touch p g s.box u e t

end Trap

open Trap in
/-- Uniqueness, approach and barrier on a cycle. -/
structure Trap (s : Tune) (p : Player) (g : Met) (j : Node) (b : Phase) : Prop where
  full {u e} : running s p g j u e univ → normed e = pRay g 0 b u
  future {u e a} : running s p g j u e (Ici a) →
    EndsAt g .stable b u e ∧ (entry s p g j u e a → Peeled g .stable b u e)
  past {u e a} : running s p g j u e (Iic a) →
    EndsAt g .unstable b u e ∧ (exit s p g j u e a → Peeled g .unstable b u e)
  block {u e a c} : a ≤ c → running s p g j u e (Icc a c) →
    entry s p g j u e a → exit s p g j u e c → False

/-! ## Marked rays -/

/-- The state on a cord includes the full desired momentum, before
normalizing. `speed` is for marking phases. -/
structure Medal where
  bridge : Node → Phase
  speed : Node → ℝ
  cord : Cord → Phase

namespace Medal

variable (m : Medal) (s : Tune) (k : Scorecard)

/-- Socket reading. At the mark the phase value is zero, using an offset
per side, and launches the stated covector. The projection is regular there.
Universal in any valid cell representing the bridge. -/
def Reads (j : Node) : Prop :=
  ∀ c : Cell, c.Pinned s.P k.g → c.dir 0 = m.bridge j →
    ∃ offset : End → ℝ, ∀ x ∈ s.c.sockets, x.bridge s.c = j →
      ∃ a : Address,
        a.x.1 = k.time s x.cord ∧
        a.Visible c s.P k.g x.side ∧
        a.value c s.P x.side 0 + s.P * offset x.side = 0 ∧
        rescale (m.speed j) (a.loaded c s.P k.g x.side 0) = m.cord x.cord

structure Gold (Λ η : ℝ) : Prop where
  target : ∀ g ∈ s.c.gates, k.target g = 0
  gate : ∀ a ∈ s.c.arms, m.cord (.arm a) = k.ask s a
  path : ∀ w ∈ s.c.cords, ∀ i, s.Leg ⟨.path w 0, i⟩ →
    Touch k.p k.g s.b⁻¹ (k.time s w) (m.cord w) ⟨.path w 0, i⟩
  tail : ∀ x ∈ s.c.sockets, ∀ i,
    (x.side = .stable → (s.fork x 0).i ≤ i) →
    (x.side = .unstable → i < (s.fork x 0).i) →
    Touch k.p k.g s.b⁻¹ (k.time s x.cord) (m.cord x.cord) ⟨.cy (x.bridge s.c), i⟩
  atBridge : ∀ j ∈ s.c.nodes, ∃ b, AtBridge s.P k.g (m.bridge j) b
  through : ∀ j ∈ s.c.nodes, Through k.g Player.inner 0 (m.bridge j) s.P
  cycle : ∀ j ∈ s.c.nodes, ∀ i, Touch k.p k.g s.b⁻¹ 0 (m.bridge j) ⟨.cy j, i⟩
  speed : ∀ j ∈ s.c.nodes, 0 < m.speed j
  reads : ∀ j ∈ s.c.nodes, m.Reads s k j
  trap : ∀ j ∈ s.c.nodes, Trap s k.p k.g j (m.bridge j)
  hinge : ∀ j ∈ s.c.nodes, ∀ i, s.Here ⟨.cy j, i⟩ → ∀ t, k.p.Mid s ⟨.cy j, i⟩ t →
    ∃ v, Hinge Λ s.P k.g (m.bridge j) v ∧ v.x 0 = t ∧
      ‖v.E - (k.p.v ⟨.cy j, i⟩).E‖ ≤ η

structure Family (f : Desk → Medal) (W : Set Desk) : Prop where
  bridge : ∀ j ∈ s.c.nodes, ContinuousOn (fun x => (f x).bridge j) W
  speed : ∀ j ∈ s.c.nodes, ContinuousOn (fun x => (f x).speed j) W
  cord : ∀ w ∈ s.c.cords, ContinuousOn (fun x => (f x).cord w) W

end Medal

def Game.Win (G : Game) (s : Tune) (Λ η : ℝ) : Prop :=
  ∃ W f, Reap G.T G.dial W ∧ Medal.Family s f W ∧
    ∀ x ∈ W, (f x).Gold s (G.card x) Λ η

/-! ## Solution theorem -/

open Ultra

class Solver : Prop where
  win (R : Profile.Long) (M Λ : ℝ) (hM : 1 ≤ M) (hΛ : 0 ≤ Λ) :
    ∃ β τ A : ℝ, 0 < τ ∧ τ < β ∧
      ∀ (s : Hy Tune), Tune.Style s → Ev (A ≤ s.A) →
      ∀ (G : Hy Game),
        Ev (G.Play s (R.p s.L) M β τ) →
        (∀ x : Hy Desk, Ev (x ∈ G.T) →
          Player.Style (G.card x).p s M (G.card x).g) →
        ∃ η : Hy ℝ, η ≺ 1 ∧ Ev (G.Win s Λ η)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
