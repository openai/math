module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNPolygonScore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeatDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBicharCut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMPotentialProfile

/-!
# Playing strong legs on the scaffold

Chamber-coordinate layout and generating function data. This is the interface
between pulse placement (M, Nb) and the multiple-lens solution (Nd–f). We
use scaled transverse and longitudinal coordinates, in particular scaling
the end phase by 1/L at both ends of every leg.

This file deals with actual finite data. Limiting laws are added separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Which end of the terminal leg is the gate. -/
@[simp] def Hb.Arm.gateSide : SmoothBranching.Hb.Arm → SmoothBranching.Rig.Half
  | .into _ => .past
  | .away _ => .future

namespace Rig
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

sb_fix_matrix

/-! ## Parameters -/

structure Tune extends Score where
  /-- Period -/
  P : ℝ
  A : ℝ
  /-- Small cavity scale parameter -/
  a : ℝ
  /-- Bend scale -/
  b : ℝ
  /-- Pulse width -/
  r : ℝ

namespace Tune

variable (s : Tune)

def L : ℝ := 1 / s.a ^ 30

def ε : ℝ := s.b / s.L

def H : ℝ := s.P / s.K

/-- Max leg-variable norm for our tests. -/
def box : ℝ := 1 / s.b ^ 95000000

structure Good : Prop extends score : s.toScore.Good where
  P_pos : 0 < s.P
  A_pos : 0 < s.A
  a_pos : 0 < s.a
  b_pos : 0 < s.b
  r_pos : 0 < s.r

lemma Good.L_pos {s : Tune} (h : s.Good) : 0 < s.L :=
  one_div_pos.mpr (pow_pos h.a_pos _)

end Tune

/-- Endpoint post; future tags the start, past the end. -/
def Tick.tip (t : Tick) : Half → Tick
  | .future => t
  | .past => t.succ

attribute [simp] Tick.tip.eq_1 Tick.tip.eq_2

lemma Score.armLeg_tip (s : Score) (a : Hb.Arm) (z : ℤ) :
    (s.armLeg a z).tip a.gateSide = s.gate a z := by
  cases a <;> rfl

lemma Score.armLeg_other (s : Score) (a : Hb.Arm) (z : ℤ) :
    (s.armLeg a z).tip a.gateSide.op = s.terminal a z := by
  cases a
  · rfl
  · exact s.succ_armLeg_away ..

/-! ## Basic layout -/

/-- Layout in chamber coordinates. `v` and `T` attach to posts; all other data
attach to legs. `U` is spatial covector before scaling. At a gate post only
the position in `v` matters, and sky direction `n` need not be specified. -/
structure Drum where
  v : Tick → Vertex
  T : Tick → V 3 →L[ℝ] V 2
  U : Tick → Half → V 3
  n : Tick → Half → V 3
  gain : Tick → ℝ

namespace Drum
variable (p : Drum)

def z (t : Tick) : V 4 := (p.v t).x

def stamp (t : Tick) : ℝ := p.z t 0

def duration (t : Tick) : ℝ := p.stamp t.succ - p.stamp t

/-- Near midpoint of a step. -/
def Mid (s : Tune) (t : Tick) (u : ℝ) : Prop :=
  |u - (p.stamp t + p.stamp t.succ) / 2| ≤ s.a * p.duration t

/-- Linear chart without the longitudinal L factor. -/
def lin (t : Tick) (h : Half) (y : V 3) : Cut.Pos :=
  (p.U t h ⬝ᵥ y, p.T (t.tip h) y)

structure Valid (s : Tune) : Prop where
  place_v {t} : s.Post t → p.v (s.place t) = p.v t
  place_T {t} : s.Post t → p.T (s.place t) = p.T t
  echo_v {t} : s.Post t → ∀ d, p.v (s.shift d t) =
    { p.v t with x := p.z t + tx (d * s.P) 0 }
  echo_T {t} : s.Post t → ∀ d, p.T (s.shift d t) = p.T t
  echo_U {t} : s.Leg t → ∀ d, p.U (s.shift d t) = p.U t
  echo_n {t} : s.Leg t → ∀ d, p.n (s.shift d t) = p.n t
  echo_gain {t} : s.Leg t → ∀ d, p.gain (s.shift d t) = p.gain t
  zero {j} : j ∈ s.c.nodes → p.stamp ⟨.cy j, 0⟩ = 0
  lt {t} : s.Leg t → p.stamp t < p.stamp t.succ
  gain_pos {t} : s.Leg t → 0 < p.gain t
  transverse {t} : s.Corner t → ∀ y, p.T t y = sp (sp ((p.v t).into (tx 0 y)))
  axial_det {t} : s.Corner t → (p.v t).axialMat.det ≠ 0
  unit {t h} : s.Leg t → s.Corner (t.tip h) → rad (p.n t h) = 1
  pitch {t h} : s.Leg t → s.Corner (t.tip h) →
    ∀ y, p.U t h ⬝ᵥ y = Profile.U (p.n t h) ((p.v (t.tip h)).into (tx 0 y))

structure Family {X : Type*} [TopologicalSpace X] (p : X → Drum) (K : Set X)
    (s : Tune) : Prop where
  v {t} : s.Post t → ContinuousOn (fun x => (p x).v t) K
  T {t} : s.Post t → ContinuousOn (fun x => (p x).T t) K
  U {t} : s.Leg t → ∀ h, ContinuousOn (fun x => (p x).U t h) K
  n {t} : s.Leg t → ∀ h, ContinuousOn (fun x => (p x).n t h) K
  gain {t} : s.Leg t → ContinuousOn (fun x => (p x).gain t) K

end Drum

/-! ## Generating maps -/

structure Player extends Drum where
  cut : Tick → Half → Cut
  E : Tick → Hb.Ends → ℝ

namespace Player
variable (p : Player)

def start (t : Tick) (q : Hb.Ends) : Phase :=
  (p.cut t .future).ofChart (Hb.launch (p.E t) q)

def flight (g : Met) (t : Tick) : Hb.Phase → Hb.Phase :=
  Cut.flight g (p.stamp t) (p.stamp t.succ) (p.cut t .future) (p.cut t .past)

def state (g : Met) (t : Tick) (u : ℝ) (q : Hb.Ends) : Phase :=
  pRay g (p.stamp t) (p.start t q) u

/-- Cut coordinates at an offset in pulse-width units. -/
def coord (s : Tune) (t : Tick) (h : Half) (y : V 3) : Cut.Pos :=
  (p.cut t h).coord (sp (p.z (t.tip h)) + s.r • y)

def arena : Set (V 4) := {z | rad (sp z) < 0.116}

def inner : Set (V 4) := {z | rad (sp z) < 0.114}

structure Valid (s : Tune) (g : Met) : Prop extends p.toDrum.Valid s where
  echo_cut {t} : s.Leg t → ∀ d, p.cut (s.shift d t) = p.cut t
  echo_E {t} : s.Leg t → ∀ d, p.E (s.shift d t) = p.E t
  safe : ∀ z ∈ arena, Regular g z
  cd : ∀ z ∈ arena, ContDiffAt ℝ 12 g z
  echo : Bichar.shift s.P g = g
  charts {t} : s.Leg t → ∀ h, (p.cut t h).Global
  center {t} : s.Leg t → ∀ h, (p.cut t h).coord (sp (p.z (t.tip h))) = 0
  coord_T {t} : s.Leg t → ∀ h y, (p.coord s t h y).2 = p.T (t.tip h) y
  gate {t h} : s.Leg t → ¬ s.Corner (t.tip h) →
    ∀ y, (p.coord s t h y).1 = (p.U t h ⬝ᵥ y) / s.L
  lin_error {t} : s.Leg t → ∀ h y, |s.L * (p.coord s t h y).1 - p.U t h ⬝ᵥ y|
    ≤ s.b ^ (0.3 : ℝ)
  leg {t q} : s.Leg t → ‖q‖ ≤ s.box → Hb.LegAt (p.flight g t) (p.E t) q
  flies {t q} : s.Leg t → ‖q‖ ≤ s.box →
    Cut.Flies g (p.stamp t) (p.stamp t.succ) (p.cut t .future) (p.cut t .past)
      (Hb.launch (p.E t) q)
  through {t q} : s.Leg t → ‖q‖ ≤ s.box →
    Through g inner (p.stamp t) (p.start t q) (p.stamp t.succ)
  cd_E {t q} : s.Leg t → ‖q‖ ≤ s.box → ContDiffAt ℝ 6 (p.E t) q
  jet {t q} : s.Leg t → ‖q‖ ≤ s.box →
    jnorm 6 (fun w => p.E t w - p.E t 0 - p.gain t * w.1.1) q ≤ s.b ^ 900000

/-- Continuity clauses for a family of valid data. -/
structure Family {X : Type*} [TopologicalSpace X] (p : X → Player) (K : Set X)
    (s : Tune) (g : X → Met) : Prop
    extends Drum.Family (fun x => (p x).toDrum) K s where
  metric : ∀ x ∈ K, TendsCOn 12 (𝓝[K] x) g (g x) arena
  coord {t} : s.Leg t → ∀ x ∈ K, ∀ h y, TendsCAt 6 (𝓝[K] x)
    (fun z => ((p z).cut t h).coord) ((p x).cut t h).coord y
  space {t} : s.Leg t → ∀ x ∈ K, ∀ h y, TendsCAt 6 (𝓝[K] x)
    (fun z => ((p z).cut t h).space) ((p x).cut t h).space y
  E {t q} : s.Leg t → ‖q‖ ≤ s.box → ∀ x ∈ K, TendsCAt 6 (𝓝[K] x)
    (fun z => (p z).E t) ((p x).E t) q

/-- Corner phases with effective amplitude squared b β, and shim control. -/
structure Pulses (s : Tune) (P : Profile) (β shim : Tick → ℝ) : Prop where
  corner {t} : s.Corner t → ∃ (A : ℝ) (H : HalfPhase),
    A^2 = s.b * β t ∧ EndPhase 6 s.b A P ((p.v t).E 0) H ∧
    (∀ y, (p.coord s (s.outgoing t) .future y).1 =
      H .future (p.n (s.outgoing t) .future) ((p.v t).into (tx 0 y)) / s.L) ∧
    (∀ y, (p.coord s (s.incoming t) .past y).1 =
      H .past (p.n (s.incoming t) .past) ((p.v t).into (tx 0 y)) / s.L)
  delay {t} : s.Leg t → |p.E t 0 - shim t / s.b ^ 5| ≤ 1 / s.b ^ 3

end Player

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
