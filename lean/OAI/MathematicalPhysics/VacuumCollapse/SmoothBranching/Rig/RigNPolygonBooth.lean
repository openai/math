module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNRound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNPolygonStyle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Gates.Walk

/-!
# Chamber scaffold and geometry tests

This file specifies the geometric data of a scaffold.

* `Prelude`: data to use when placing the scaffold (gate locations and
  leg directions). These model legs have their other ends (terminals)
  well inside the cavity.
* `Wick`: the model rays themselves, before inserting pulses.
* `Booth`: tests on a layout and its model rays—spacing, separation,
  clearance, etc.
* `Live`: tests also involving the actual metric, after placing pulses.

Clearance uses **spacetime**: in particular a model ray with both ends near
distinct vertex events must be very close to the model leg of a short step.
The use of spacetime clearance allows paying for buffers near the ends when
applying this fact to actual rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Code Bichar Ultra
open Hb (Arm)
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

sb_fix_matrix

namespace Tune

variable (s : Tune)

/-- Cavity scale -/
def ρ : ℝ := s.a ^ 20

/-- Logic terminal scale -/
def e : ℝ := s.a ^ 21

/-- Loop block scale -/
def d : ℝ := s.a ^ 22

def tap (i : ℤ) : ℝ := i * s.H / s.n

/-- Representative gate time. `w` is the write time offset. -/
def gateTime (w : ℝ) (l : Gate) : ℝ :=
  (s.cue (.gate l) : ℝ) * s.H + if l.Emits then 0 else w

/-- Representative terminal time. -/
def termTime (a : Arm) : ℝ :=
  (s.cue (.gate a.gate) : ℝ) * s.H + if a.gate.Emits then a.gateSide.sign * s.e else 0

end Tune

/-- Inner ball for model legs. -/
def pit : Set (V 4) := {z | rad (sp z) ≤ 0.113}

/-- Normalized vertical at an event. -/
def upright (g : Met) (z : V 4) : V 4 :=
  tx (Real.sqrt (-(g z 0 0)))⁻¹ 0

/-! ## Gate input -/

/-- Desired data at gates. -/
structure Prelude where
  x : Gate → V 3
  U : Arm → V 3
  T : Arm → V 3 →L[ℝ] V 2

namespace Prelude

variable (f : Prelude) (s : Tune) (w : ℝ) (g : Met)

/-- Phase at a gate. -/
def seat (a : Arm) : Phase := (f.x a.gate, f.U a)

/-- Phase at the terminal. -/
def back (a : Arm) : Phase :=
  ray g (s.gateTime w a.gate) (f.seat a) (s.termTime a)

def backEvent (a : Arm) : V 4 := tx (s.termTime a) (f.back s w g a).1

/-- Frequency at the terminal evaluated on the normalized vertical. -/
def freq (a : Arm) : ℝ :=
  let z := f.backEvent s w g a
  wav (g z) (f.back s w g a).2 ⬝ᵥ upright g z

def lin (a : Arm) (y : V 3) : Cut.Pos :=
  (f.U a ⬝ᵥ y, f.T a y)

structure Valid : Prop where
  logic {l} : l ∈ s.c.gates → l.Emits → f.x l = 0
  through {a} : a ∈ s.c.arms → Through g pit
    (s.gateTime w a.gate) (f.seat a) (s.termTime a)

structure Family {X : Type*} [TopologicalSpace X] (f : X → Prelude) (K : Set X)
    (s : Tune) : Prop where
  x {l} : l ∈ s.c.gates → ContinuousOn (fun i => (f i).x l) K
  U {a} : a ∈ s.c.arms → ContinuousOn (fun i => (f i).U a) K
  T {a} : a ∈ s.c.arms → ContinuousOn (fun i => (f i).T a) K
  oscillation {a} : a ∈ s.c.arms → ∀ i ∈ K, ∀ j ∈ K,
    dist ((f i).seat a) ((f j).seat a) ≤ s.b ^ 3000

structure Style (f : Hy Prelude) (s : Hy Tune) (w M : ℝ) (g : Hy Met) : Prop where
  valid : Ev (f.Valid s w g)
  angle {a : Hy Arm} : Ev (a ∈ s.c.arms) →
    Ev (dir (f.back s w g a).2 0 < -0.966)
  freq {a : Hy Arm} : Ev (a ∈ s.c.arms) →
    Ev (f.freq s w g a ∈ Icc (2 / M) (M / 2))
  pos {a : Hy Arm} : Ev (a ∈ s.c.arms) →
    ‖(f.back s w g a).1‖ ≲ s.e
  U {a : Hy Arm} : Ev (a ∈ s.c.arms) → ‖f.U a‖ ≲ 1
  T {a : Hy Arm} : Ev (a ∈ s.c.arms) → ‖f.T a‖ ≲ 1
  lower {a : Hy Arm} : Ev (a ∈ s.c.arms) → ∀ y : Hy (V 3), ‖y‖ ≲ ‖f.lin a y‖
  write_sep {a a' : Hy Arm} : Ev (a ∈ s.c.arms) → Ev (a' ∈ s.c.arms) →
    Ev (a ≠ a') → Ev (a.gate = a'.gate) → Ev (a.gate.kind = .write) →
    Real.sqrt s.b ≺ dist (f.back s w g a).1 (f.back s w g a').1
  logic_sep {a a' : Hy Arm} : Ev (a ∈ s.c.arms) → Ev (a' ∈ s.c.arms) →
    Ev (a ≠ a') → Ev (a.gate = a'.gate) → Ev (a.gate.Emits) →
    dist (dir (f.U a)) (dir (f.U a')) ≐ 1

end Prelude

/-! ## Model rays -/

namespace Drum

variable (p : Drum)

def middle (t : Tick) : ℝ :=
  (p.stamp t + p.stamp t.succ) / 2

def span (t : Tick) : Set ℝ := Icc (p.stamp t) (p.stamp t.succ)

def tangent (g : Met) (t : Tick) : V 3 :=
  Bichar.vel (g (p.z t)) (p.U t .future)

end Drum

/-- Initial phases for model legs. -/
structure Wick where
  src : Tick → Phase

namespace Wick

variable (m : Wick) (p : Drum) (s : Tune) (g : Met)

def state (t : Tick) : ℝ → Phase :=
  ray g (p.stamp t) (m.src t)

def proj (t : Tick) : ℝ → Phase :=
  pRay g (p.stamp t) (m.src t)

def dst (t : Tick) : Phase :=
  m.state p g t (p.stamp t.succ)

def mismatch (t : Tick) : ℝ :=
  let x := p.U t .future ⬝ᵥ ((m.src t).1 - sp (p.z t))
  let y := p.U t .past ⬝ᵥ ((m.dst p g t).1 - sp (p.z t.succ))
  (y - p.gain t * x) / (s.r * s.L)

/-- Basic model leg tests. -/
structure Valid : Prop where
  echo {t} : s.Leg t → ∀ d, m.src (s.shift d t) = m.src t
  duration {t} : s.Leg t → s.b ^ 2 ≤ p.duration t
  through {t} : s.Leg t → Through g pit (p.stamp t) (m.src t) (p.stamp t.succ)
  start {t} : s.Leg t →
    dist (m.src t) (sp (p.z t), p.U t .future) ≤ s.r / s.b ^ 4000
  finish {t} : s.Leg t →
    dist (m.dst p g t) (sp (p.z t.succ), (p.gain t)⁻¹ • p.U t .past) ≤ s.r / s.b ^ 4000
  clear {t} : s.Leg t → ∀ u ∈ p.span t, ∀ i, s.Spot i →
    s.place t ≠ i → s.place t.succ ≠ i →
    s.b ^ 450 ≤ dist (tx u (m.state p g t u).1) (p.z i)

def Fits (shim : Tick → ℝ) : Prop :=
  ∀ t, s.Leg t →
    |m.mismatch p s g t - shim t / s.b ^ 5| ≤ 1 / s.b ^ 2

structure Family {X : Type*} [TopologicalSpace X] (m : X → Wick) (K : Set X)
    (s : Tune) : Prop where
  src {t} : s.Leg t → ContinuousOn (fun i => (m i).src t) K

structure Style (m : Hy Wick) (p : Hy Drum) (s : Hy Tune) (g : Hy Met) : Prop where
  duration {t : Hy Tick} : Ev (s.Leg t) → p.duration t ≲ 1
  frequency {t : Hy Tick} {u : Hy ℝ} : Ev (s.Leg t) → Ev (u ∈ p.span t) →
    ‖(m.state p g t u).2‖ ≐ 1
  lens {t : Hy Tick} {y : Hy (V 3)} : Ev (s.Leg t) → Ev ((m.src t).2 ⬝ᵥ y = 0) →
    p.duration t * ‖y‖ ≲
      ‖(phaseD (ray g) (p.stamp t) (m.src t) (p.stamp t.succ) (0,y)).1‖

end Wick

/-! ## Scaffold tests -/

/-- Times set aside for cuts and apertures; one list per short step. -/
abbrev Slots := Tick → Fin 8 → ℝ

namespace Drum

variable (p : Drum)

structure Parking (s : Tune) (slots : Slots) : Prop where
  echo {t} : s.Step t → ∀ d k, slots (s.shift d t) k = slots t k + d * s.P
  strictMono {t} : s.Step t → StrictMono (slots t)
  mid {t} : s.Step t → ∀ k, p.Mid s t (slots t k)
  away {t i} : s.Step t → s.Post i → ∀ k,
    s.b ^ 400 ≤ |slots t k - p.stamp i|
  sep {t t' k k'} : s.Step t → s.Step t' →
    |slots t k - slots t' k'| < s.b ^ 400 → t = t' ∧ k = k'

/-- Play the prelude exactly at gates; terminal pulse centers may be offset. -/
structure Opens (m : Wick) (s : Tune) (w : ℝ) (f : Prelude) (g : Met) : Prop where
  gate {a} : a ∈ s.c.arms → ∀ d, p.z (s.gate a d) =
    tx (s.gateTime w a.gate + d * s.P) (f.x a.gate)
  T {a} : a ∈ s.c.arms → ∀ d, p.T (s.gate a d) = f.T a
  U {a} : a ∈ s.c.arms → ∀ d, p.U (s.armLeg a d) a.gateSide = f.U a
  exact_gate {a} : a ∈ s.c.arms → ∀ d,
    m.proj p g (s.armLeg a d) (p.stamp (s.gate a d)) = normed (f.seat a)
  term {a} : a ∈ s.c.arms → ∀ d,
    p.stamp (s.terminal a d) = s.termTime a + d * s.P
  aim {a} : a ∈ s.c.arms → ∀ d,
    dist (sp (p.z (s.terminal a d))) (f.back s w g a).1 ≤ s.r / s.b ^ 4000

/-- Positions, frames and spacetime clearance. -/
structure Positions (s : Tune) (g : Met) : Prop where
  here {t} : s.Post t → s.Here t → p.stamp t ∈ Ico 0 s.P
  seat {t} : s.Corner t → Seat g (p.v t)
  sep {t t'} : s.Corner t → s.Post t' → s.place t ≠ s.place t' →
    s.b ^ 400 ≤ dist (p.z t) (p.z t')
  eye {t} : s.Corner t → |dir (sp ((p.v t).k axis)) 2| ≤ 0.7

structure Setting (p : Hy Drum) (s : Hy Tune) (g : Hy Met) : Prop where
  timing {t : Hy Tick} : Ev (s.Corner t) → p.stamp t - s.tap t.i ≲ s.e
  location {t : Hy Tick} : Ev (s.Corner t) → ‖sp (p.z t)‖ ≲ s.ρ
  vertical {t : Hy Tick} : Ev (s.Corner t) →
    ‖(p.v t).E.col 0 - upright g (p.z t)‖ ≺ 1
  arm {t : Hy Tick} {a : Hy Arm} {d : Hy ℤ} :
    Ev (s.Corner t) → Ev (t.row = .path (.arm a) d) →
    dist (sp (p.z t)) (sp (p.z (s.terminal a d))) ≲
      s.d + s.ρ * |p.stamp t - p.stamp (s.terminal a d)|
  trunk {t : Hy Tick} : Ev (s.Corner t) → Ev t.row.Trunk → s.ρ ≲ ‖sp (p.z t)‖

def Unrelated (s : Tune) (t k : Tick) : Prop :=
  ∀ j, Gates.Support s.c t.row j → Gates.Support s.c k.row j → False

def tangentGap (g : Met) (t k : Tick) (h : Half) : V 3 :=
  sp (p.z t) - sp (p.z (k.tip h)) - (p.stamp t - p.stamp (k.tip h)) • p.tangent g k

/-- Tangential release from an unrelated short step cannot meet a trunk. -/
def GapT (p : Hy Drum) (s : Hy Tune) (g : Hy Met) : Prop :=
  ∀ ⦃t k : Hy Tick⦄ ⦃h : Hy Half⦄, Ev (s.Corner t) → Ev t.row.Trunk → Ev (s.Step k) →
    Ev (Unrelated s t k) → (p.stamp t - p.stamp (k.tip h) ≲ s.ρ) →
    s.ρ ≲ ‖p.tangentGap g t k h‖

/-- A model ray with endpoints close to distinct spots singles out a short step. -/
def Clear (p : Hy Drum) (m : Hy Wick) (s : Hy Tune) (g : Hy Met) : Prop :=
  ∀ ⦃i j : Hy Tick⦄ ⦃u v : Hy ℝ⦄ ⦃e : Hy Phase⦄,
    Ev (s.Spot i) → Ev (s.Spot j) → Ev (i ≠ j) → Ev (u ≤ v) → (v - u ≲ 1) →
    Ev (Through g Player.arena u e v) →
    Ev (dist (tx u e.1) (p.z i) ≤ s.b ^ 30000) →
    Ev (dist (tx v (ray g u e v).1) (p.z j) ≤ s.b ^ 30000) →
    Ev (∃ t, s.Step t ∧ s.place t = i ∧ s.place t.succ = j ∧
      p.middle t ∈ Icc u v ∧
      dist (pRay g u e (p.middle t)) (m.proj p g t (p.middle t)) ≤ s.b ^ 25000)

end Drum

/-- Geometry of a model before playing. -/
structure Booth (p : Hy Drum) (m : Hy Wick) (s : Hy Tune) (w : ℝ)
    (f : Hy Prelude) (g : Hy Met) (slots : Hy Slots) : Prop where
  wick : Ev (m.Valid p s g)
  style : Wick.Style m p s g
  parking : Ev (p.Parking s slots)
  opens : Ev (p.Opens m s w f g)
  positions : Ev (p.Positions s g)
  setting : Drum.Setting p s g
  gapT : Drum.GapT p s g
  clear : Drum.Clear p m s g

/-! ## After playing -/

namespace Player

variable (p : Player)

/-- Model-vs-player estimates. -/
structure Near (m : Wick) (s : Tune) (g G : Met) (t : Tick) (q : Hb.Ends) : Prop where
  pos {u} : u ∈ p.span t →
    dist (p.state G t u q).1 (m.proj p.toDrum g t u).1 ≤ s.b ^ 900000
  state {u} : u ∈ p.span t →
    dist (p.state G t u q) (m.proj p.toDrum g t u) ≤ s.b ^ (0.09 : ℝ)
  sharp {u} :
    p.Mid s t u ∨ (∃ h, u = p.stamp (t.tip h) ∧ ¬ s.Corner (t.tip h)) →
    dist (p.state G t u q) (m.proj p.toDrum g t u) ≤ s.b ^ 900000
  unique {e} :
    Through G inner (p.stamp t) e (p.stamp t.succ) →
    (p.cut t .future).coord e.1 = q.1 →
    ((p.cut t .past).coord (ray G (p.stamp t) e (p.stamp t.succ)).1).2 = q.2 →
    dist (pRay G (p.stamp t) e (p.middle t)) (m.proj p.toDrum g t (p.middle t)) ≤ s.b ^ 20000 →
    normed e = normed (p.start t q)

/-- Segment outside the pulse cores. -/
def Outside (s : Tune) (G : Met) (u : ℝ) (e : Phase) (v : ℝ) : Prop :=
  ∀ r ∈ uIcc u v, ∀ i, s.Spot i →
    s.r / s.b ^ 91000000 ≤ dist (tx r (ray G u e r).1) (p.z i)

end Player

/-- Geometry after placing pulses, in chamber coordinates. -/
structure Live (p : Hy Player) (m : Hy Wick) (s : Hy Tune) (g G : Hy Met) : Prop where
  near : Ev (∀ t, s.Leg t → ∀ q, ‖q‖ ≤ s.box → p.Near m s g G t q)
  outer {u v : Hy ℝ} {e : Hy Phase} :
    (v - u ≲ 1) → Ev (Through G Player.inner u e v) → Ev (p.Outside s G u e v) →
    Ev (Through g Player.arena u e v ∧ dist (pRay G u e v) (pRay g u e v) ≤ s.b ^ 90000)
  tiny {u v : Hy ℝ} {e : Hy Phase} :
    Ev (|v - u| ≤ s.r / s.b ^ 95000000) → Ev (Through G Player.inner u e v) →
    dist (pRay G u e v) (normed e) ≺ 1

def Player.speed (p : Player) (G : Met) (t : Tick) (u : ℝ) (q : Hb.Ends) : V 3 :=
  Bichar.vel (G (tx u (p.state G t u q).1)) (p.state G t u q).2

/-- Geometry on an actual short step. -/
structure Player.Guarded (p : Hy Player) (s : Hy Tune) (g G : Hy Met)
    (t : Hy Tick) (u : Hy ℝ) (q : Hy Hb.Ends) : Prop where
  pos : ‖(p.state G t u q).1‖ ≲ s.ρ
  speed : ‖p.speed G t u q - p.tangent g t‖ ≺ 1
  frame {v : Hy Vertex} : Player.MidView p s G t u q v →
    Ev (IsRound (G v.x) (v.E.col 0) 0.0001)

def Ward (p : Hy Player) (s : Hy Tune) (g G : Hy Met) : Prop :=
  ∀ ⦃t : Hy Tick⦄ ⦃u : Hy ℝ⦄ ⦃q : Hy Hb.Ends⦄,
    Ev (s.Step t) → Ev (u ∈ p.span t) → Ev (‖q‖ ≤ s.box) →
    Player.Guarded p s g G t u q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
