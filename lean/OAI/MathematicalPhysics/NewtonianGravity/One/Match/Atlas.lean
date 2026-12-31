module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Column
public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Profile
public import OAI.MathematicalPhysics.NewtonianGravity.One.Predict.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TerminalSpec

/-!
# Atlas for predicting matches

This is a model for prediction (Paper I §ZC), together with exact reference
solutions — for both isolated terminals on every flight — as functions
of the local data. Specified for one fixed design (`Rig`).

Use with predicted half states, placement sequence and a pose that fits
both halves. These states and the pose need only satisfy certain equations
to high accuracy, as produced by the predictor. Nevertheless

* On each flight the pairing is *exact*: speeds, rays, binary shape.
* At each encounter, both poles agree to high accuracy.

The dependence on masses specified here is only for numerical purposes.
Exact pairing is required only at true masses.
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Three (Dim Knobs Terminal)
open Two.Final (Access)
open Predict Filter NC

/-- Data for a matching problem. -/
structure Rig (D : Dim) (r : ℕ) where
  k : Knobs
  t : Theme r
  m : Mass D.Body
  col : Col r D.p
  profile : Row D.p → Row D.p → Profile r D
  station : Option D.Ext → Terminal D
  triple : Option D.Ext → Fin 3 → D.Body
  wall : Option D.Ext → Triple.Split
  rule : ℝ → ℝ
  hint : Row D.p → Bool → Song r → ℤ → ℕ

abbrev Key (r : ℕ) := Side × ℕ × Fin (r+1) × ℕ

/-- Match assignments at fixed design. -/
structure Atlas (D : Dim) (r : ℕ) where
  row : Row D.p × Row D.p
  J : ℕ
  flip : ℤ → Bool
  table : Key r → Side → Access D.d
  axes : Key r → Side → Fin D.d
  read : Song r → Edge → Local D → Side → Tip D.d
  U : Song r → Side → ℕ → ℝ
  inc : Song r → Edge → Local D → Duo
  center : Song r → Central D → Duo

variable {D : Dim} {r : ℕ}

instance : Nonempty (Atlas D r) :=
  (nonempty_access D.d).elim fun a =>
    ⟨⟨0, 0, default, fun _ _ => a, default, 0, 0, 0, 0⟩⟩

def Rig.terminal (R : Rig D r) (i : ℤ) := R.station (R.col.site i)

namespace Atlas

variable (A : Atlas D r) (R : Rig D r)

def axis (w : Song r) (i : ℤ) (s : Side) :=
  A.axes (w.key A.J (edgeAt i s)) s

def access (w : Song r) (i : ℤ) (s : Side) :=
  A.table (w.key A.J (edgeAt i s)) s

/-- Associated model for the predictor theorem. -/
def model : Model D r where
  triple := R.triple
  designated j out _ := (R.station j).band out
  rule j := (R.station j).rule
  microcode j := (R.station j).microcode
  site _ := R.col.site
  inAxis w i := A.axis w i .past
  outAxis w i := A.axis w i .future
  hint w i := R.hint A.row.1 (A.flip i) w i
  U := A.U
  inc := A.inc
  longitude w e x s := (A.read w e x s).level
  center := A.center

def scene := R.profile A.row.1 A.row.2

/-- Both tips at an encounter, using pose `p` and approximate half states. -/
def tips (w : Song r) (W : ℤ → Wide D) (p : Duo) (far : Edge → Duo) (i : ℤ) (s : Side) :=
  let e := edgeAt i s
  A.read w e (arg e R.m W p (far e)) s

def wish (w : Song r) (p : Duo) (i : ℤ) (s : Side) :=
  (A.scene R w).wish (R.m, p.2) (edgeAt i s) s

/-- Triple angular momentum divided by circular action. -/
def ratio (w : Song r) (p : Duo) (i : ℤ) (s : Side) :=
  (R.terminal i).j * (A.wish R w p i s).action / (A.wish R w p i s).circ

def rays (w : Song r) (p : Duo) (tip : ℤ → Side → Tip D.d) (i : ℤ) (s : Side) :=
  (tip i s).rays (parity (A.flip i)) (A.ratio R w p i s)

/-- Conditions at actual matched tips. -/
structure Matched (w : Song r) (δ : ℝ) (W : ℤ → Wide D) (p : Duo)
    (tip : ℤ → Side → Tip D.d) : Prop where
  column (i s) : OnColumn (R.terminal i).toTerminalSite (A.access w i s) (w.n i) (W i) (tip i s)
  bound (i s) : ‖tip i s‖ ≤ w.L i ^ (0.005 * R.k.A)
  hit (i s) : Hit δ (tip i s) (parity (A.flip i)) (A.ratio R w p i s) (A.wish R w p i s).speed
    ((A.scene R w).ray (R.m, p.2) (edgeAt i s) s)
  size (i s) : A.ratio R w p i s ∈ Set.Icc δ δ⁻¹
  shape (i) : (A.rays R w p tip i .future).2 = (A.rays R w p tip (i+1) .past).2
  pole (i) : ‖(tip i .future).pole - (tip i .past).pole‖ ≤ (w.L i)⁻¹

/-- Guarantee for one schedule, given success of prediction. -/
structure Plays (w : Song r) (δ : ℝ) : Prop where
  certified (i s) : Certified (R.wall (R.col.site i)) R.rule s
    (R.terminal i).toTerminalSite (A.access w i s)
  axis (i s) : (A.access w i s).Axis (R.terminal i).plant (A.axis w i s)
  lip (e x y) : (A.model R).Admits w R.m δ e x → (A.model R).Admits w R.m δ e y →
    ‖A.read w e x - A.read w e y‖ ≤ Model.readCost w R.k e.near * ‖x - y‖
  matched (W p far) : (∀ i, ‖W i - (A.model R).target w i‖ ≤ δ) →
    (A.model R).Tracks w R.m W p far →
      A.Matched R w δ W p (A.tips R w W p far)

/-- Parallel evaluation of the local tips (also with approximate masses). -/
def Playable (δ : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃C : Ctx α⦄ ⦃w : α → Song r⦄ ⦃e : α → Edge⦄ ⦃x : α → Local D⦄,
    Tendsto w C.l (songs R.t A.J) → Song.Known .nc C w (fun a => (e a).i + 1) →
    Runs .nc C e → RunsR .nc C x →
    (∀ᶠ a in C.l, (A.model R).Admits (w a) R.m δ (e a) (x a)) →
    RunsR .nc C (fun a => A.read (w a) (e a) (x a))

structure Valid : Prop where
  frame : R.col.frame A.row.1 A.row.2
  flips (i) : A.flip i = decide (R.t.P ≤ i.natAbs % R.t.K)
  model : (A.model R).Valid R.m R.t A.J R.k
  plays : ∃ δ > 0, A.Playable R δ ∧ ∀ᶠ w in songs R.t A.J, A.Plays R w δ

end Atlas
end OAI.MathematicalPhysics.NewtonianGravity.One.Match
