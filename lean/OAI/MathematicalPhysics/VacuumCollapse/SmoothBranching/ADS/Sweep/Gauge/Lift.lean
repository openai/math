module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Plate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.WP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Drum

/-!
# Marked lifts to PEC

The canonical lift `lift` to the CEFE variables used in Sweep.
The algebraic boundary condition requires care with the free gauge.
We describe this both in the vacuum case and for metrics producing
small residuals.

To implement SB ADf1 and ADf3 by PEC we need a lift even for
Einstein to formal order. For that, it helps to have finite smooth jet
formulas working whether or not the metric satisfies Einstein.
We supply such formulas *through* the wall:

* Peeling by the Wall Normal gives an algebraic recovery of the
  would-be degenerate quotient for divided curvature.
* The same lift works exactly on the CEFE system with matter.
  Thus we can insert matter terms flat at a surface and use smooth
  calculus. In particular, there is no need to implement formal
  asymptotic expansions.

Here matter means stress tensor in the convention physical Einstein
tensor = 3 times physical metric + Ω² times matter.

## Inputs

* Coordinates `V 4` in a Drum, marked via `Wall (flat 4)`. The
  simplest input is `Wall.Local` on a relative open set. In the
  formal application `Rep.Compatible` suffices.
* Timelike threading and slicing.

## Gauges

Optionally the lifted fields are normalized slice by slice,
according to InitialAPI for the Cartan bridge. In any case we end
with a final gauge adaptation to agree with the algebraic
conventions required on the wall. The entire gauge adjustment is
smooth, through the wall; in normalized mode, on the bottom it
turns the spatial fields into universal functions just of bottom
ADM data and Ω (on the interior).

The lift comes with canonical wall gauge of the kind defined in
Plate; the flat model tractor provides a gauge for solving corner
compatibility in the formal case and for aligning actual solutions
on the wall by their markings.

Here we follow ADf1.1 in prescribing adapted frames (for the
reflection) and implementing the prescription by an ODE. Our
construction takes advantage of the flatness of the prescribed
tangential connection and avoids completely fixing the gauge there
through a geodesic prescription. In particular we obtain a
closed-form lift by finite differential operations. This helps also
for the finite-order comparison idea of ADf3.

## API map

* `LiftAPI` — lift, regularity (third jets), half-space model
* `SheetAPI` — lifted solutions including wall condition
* `FormalAPI` — corner compatibility
* `LiftSliceAPI` — spatial fields and ADM
* `InkAPI` — PEC residuals
* `AdapterAPI` — final gauge adjustment
* `WallFrameAPI` — uniqueness and comparison of wall connections
* `ThreadAPI` — local ODE through the wall (also in RecolorAPI)
* `ManufacturingAPI` — lower-level through second jets
* Also here: convergence via TendsJet, and PEC initial constraints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cartan

open CEFE _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Wall adaptation -/

def normalCut (I : Tcr) : ℝ :=
  Real.smoothTransition (4 * mdot I.n I.n - 2)

/-- Boost with spatial parameter v. -/
def wallBoost (v : V 3) : Mat 4 4 :=
  let t := Real.sqrt (1 + v ⬝ᵥ v)
  let f := fun w : V 4 =>
    tx (t * w 0 + v ⬝ᵥ sp w)
      (sp w + (w 0 + (v ⬝ᵥ sp w) / (1+t)) • v)
  Matrix.of fun i j => f (Pi.single j 1) i

/-- Algebraic adjustment realizing the conditions of `Adapted` when
the scale vanishes and the squared norm is 1. This gauge is smooth
everywhere, so can be used for fields of arbitrarily long duration. -/
def adapter (I : Tcr) : Mat 6 6 :=
  let χ := normalCut I * Real.smoothTransition (2 - 4 * I.Ω^2)
  let ν := mdot I.n I.n
  let b := sp I.n
  let v := (-(χ * I.n 0) / Real.sqrt (ν * (b ⬝ᵥ b))) • b
  parabolic 1 (wallBoost v) ((χ * I.s / ν) • I.n)

class AdapterAPI : Prop where
  cd_adapter : ContDiff ℝ ∞ adapter
  future_adapter (I : Tcr) : FutureGauge (adapter I)
  adapter_fixed {I : Tcr} (h : Adapted I) : adapter I = 1
  adapter_one {I : Tcr} (h : I.Ω = 1) : adapter I = 1
  adapted_adapter {I : Tcr} (h : I.Ω = 0) (hn : I.dot I = 1) :
    Adapted (gaugeI (adapter I) I)
  adapter_wall {I : Tcr} (h : I.Ω = 0) (hn : 3/4 ≤ I.dot I) :
    let J := gaugeI (adapter I) I
    J.s = 0 ∧ J.n 0 = 0

export AdapterAPI (cd_adapter future_adapter adapter_fixed adapter_one
  adapted_adapter adapter_wall)

lemma factor_adapter (I : Tcr) : factor (adapter I) = 1 := parabolic_factor ..

/-! ## Peeling -/

/-- Canonical slots without the divided field. -/
def bare (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (s : V 4 → Mat 4 4) : V 4 → Raw :=
  make ⟨g, Ω, 0⟩ (fun p => sliceCoframe (g p)) s

/-- Estimate for the divided field by combining two probes.
One gives Ω times the field, the other applies in the region with
spacelike tractor normal. Denominator normalized for unit tractor.
Away from the relevant locus the answer does not matter; the formula
is arranged to remain smooth there. -/
def probe (b : Raw) (dA : Two TAlg) (S : Mat 4 4) : Two LorAlg :=
  let I := b.I
  let scaled := map₂ TAlg.γ (curv b.A dA)
  let peeled := peel b.cof I.n (curvN b.A dA) (hTarget I.Ω (current b.cof S))
  let c := normalCut I
  let m := I.Ω ^ 2 + c + (I.dot I - 1)^2
  m⁻¹ • (I.Ω • scaled + c • peeled)

def bareLift (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (s : V 4 → Mat 4 4) (p : V 4) : Raw :=
  let u := bare g Ω s
  ((u p).I, (u p).A, probe (u p) (d₁ (parts (fun q => (u q).A) p)) (s p))

/-! ## Lift -/

def turn (normalized : Bool) (b : Raw) : Mat 6 6 :=
  if normalized then
    let Q := fixGauge b.spatial
    adapter (gaugeI Q b.I) * Q
  else adapter b.I

/-- CEFE lift of metric and scale. Vacuum case: s=0.
Optional slice normalization. -/
def lift (normalized : Bool) (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ)
    (s : V 4 → Mat 4 4) : V 4 → Raw :=
  gaugeRaw (bareLift g Ω s) (turn normalized ∘ bare g Ω s)

abbrev wallLift (normalized : Bool) (W : Wall (flat 4)) (s : V 4 → Mat 4 4) : V 4 → Raw :=
  lift normalized W.h.mat W.Ω s

/-! ## Marking lift -/

/-- Tractor tangent frame at the wall extended by the (normalized)
normal tractor. Argument v is the unit coordinate conormal. -/
def wallFrame (v : V 4) (b : Raw) : Frame :=
  let N := (Real.sqrt (b.I.dot b.I))⁻¹ • b.I.vec
  let f := Cartan.e b.conn
  fun i => f i + v i • (N - evalOne f v)

/-- Relative gauge for two solutions with the same tangential metric.
Direction 1 to 2. -/
def bridgeNick (v : V 4) (b b' : Raw) : Mat 6 6 :=
  let f := wallFrame v b
  let f' := wallFrame v b'
  byBasis X f (dual X f) X f' (dual X f')

/-- Tag of a marked Wall. -/
def tag (d : Drum) (W : Wall (flat 4)) (p : V 4) : V 4 :=
  cylMap (W.mark (d.retract p))

def wallRatio (d : Drum) (W : Wall (flat 4)) (p : V 4) : ℝ :=
  let v := pd 0 (tag d W) (d.retract p)
  Real.sqrt (W.h.mat (d.retract p) 0 0 / bil (eta 4) v v)

def wallGem (d : Drum) (W : Wall (flat 4)) (p : V 4) : V 6 :=
  wallRatio d W p • gem (tag d W p)

/-- Companion null for ξ and frame f, starting with any
v pairing to 1 with ξ. -/
def companion (ξ : V 6) (f : Frame) (v : V 6) : V 6 :=
  let w := v - evalOne f (horizontal f v)
  w - (pair w w / 2) • ξ

/-- Lift of the marking to a Nick matrix, only used on wall. -/
def wallNick (d : Drum) (W : Wall (flat 4)) (u : V 4 → Raw) (p : V 4) : Mat 6 6 :=
  let n := d.conormal p
  let f := wallFrame n (u p)
  let ξ := wallGem d W p
  let f' := fun i => pd i (wallGem d W) p + n i • pole
  let v := (wallRatio d W p)⁻¹ • gemDual (tag d W p)
  byBasis X f (dual X f) ξ f' (companion ξ f' v)

/-- PEC gauge implementing the lift. -/
def liftPlate (d : Drum) (normalized : Bool) (W : Wall (flat 4))
    (s : V 4 → Mat 4 4) : Plate where
  z := tag d W
  H := wallNick d W (wallLift normalized W s)
  a p := (wallLift normalized W s p).A 0

/-! ## Jet formulas -/

abbrev JetOne (E : Type) := E × Frm E

abbrev JetTwo (E : Type) := JetOne (JetOne E)

abbrev JetThree (E : Type) := JetOne (JetTwo E)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jetOne (f : V 4 → E) (p : V 4) : JetOne E :=
  (f p, parts f p)

def jetTwo (f : V 4 → E) : V 4 → JetTwo E :=
  jetOne (jetOne f)

def jetThree (f : V 4 → E) : V 4 → JetThree E :=
  jetOne (jetTwo f)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {p : V 4} {f f' : V 4 → E} {k : ℕ∞ω} {φ : E → F}

lemma cd_parts (h : ContDiffAt ℝ (k+1) f p) : ContDiffAt ℝ k (parts f) p :=
  contDiffAt_pi.mpr fun i => h.pd i le_rfl

lemma cd_jetOne (h : ContDiffAt ℝ (k+1) f p) : ContDiffAt ℝ k (jetOne f) p :=
  (h.of_le le_self_add).prodMk (cd_parts h)

lemma cd_jetTwo (h : ContDiffAt ℝ (k+2) f p) : ContDiffAt ℝ k (jetTwo f) p := by
  apply cd_jetOne; apply cd_jetOne; rw [add_assoc]; exact h

lemma cd_jetThree (h : ContDiffAt ℝ (k+3) f p) : ContDiffAt ℝ k (jetThree f) p := by
  apply cd_jetOne; apply cd_jetTwo; rw [add_assoc]; exact h

lemma parts_congr (h : f =ᶠ[𝓝 p] f') : parts f p = parts f' p :=
  funext fun _ => h.pd_eq

lemma jetOne_congr (h : f =ᶠ[𝓝 p] f') : jetOne f p = jetOne f' p :=
  Prod.ext h.eq_of_nhds (parts_congr h)

lemma jetTwo_congr (h : f =ᶠ[𝓝 p] f') : jetTwo f p = jetTwo f' p :=
  jetOne_congr (h.eventuallyEq_nhds.mono fun _ hq => jetOne_congr hq)

lemma jetThree_congr (h : f =ᶠ[𝓝 p] f') : jetThree f p = jetThree f' p :=
  jetOne_congr (h.eventuallyEq_nhds.mono fun _ hq => jetTwo_congr hq)

def jetMap (φ : E → F) (b : JetOne E) : JetOne F :=
  (φ b.1, fun i => fderiv ℝ φ b.1 (b.2 i))

lemma cd_jetMap {b : JetOne E} (h : ContDiffAt ℝ (k+1) φ b.1) :
    ContDiffAt ℝ k (jetMap φ) b :=
  ((h.of_le le_self_add).comp b contDiffAt_id.fst).prodMk
    (contDiffAt_pi.mpr fun _ =>
      ((h.fderiv_right le_rfl).comp b contDiffAt_id.fst).clm_apply
        (contDiffAt_pi.mp contDiffAt_id.snd _))

lemma jetMap_apply (h : DifferentiableAt ℝ φ (f p)) (hf : DifferentiableAt ℝ f p) :
    jetMap φ (jetOne f p) = jetOne (φ ∘ f) p :=
  Prod.ext rfl (funext fun _ => (pd_comp h hf).symm)

end

/-- Metric, scale and matter. -/
abbrev Triple := Mat 4 4 × ℝ × Mat 4 4

def triple (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (s : V 4 → Mat 4 4) (p : V 4) : Triple :=
  (g p, Ω p, s p)

/-- Regular sliced metric, scale, matter. -/
structure LiftAt (k : ℕ∞ω) (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (s : V 4 → Mat 4 4)
    (p : V 4) : Prop where
  cd_g : ContDiffAt ℝ k g p
  cd_Ω : ContDiffAt ℝ k Ω p
  cd_s : ContDiffAt ℝ k s p
  sliced : ∀ᶠ q in 𝓝 p, Sliced (g q)

lemma LiftAt.of_le {g Ω s p} {k l : ℕ∞ω} (h : LiftAt k g Ω s p) (he : l ≤ k) :
    LiftAt l g Ω s p :=
  ⟨h.cd_g.of_le he, h.cd_Ω.of_le he, h.cd_s.of_le he, h.sliced⟩

lemma LiftAt.eventually {g Ω s p} {k : ℕ∞ω} (h : LiftAt k g Ω s p) (hk : k ≠ ∞) :
    ∀ᶠ q in 𝓝 p, LiftAt k g Ω s q := by
  filter_upwards [h.cd_g.eventually hk, h.cd_Ω.eventually hk, h.cd_s.eventually hk,
    h.sliced.eventually_nhds] with q a b c d
  exact ⟨a,b,c,d⟩

/-- Desired geometric outputs, also without field equations. -/
structure Lifted (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (u : V 4 → Raw)
    (p : V 4) : Prop where
  metric : (u p).metric = g p
  scale : (u p).I.Ω = Ω p
  frame : TimeFrame (u p).cof
  thread : g p 0 0 < 0 → Thread (u p).cof 0

class LiftAPI : Prop where
  /-- Smooth expression through third derivatives. -/
  lift_slots (normalized : Bool) :
    ∃ f : JetThree Triple → Raw,
      (∀ b : JetThree Triple, Sliced b.1.1.1.1 → ContDiffAt ℝ ∞ f b) ∧
      ∀ ⦃g Ω s p⦄, LiftAt 3 g Ω s p →
        lift normalized g Ω s p = f (jetThree (triple g Ω s) p)

  lifted (normalized : Bool) {g Ω s p} (h : LiftAt 3 g Ω s p) :
    Lifted g Ω (lift normalized g Ω s) p

  /-- In particular we can recover Cholesky coframe in a physical chart. -/
  cof_lift_one {g Ω s p} (h : LiftAt 3 g Ω s p) (h₁ : Ω p = 1) :
    (lift false g Ω s p).cof = sliceCoframe (g p)

  /-- Half-space model. -/
  flatLift (c : ℝ) (v : V 3) (p : V 4) :
    let Ω := fun q : V 4 => c + v ⬝ᵥ sp q
    lift false (fun _ => eta 4) Ω 0 p =
      ((Ω p, tx 0 v, 0), (fun i => (0, Pi.single i 1, 0, 0)), 0)

export LiftAPI (lift_slots lifted cof_lift_one flatLift)

lemma cd_lift [LiftAPI] (normalized : Bool) {k : ℕ∞ω} (hk : k ≤ ∞) {g Ω s p}
    (h : LiftAt (k + 3) g Ω s p) :
    ContDiffAt ℝ k (lift normalized g Ω s) p := by
  obtain ⟨f,hf,he⟩ := lift_slots normalized
  have h' : LiftAt 3 g Ω s p := h.of_le le_add_self
  have ht : ContDiffAt ℝ (k+3) (triple g Ω s) p :=
    h.cd_g.prodMk (h.cd_Ω.prodMk h.cd_s)
  apply (((hf _ h.sliced.self_of_nhds).of_le hk).comp p (cd_jetThree ht)).congr_of_eventuallyEq
  filter_upwards [h'.eventually (by decide)] with q hq
  exact he hq

/-! ## Lifting marked solutions -/

/-- Inputs on an open part of a Drum. -/
structure Sheet (d : Drum) (W : Wall (flat 4)) (k : ℕ∞ω) (U : Set (V 4)) : Prop where
  dirichlet : W.Dirichlet k U
  tube : RelOpen U d.tube
  time : ∀ p ∈ U, W.h.time p (tx 1 0)
  sliced : ∀ p ∈ U, Sliced (W.h.mat p)

/-- Matter field equation on such a sheet. -/
structure HasSource (W : Wall (flat 4)) (k : ℕ∞ω) (U : Set (V 4))
    (s : V 4 → Mat 4 4) : Prop where
  reg : ∀ p ∈ U, RegNear k s p
  einstein : ∀ p ∈ interior U,
    Coord.einstein W.g.mat p = (3:ℝ) • W.g.mat p + W.Ω p ^ 2 • s p

/-- Variant of Sat for matter. -/
structure Plate.Ink (B : Plate) (d : Drum) (k : ℕ∞ω) (u : V 4 → Raw) (p : V 4)
    (Y : Current) : Prop where
  valid : B.Valid d k p
  reg : RegNear k u p
  thread : Thread (u p).cof 0
  exact_eq : Exact u 1 p Y
  temporal : (u p).A 0 = B.a p
  tracks : p ∈ d.wall → Tracks d B.H p (u p)

class SheetAPI : Prop where
  sheetLiftAt {d W k U} (hw : Sheet d W k U) {p} (hp : p ∈ U) {s}
      (hs : ContDiffAt ℝ k s p) :
    LiftAt k W.h.mat W.Ω s p

  /-- Lifting a marked solution. -/
  sat_lift (normalized : Bool) {k : ℕ∞ω} {d W U}
      (hw : Sheet d W (k+8) U) (hl : W.Local (k+8) U)
      {p} (hp : p ∈ U) :
    (liftPlate d normalized W 0).Sat d k (wallLift normalized W 0) p

  /-- Also lifts with matter, including the boundary condition. -/
  ink_lift (normalized : Bool) {k : ℕ∞ω} {d W U s}
      (hw : Sheet d W (k+8) U) (hs : HasSource W (k+8) U s)
      {p} (hp : p ∈ U) :
    let u := wallLift normalized W s
    (liftPlate d normalized W s).Ink d k u p (current (u p).cof (s p))

  /-- In particular the PEC boundary condition holds exactly. -/
  ink_gap {B : Plate} {d : Drum} {k : ℕ∞ω} {u : V 4 → Raw} {p : V 4}
      (hk : 2 ≤ k) (hp : p ∈ d.wall)
      (h : ∀ᶠ q in 𝓝[d.wall] p, ∃ Y, B.Ink d k u q Y) :
    (B.problem d).gap d (writeState u) p = 0

  /-- Locality of the lift (agreeing on a relative-open part suffices). -/
  sheet_agree (normalized : Bool) {d W W' U}
      (hw : Sheet d W 4 U) (hw' : Sheet d W' 4 U)
      (hg : EqOn W.h.mat W'.h.mat U) (ho : EqOn W.Ω W'.Ω U)
      (hm : EqOn W.mark W'.mark (U ∩ d.wall)) :
    EqOn (wallLift normalized W 0) (wallLift normalized W' 0) U ∧
    EqOn (liftPlate d normalized W 0).z (liftPlate d normalized W' 0).z (U ∩ d.wall) ∧
    EqOn (liftPlate d normalized W 0).H (liftPlate d normalized W' 0).H (U ∩ d.wall)

  /-- Wall matrix field smoothness from smooth second jets along the wall.
  No smoothing of W is required. -/
  smoothNick (normalized : Bool) {d W U} (hw : Sheet d W 8 U)
      (hl : W.Local 8 U)
      {p} (hp : p ∈ U ∩ d.wall)
      (hg : SmoothNear (jetTwo W.h.mat ∘ d.retract) p)
      (ho : SmoothNear (jetTwo W.Ω ∘ d.retract) p)
      (hz : SmoothNear (tag d W) p) :
    SmoothNear ((liftPlate d normalized W 0).H ∘ d.retract) p

export SheetAPI (sheetLiftAt sat_lift ink_lift ink_gap sheet_agree smoothNick)

/-! ## Wall connection comparison -/

class WallFrameAPI : Prop where
  /-- The tangential tractor connection is fixed by the solder
  and parallel scale tractor. Here y parametrizes the wall. -/
  wall_unique {u u' : V 4 → Raw} {y : V 4 → V 4} {p : V 4}
      (hu : ContDiffAt ℝ 1 u (y p)) (hu' : ContDiffAt ℝ 1 u' (y p))
      (hy : ContDiffAt ℝ 2 y p)
      (hr : 3 ≤ Module.finrank ℝ (fderiv ℝ y p).range)
      (he : ∀ᶠ q in 𝓝 p, (∃ Y, Exact u 1 (y q) Y) ∧ (∃ Y, Exact u' 1 (y q) Y))
      (ho : ∀ᶠ q in 𝓝 p, (u (y q)).I.Ω = 0)
      (hi : ∀ᶠ q in 𝓝 p, (u (y q)).I = (u' (y q)).I)
      (hs : ∀ᶠ q in 𝓝 p,
        Cartan.e (pullback (rawConn u) y q) = Cartan.e (pullback (rawConn u') y q)) :
    pullback (rawConn u) y p = pullback (rawConn u') y p

  cd_bridgeNick {B B' : Plate} {d : Drum} {p : V 4} {b b' : Raw}
      (hp : p ∈ d.wall)
      (h : B.Valid d 1 p) (h' : B'.Valid d 1 p)
      (ht : Tracks d B.H p b) (ht' : Tracks d B'.H p b')
      (hf : Thread b.cof 0) (hf' : Thread b'.cof 0) :
    ContDiffAt ℝ ∞ (fun s : V 4 × Raw × Raw => bridgeNick s.1 s.2.1 s.2.2)
      (d.conormal p, b, b')

  tint_eq {B B' : Plate} {d : Drum} {p : V 4} {b b' : Raw}
      (hp : p ∈ d.wall)
      (h : B.Valid d 1 p) (h' : B'.Valid d 1 p)
      (ht : Tracks d B.H p b) (ht' : Tracks d B'.H p b')
      (hf : Thread b.cof 0)
      (hz : B.z =ᶠ[𝓝[d.wall] p] B'.z)
      (hg : b.metric 0 0 = b'.metric 0 0) :
    tint (B.z p) (B.H p) = tint (B'.z p) (B'.H p)

  /-- Identification of the relative gauge; the scale here is 1. -/
  bridgeNick_eq {B B' : Plate} {d : Drum} {p : V 4} {b b' : Raw}
      (hp : p ∈ d.wall)
      (h : B.Valid d 1 p) (h' : B'.Valid d 1 p)
      (ht : Tracks d B.H p b) (ht' : Tracks d B'.H p b')
      (hf : Thread b.cof 0) (hf' : Thread b'.cof 0)
      (hz : B.z =ᶠ[𝓝[d.wall] p] B'.z)
      (hscale : ∀ᶠ q in 𝓝[d.wall] p,
        tint (B.z q) (B.H q) = tint (B'.z q) (B'.H q)) :
    let Q := bridgeNick (d.conormal p) b b'
    Q = adj (B'.H p) * B.H p ∧ IsGauge Q ∧ factor Q = 1

  tracks_gaugeRaw {B B' : Plate} {d : Drum} {p : V 4} {u : V 4 → Raw}
      {G : V 4 → Mat 6 6}
      (hp : p ∈ d.wall)
      (h : B.Valid d 1 p) (h' : B'.Valid d 1 p)
      (ht : Tracks d B.H p (u p))
      (hg : ∀ᶠ q in 𝓝 p, IsGauge (G q))
      (hd : DifferentiableAt ℝ G p)
      (hm : ∀ᶠ q in 𝓝[d.wall] p, B'.H q * G q = B.H q) :
    Tracks d B'.H p (gaugeRaw u G p)

export WallFrameAPI (wall_unique cd_bridgeNick tint_eq bridgeNick_eq tracks_gaugeRaw)

/-! ## ODE gauge transfer (for RecolorAPI) -/

class ThreadAPI : Prop where
  /-- Local wall coordinate/gauge change implementing a new prescription. -/
  recolorWall {d : Drum} {U : Set (V 4)} {u : V 4 → Raw} {B B' : Plate} {p q : V 4}
      (hU : RelOpen U d.tube)
      (h : ∀ r ∈ U, B.Sat d 3 u r)
      (hpos : ∀ r ∈ interior U, 0 < (u r).I.Ω)
      (hp : p ∈ d.wall) (hq : q ∈ U ∩ d.wall)
      (hv : ∀ᶠ r in 𝓝[d.wall] p, B'.Valid d 2 r)
      (hz : B'.z p = B.z q) :
    ∃ S y G, S ∈ 𝓝[d.wall] q ∧ y p = q ∧
      ContDiffAt ℝ 1 y p ∧ ContDiffAt ℝ 1 G p ∧
      ∀ᶠ r in 𝓝[d.wall] p,
        ThreadWall d B B' y G r ∧ ThreadODE u B'.a y G r ∧
        ∀ s ∈ S, B'.z r = B.z s → y r = s

  /-- Apply a coordinate/gauge change. -/
  recolorAt {d : Drum} {k : ℕ∞ω} {u : V 4 → Raw} {B B' : Plate} {p : V 4}
      {y : V 4 → V 4} {G : V 4 → Mat 6 6}
      (low : 2 ≤ k)
      (h : B.Sat d k u (y p))
      (hv : B'.Valid d k p)
      (hy : RegNear (k+1) y p)
      (hd : (jacmat y p).det ≠ 0)
      (hG : RegNear (k+1) G p)
      (hg : ∀ᶠ r in 𝓝 p, IsGauge (G r))
      (hode : ThreadODE u B'.a y G p)
      (hwall : p ∈ d.wall → ∀ᶠ r in 𝓝[d.wall] p, ThreadWall d B B' y G r)
      (ht : Thread (transform u y G p).cof 0) :
    B'.Sat d k (transform u y G) p

/-! ## Formal data -/

class FormalAPI : Prop where
  /-- Even for formal vacuum data, one can arrange an actual valid
  gauge around the corner. It yields the PEC compatibility condition. -/
  formalLift (normalized : Bool) {d : Drum} {W : Wall (flat 4)} {U : Set (V 4)}
      (hw : Sheet d W ∞ U) (hU : tx 0 '' d.base ⊆ U)
      (he : ∀ x ∈ interior d.base, ∀ j : ℕ,
        iteratedFDeriv ℝ j ((flat 4).ricci W.g.mat + (3 : ℝ) • W.g.mat) (tx 0 x) = 0) :
    let u := wallLift normalized W 0
    ∃ B : Plate, B.z = tag d W ∧
      (∀ x ∈ d.base,
        (∀ᶠ p in 𝓝[d.tube] (tx 0 x), B.Valid d ∞ p) ∧ B.Sat d ∞ u (tx 0 x)) ∧
      ∀ x ∈ d.rim, (B.problem d).Corner d (writeState u ∘ tx 0) x

export FormalAPI (formalLift)

/-! ## Spatial data -/

/-- Interior slice lift of ADM data and compactifier,
in normalized-then-adapted gauge. -/
def spLift (Ω : V 3 → ℝ) (d : Data) : V 3 → RawSp :=
  let u := normADM 1 Ω d
  gaugeSp u (fun x => adapter (u x).I)

lemma spLift_congr {Ω Ω' : V 3 → ℝ} {d d' : Data} {x : V 3}
    (he : Ω =ᶠ[𝓝 x] Ω') (hd : d =ᶠ[𝓝 x] d') :
    spLift Ω d x = spLift Ω' d' x := by
  have h : normADM 1 Ω d =ᶠ[𝓝 x] normADM 1 Ω' d' := by
    filter_upwards [he.eventuallyEq_nhds, hd.eventuallyEq_nhds] with y hy hd
    exact normADM_congr hy hd _
  exact gaugeSp_congr h.eq_of_nhds (h.fun_comp fun a => adapter a.I)

lemma cd_spLift [InitialAPI] [AdapterAPI]
    {Ω : V 3 → ℝ} {d : Data} {x : V 3} {k : ℕ∞ω} (hk : k ≤ ∞)
    (ho : ContDiffAt ℝ (k+3) Ω x) (hne : Ω x ≠ 0)
    (hd : ContDiffAt ℝ (k+3) d x) (hp : (d.h x).PosDef) :
    ContDiffAt ℝ k (spLift Ω d) x := by
  rw [show k + 3 = k + 1 + 2 by rw [add_assoc]; rfl] at ho hd
  have hc := cd_normADM ho hne hd hp 1
  have hl : k + 1 ≤ ∞ := add_le_add_left hk 1
  exact cd_gaugeSp (hc.of_le le_self_add)
    ((cd_adapter.of_le hl).contDiffAt.comp x hc.fst) (future_adapter _).gauge

lemma spLift_spec [InitialAPI] [AdapterAPI]
    {Ω : V 3 → ℝ} {d : Data} {x : V 3}
    (ho : ContDiffAt ℝ 4 Ω x) (hne : Ω x ≠ 0)
    (hd : DataAt 4 d x) :
    let u := spLift Ω d
    (d.VacAtΛ (-3) x → ExactSp u 1 x 0) ∧ selector u x = d x ∧
      (u x).Inside ∧ (u x).I.Ω = Ω x := by
  obtain ⟨he, hs, hn, hw⟩ := normADM_spec ho hne hd 1
  have hc := cd_normADM (k := 2) ho hne hd.cd hd.valid.self_of_nhds.pos 1
  let Q := fun y => adapter (normADM 1 Ω d y).I
  have hQ : ContDiffAt ℝ 2 Q x :=
    ((cd_adapter.of_le (by decide : 2 ≤ (∞ : ℕ∞ω))).contDiffAt.comp x hc.fst)
  obtain ⟨hi, hs'⟩ := selector_gauge (hc.differentiableAt (by decide))
    ⟨hn.spacelike, hw ▸ hne⟩ hQ (.of_forall fun _ => future_adapter _)
  refine ⟨fun hv => ?_, hs'.trans hs, hi, ?_⟩
  · have hz : charge 1 d x = 0 :=
      (charge_zero_iff hd.valid.self_of_nhds 1).2 (by rwa [mul_one])
    rw [hz, gaugeY_zero] at he
    have he' := exact_gaugeSp (hc.differentiableAt (by decide))
      hQ (.of_forall fun _ => (future_adapter _).gauge) he
    rwa [gaugeY_zero] at he'
  · dsimp only [spLift]
    rw [gaugeSp_I, gaugeI_Ω _ (future_adapter _).gauge, factor_adapter, hw, one_mul]

class LiftSliceAPI : Prop where
  cut_wallLift {W : Wall (flat 4)} {s : V 4 → Mat 4 4} {t : ℝ} {x : V 3}
      (h : LiftAt 6 W.h.mat W.Ω s (tx t x))
      (hx : 0 < W.Ω (tx t x))
      (he : ∀ᶠ z in 𝓝 x, ∃ Y, Exact (wallLift true W s) 1 (tx t z) Y) :
    (wallLift true W s (tx t x)).spatial =
      spLift (W.Ω ∘ tx t) (Coord.sliceData W.g.mat t) x

  cut_wallLift_one {W : Wall (flat 4)} {s : V 4 → Mat 4 4} {t : ℝ} {x : V 3}
      (h : LiftAt 6 W.h.mat W.Ω s (tx t x))
      (hx : ∀ᶠ q in 𝓝 (tx t x), W.Ω q = 1)
      (he : ∀ᶠ z in 𝓝 x, ∃ Y, Exact (wallLift false W s) 1 (tx t z) Y) :
    (wallLift false W s (tx t x)).spatial = adm 1 (Coord.sliceData W.g.mat t) x ∧
    (wallLift false W s (tx t x)).cof = sliceCoframe (W.h.mat (tx t x))

export LiftSliceAPI (cut_wallLift cut_wallLift_one)

/-! ## Further PEC consequences -/

lemma Plate.ink_zero {B : Plate} {d : Drum} {u : V 4 → Raw} {p : V 4} {k : ℕ∞ω} :
    B.Ink d k u p 0 ↔ B.Sat d k u p := by
  constructor <;> rintro ⟨a,b,c,d,e,f⟩ <;> exact ⟨a,b,c,d,e,f⟩

lemma Plate.Ink.of_le {B : Plate} {d : Drum} {u : V 4 → Raw} {p : V 4} {k l : ℕ∞ω} {Y}
    (h : B.Ink d k u p Y) (hle : l ≤ k) : B.Ink d l u p Y :=
  ⟨h.valid.of_le hle, h.reg.of_le hle, h.thread, h.exact_eq, h.temporal, h.tracks⟩

lemma nice_problem [PlateAPI] {B : Plate} {d : Drum} {p : V 4}
    (h : B.Valid d ∞ p) : (B.problem d).Nice d p where
  toValid := valid_problem (by decide) h
  smooth_force _ := .of_forall fun _ => contDiffAt_const
  smooth_wall hp := (h.reg_H hp).mono fun _ hH => cd_shadow hH

lemma cd_cof_stateOf (k : ℕ∞ω) :
    ContDiff ℝ k (fun z : RawSp × TAlg => (stateOf z.1).cof z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let A := fun z : RawSp × TAlg => join z.2 z.1.A
  have hA : ContDiffAt ℝ k A x := by
    apply contDiffAt_pi.mpr; intro i
    cases i using Fin.cases with
    | zero => exact contDiffAt_id.snd
    | succ i =>
      have h : ContDiffAt ℝ k (fun z => z.1.A) x := contDiffAt_id.fst.snd.fst
      have hi := contDiffAt_pi.mp h i
      fin_cases i <;> exact hi
  have h : ContDiffAt ℝ k (fun z => ((0, A z, 0) : Raw)) x :=
    contDiffAt_const.prodMk (hA.prodMk contDiffAt_const)
  exact cd_rawcof h

lemma eventually_cof_stateOf {b : RawSp} {a : TAlg} (h : TimeFrame ((stateOf b).cof a)) :
    ∀ᶠ w in 𝓝 b, TimeFrame ((stateOf w).cof a) :=
  have ha : Continuous (fun w : RawSp => (w, a)) :=
    continuous_id.prodMk continuous_const
  have hc : ContinuousAt (fun w => (stateOf w).cof a) b :=
    ((cd_cof_stateOf 0).continuous.comp ha).continuousAt
  hc.eventually h.eventually

lemma initial_stateOf [StateAPI] {b : V 3 → RawSp} {x : V 3} {P : Problem}
    {κ : ℝ} {a : TAlg} (h : ExactSp b κ x 0) (hb : ContinuousAt b x)
    (ht : TimeFrame ((stateOf (b x)).cof a)) (hc : P.c = 1) :
    P.Initial (stateOf ∘ b) κ x := by
  refine ⟨h.cons.congr ?_, h.normEq, rfl⟩
  filter_upwards [hb.eventually (eventually_cof_stateOf ht)] with y hy
  rw [Problem.data, Function.comp_apply, hc, raw_spatial, spatialOf_stateOf hy]

/-- Initial constraint for unsplit matter solutions. For `ink_lift`, hypothesis
on Y can be checked with e.g. `CEFE.current_zero_iff`. -/
lemma initial_writeState [StateAPI] {u : V 4 → Raw} {x : V 3} {κ : ℝ} {Y : Current} {P : Problem}
    (h : Exact u κ (tx 0 x) Y) (ht : TimeFrame (u (tx 0 x)).cof)
    (hY : Y 0 = 0) (hu : DifferentiableAt ℝ u (tx 0 x)) (hc : P.c = 1) :
    P.Initial (writeState u ∘ tx 0) κ x := by
  have he := h.cut hu
  rw [hY] at he
  rw [← stateOf_spatial_cof] at ht
  exact initial_stateOf he
    (rawSpCL.continuous.continuousAt.comp
      (hu.continuousAt.comp (continuousAt_const.tx continuousAt_id))) ht hc

class InkAPI : Prop where
  /-- Residual through Y. -/
  resid_ink :
    ∃ f : JetOne Raw × JetOne Current → State,
      (∀ r : JetOne Raw, TimeFrame r.1.cof →
        (∀ y, ContDiffAt ℝ ∞ f (r,y)) ∧ f (r,0) = 0) ∧
      ∀ ⦃B : Plate⦄ ⦃d : Drum⦄ ⦃u : V 4 → Raw⦄ ⦃p : V 4⦄ ⦃Y : V 4 → Current⦄,
        p ∈ d.tube →
        (∀ᶠ q in 𝓝[d.tube] p, B.Ink d 2 u q (Y q)) →
        DifferentiableAt ℝ Y p →
        (B.problem d).resid (writeState u) p = f (jetOne u p,jetOne Y p)

  flat_ink {B : Plate} {d : Drum} {u : V 4 → Raw} {p : V 4} {Y : V 4 → Current}
      (hp : p ∈ d.tube)
      (h : ∀ᶠ q in 𝓝[d.tube] p, B.Ink d ∞ u q (Y q))
      (hy : FlatAt Y p) :
    FlatAt ((B.problem d).resid (writeState u)) p

  /-- Corner in the solution case. -/
  corner_sat {B : Plate} {d : Drum} {u : V 4 → Raw} {x : V 3}
      (hx : x ∈ d.rim)
      (h : ∀ᶠ q in 𝓝[d.tube] (tx 0 x), B.Sat d ∞ u q) :
    (B.problem d).Corner d (writeState u ∘ tx 0) x

export InkAPI (resid_ink flat_ink corner_sat)

/-! ## Convergence -/

variable {ι : Type*} {n : ℕ} {l : Filter ι}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma tendsJet_parts {f : ι → V 4 → E} {f₀ : V 4 → E} {p : ι → V 4} {p₀}
    (h : TendsJet (n+1) l f p f₀ p₀) :
    TendsJet n l (fun i => parts (f i)) p (parts f₀) p₀ := by
  apply TendsJet.pi; intro j
  exact (h.fderiv_right le_rfl).clm_apply (TendsJet.fixed (c := Pi.single j 1))

lemma tendsJet_parts3 {f : ι → V 3 → E} {f₀ : V 3 → E} {p : ι → V 3} {p₀}
    (h : TendsJet (n+1) l f p f₀ p₀) :
    TendsJet n l (fun i => parts3 (f i)) p (parts3 f₀) p₀ := by
  apply TendsJet.pi; intro j
  exact (h.fderiv_right le_rfl).clm_apply (TendsJet.fixed (c := Pi.single j 1))

lemma tendsJet_jetOne {f : ι → V 4 → E} {f₀ : V 4 → E} {p : ι → V 4} {p₀}
    (h : TendsJet (n+1) l f p f₀ p₀) :
    TendsJet n l (fun i => jetOne (f i)) p (jetOne f₀) p₀ :=
  (h.of_le n.le_succ).prodMk (tendsJet_parts h)

end

lemma le_infOrder (j : ℕ) : (j : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (j : ℕ∞)))

lemma tendsJet_lift [LiftAPI] (normalized : Bool)
    {g s : ι → V 4 → Mat 4 4} {Ω : ι → V 4 → ℝ} {p : ι → V 4}
    {g₀ Ω₀ s₀ p₀}
    (hg : TendsJet (n+3) l g p g₀ p₀)
    (ho : TendsJet (n+3) l Ω p Ω₀ p₀)
    (hs : TendsJet (n+3) l s p s₀ p₀)
    (h : ∀ᶠ i in l, ∀ᶠ q in 𝓝 (p i), Sliced (g i q))
    (h₀ : ∀ᶠ q in 𝓝 p₀, Sliced (g₀ q)) :
    TendsJet n l (fun i => lift normalized (g i) (Ω i) (s i)) p
      (lift normalized g₀ Ω₀ s₀) p₀ := by
  obtain ⟨f, hf, he⟩ := lift_slots normalized
  have H : TendsJet n l (fun i => jetThree (triple (g i) (Ω i) (s i))) p
      (jetThree (triple g₀ Ω₀ s₀)) p₀ := by
    apply tendsJet_jetOne
    apply tendsJet_jetOne
    exact tendsJet_jetOne (hg.prodMk (ho.prodMk hs))
  have hn : (3 : ℕ∞ω) ≤ ((n+3 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_add_left 3 n
  apply TendsJet.congr (H.post ((hf _ h₀.self_of_nhds).of_le (le_infOrder _)))
  · filter_upwards [hg.eventually_cd, ho.eventually_cd, hs.eventually_cd, h] with i a b c d
    filter_upwards [(LiftAt.of_le ⟨a,b,c,d⟩ hn).eventually (by decide)] with q hq
    exact (he hq).symm
  · filter_upwards [(LiftAt.of_le ⟨hg.cd,ho.cd,hs.cd,h₀⟩ hn).eventually (by decide)] with q hq
    exact (he hq).symm

lemma tendsJet_gaugeSp [InitialAPI]
    {u : ι → V 3 → RawSp} {G : ι → V 3 → Mat 6 6} {x u₀ G₀ x₀}
    (hu : TendsJet n l u x u₀ x₀)
    (hG : TendsJet (n+1) l G x G₀ x₀) (h : IsGauge (G₀ x₀)) :
    TendsJet n l (fun i => gaugeSp (u i) (G i)) x (gaugeSp u₀ G₀) x₀ :=
  ((hG.of_le n.le_succ).prodMk ((tendsJet_parts3 hG).prodMk hu)).post
    (cd_gaugeSpAt _ h _ _)

lemma tendsJet_adm [InitialAPI] (κ : ℝ)
    {d : ι → Data} {d₀ : Data} {x x₀}
    (hd : TendsJet (n+2) l d x d₀ x₀) (hp : (d₀.h x₀).PosDef) :
    TendsJet n l (fun i => adm κ (d i)) x (adm κ d₀) x₀ := by
  have h1 := hd.of_le (n+1).le_succ
  have ha : TendsJet (n+1) l (fun i => admA κ (d i)) x (admA κ d₀) x₀ :=
    (h1.fst.prodMk (h1.snd.prodMk (tendsJet_parts3 hd.fst))).post
      (cd_admASlot hp _ _ κ)
  exact ((ha.of_le n.le_succ).prodMk (tendsJet_parts3 ha)).post
    (cd_admFromA κ).contDiffAt

lemma tendsJet_normADM [InitialAPI] (κ : ℝ)
    {Ω : ι → V 3 → ℝ} {d : ι → Data} {Ω₀} {d₀ : Data} {x x₀}
    (ho : TendsJet (n+2) l Ω x Ω₀ x₀) (hne : Ω₀ x₀ ≠ 0)
    (hd : TendsJet (n+2) l d x d₀ x₀) (hp : (d₀.h x₀).PosDef) :
    TendsJet n l (fun i => normADM κ (Ω i) (d i)) x (normADM κ Ω₀ d₀) x₀ := by
  apply tendsJet_gaugeSp (tendsJet_adm κ hd hp) _ (future_normGauge hp hne).gauge
  exact ((ho.of_le (n+1).le_succ).prodMk
    ((tendsJet_parts3 ho).prodMk (hd.of_le (n+1).le_succ))).post
      (cd_normGaugeSlot hne _ hp _)

lemma tendsJet_spLift [InitialAPI] [AdapterAPI]
    {Ω : ι → V 3 → ℝ} {d : ι → Data} {Ω₀} {d₀ : Data} {x x₀}
    (ho : TendsJet (n+3) l Ω x Ω₀ x₀) (hne : Ω₀ x₀ ≠ 0)
    (hd : TendsJet (n+3) l d x d₀ x₀) (hp : (d₀.h x₀).PosDef) :
    TendsJet n l (fun i => spLift (Ω i) (d i)) x (spLift Ω₀ d₀) x₀ := by
  have h := tendsJet_normADM (n := n+1) 1 ho hne hd hp
  apply tendsJet_gaugeSp (h.of_le n.le_succ) _ (future_adapter _).gauge
  exact h.fst.post (cd_adapter.contDiffAt.of_le (le_infOrder _))

/-! ## Shadow extension -/

open Drum

section
variable {d : Drum} {H : V 4 → Mat 6 6} {p : V 4}

lemma retract_idem (hp : d.depth (sp p) < d.width) :
    d.retract ∘ d.retract =ᶠ[𝓝 p] d.retract :=
  ((tendsto_retract' hp).eventually self_mem_nhdsWithin).mono fun _ => retract_eq

lemma shadow_I (hp : d.depth (sp p) < d.width) :
    (shadow d H p).I = (shadow d H (d.retract p)).I := by
  simp only [shadow, shadowMap, Shadow.I, Function.comp_apply, retract_eq (retract_mem hp)]

lemma shadow_A (hp : d.depth (sp p) < d.width)
    (hh : DifferentiableAt ℝ (H ∘ d.retract) (d.retract p)) :
    (shadow d H p).A =
      pull₁ (jacmat d.retract p) (shadow d H (d.retract p)).A := by
  let h := H ∘ d.retract
  have he : h =ᶠ[𝓝 p] h ∘ d.retract := (retract_idem hp).symm.fun_comp H
  have hd := (contDiffAt_retract' (k := 1) hp).differentiableAt one_ne_zero
  funext i
  rw [pull₁,push,sum4_eq]
  change TAlg.ofMatCL (adj (h p) * pd i h p) = _
  rw [he.eq_of_nhds, he.pd_eq, pd_comp hh hd, fderiv_apply_eq_sum_pd]
  simp only [Finset.mul_sum, map_sum, Matrix.mul_smul, map_smul]
  rfl

/-- Shadow recovered *throughout* a collar from tracking solutions. -/
lemma shadow_eq {b : Raw} (hp : d.depth (sp p) < d.width)
    (ht : Tracks d H (d.retract p) b)
    (hh : DifferentiableAt ℝ (H ∘ d.retract) (d.retract p)) :
    shadow d H p = (b.I, pull₁ (jacmat d.retract p) b.A) := by
  refine Prod.ext ((shadow_I hp).trans ht.I.symm) ?_
  have h := (retract_idem hp).jacmat_eq
  have hw := retract_mem hp
  rw [jacmat_comp (differentiableAt_retract hw)
    ((contDiffAt_retract' (k := 1) hp).differentiableAt one_ne_zero), jacmat_retract hw] at h
  change (shadow d H p).A = pull₁ _ b.A
  rw [shadow_A hp hh, ← h, pull₁_mul, pull₁_mul, ht.A]

lemma Plate.Sat.shadow_eq {B : Plate} {k : ℕ∞ω} {u : V 4 → Raw} (hk : 1 ≤ k)
    (hp : d.depth (sp p) < d.width)
    (h : B.Sat d k u (d.retract p)) :
    (B.problem d).shadow p =
      ((u (d.retract p)).I, pull₁ (jacmat d.retract p) (u (d.retract p)).A) :=
  Gauge.shadow_eq hp (h.tracks (retract_mem hp))
    ((h.valid.reg_H (retract_mem hp)).self_of_nhds.differentiableAt ((zero_lt_one.trans_le hk).ne'))

end

/-! ## Slots for Cartan's manufacturing step alone

These use through two jets, and input for divided curvature;
contrast the full lift which also computes divided curvature,
using third jets.
-/

abbrev Manufacturing := JetTwo (Mat 4 4) × JetTwo ℝ × Mat 4 4 × T4 4

class ManufacturingAPI : Prop where
  make_slots :
    ∃ f : Manufacturing → Raw,
      (∀ b : Manufacturing, Sliced b.1.1.1 →
        ContDiffAt ℝ ∞ f b ∧ (f b).cof = sliceCoframe b.1.1.1) ∧
      ∀ (c : Cap) (s : V 4 → Mat 4 4) (p : V 4), ContDiffAt ℝ 2 c.g p →
        ContDiffAt ℝ 2 c.Ω p → Sliced (c.g p) →
        make c (sliceCoframe ∘ c.g) s p =
          f (jetTwo c.g p, jetTwo c.Ω p, s p, c.d p)

  flatMakeVac (b : ℝ) (w p : V 4) :
    let Ω := fun q : V 4 => b + bil (eta 4) q w
    makeVac ⟨fun _ => eta 4, Ω, 0⟩ p =
      ((Ω p, w, 0), (fun i => (0, Pi.single i 1, 0, 0)), 0)

export ManufacturingAPI (make_slots flatMakeVac)

lemma tendsJet_make [ManufacturingAPI]
    {c : ι → Cap} {s : ι → V 4 → Mat 4 4} {c₀ : Cap} {p : ι → V 4} {s₀ p₀}
    (hg : TendsJet (n+2) l (fun i => (c i).g) p c₀.g p₀)
    (ho : TendsJet (n+2) l (fun i => (c i).Ω) p c₀.Ω p₀)
    (hd : TendsJet n l (fun i => (c i).d) p c₀.d p₀)
    (hs : TendsJet n l s p s₀ p₀)
    (h : ∀ᶠ i in l, ∀ᶠ q in 𝓝 (p i), Sliced ((c i).g q))
    (h₀ : ∀ᶠ q in 𝓝 p₀, Sliced (c₀.g q)) :
    TendsJet n l (fun i => make (c i) (sliceCoframe ∘ (c i).g) (s i)) p
      (make c₀ (sliceCoframe ∘ c₀.g) s₀) p₀ := by
  obtain ⟨f, hf, he⟩ := make_slots
  have H := (tendsJet_jetOne (tendsJet_jetOne hg)).prodMk
    ((tendsJet_jetOne (tendsJet_jetOne ho)).prodMk (hs.prodMk hd))
  have han : (2 : ℕ∞ω) ≤ ((n+2 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_add_left 2 n
  apply TendsJet.congr (H.post ((hf _ h₀.self_of_nhds).1.of_le (le_infOrder _)))
  · filter_upwards [h, hg.eventually_cd, ho.eventually_cd] with i hi hg ho
    filter_upwards [hi, (hg.of_le han).eventually (by decide),
      (ho.of_le han).eventually (by decide)] with q a b c
    exact (he _ _ _ b c a).symm
  · filter_upwards [h₀, (hg.cd.of_le han).eventually (by decide),
      (ho.cd.of_le han).eventually (by decide)] with q a b c
    exact (he _ _ _ b c a).symm

lemma tendsJet_makeVac [ManufacturingAPI] {c : ι → Cap} {c₀ : Cap} {p : ι → V 4} {p₀}
    (hg : TendsJet (n+2) l (fun i => (c i).g) p c₀.g p₀)
    (ho : TendsJet (n+2) l (fun i => (c i).Ω) p c₀.Ω p₀)
    (hd : TendsJet n l (fun i => (c i).d) p c₀.d p₀)
    (h : ∀ᶠ i in l, ∀ᶠ q in 𝓝 (p i), Sliced ((c i).g q))
    (h₀ : ∀ᶠ q in 𝓝 p₀, Sliced (c₀.g q)) :
    TendsJet n l (fun i => makeVac (c i)) p (makeVac c₀) p₀ :=
  tendsJet_make hg ho hd (TendsJet.fixed (c := 0)) h h₀

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge
