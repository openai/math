module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GaugeState
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI

/-!
# Gauge for compact sweeps

`Plate` gives a PEC gauge encoding a prescribed marking.

## Idea

Represent the marking on the wall by `z`, valued in the cylinder
(coordinates `cylMap`). We can prescribe shadow data for PEC using an
associated isometric identification `H` of tractor spaces:

* On the flat side, model the cylinder as rays on a null cone (`gem`).
  In the parallel tractor frame the cylinder is orthogonal to a fixed
  tractor `pole` and a point on it corresponds to the distinguished
  null vector `gem z`.
* Thus require `H` to carry X to a positive multiple of `gem z`.
  Pointwise conditions like this are packaged in `Nick`.
* The shadow tractor and tangential connection are H⁻¹ pole and H⁻¹ dH,
  i.e., in the flat gauge, pole and zero. So we have the shadow laws
  automatically. The shadow prescribes the temporal gauge on the wall.

In a solution, the solder form (covariant derivative of X) along the
wall is thus given, exhibiting `z` as a conformal marking. See
`PlateAPI.recover_local` for recovering a local marked Wall.
The converse construction starting with a Wall is treated separately.

## API

* `Plate.problem`: PEC Problem.
* `Plate.Valid`: regular, properly synchronized.
* `Plate.Sat`: shorthand for a raw solution, with the boundary condition.
* `PlateAPI`: shadow calculus, PEC solution relations, recovery.
* `GemAPI`: algebra tools.
* `RetractorAPI`: can restore `Nick` after perturbations.
* `RecolorAPI`: changing the gauge along threads.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cartan

open CEFE Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Nick algebra -/

/-- Null cone representation of the cylinder, in pole-perpendicular.
Slots represent (cos t, sin t, n). -/
def gem (z : V 4) : V 6 :=
  let t := z 0
  tx (Real.cos t) (tx (-Real.cos t / 2) (tx (Real.sin t) (sp z)))

def pole : V 6 := tx 1 (tx (1 / 2) 0)

/-- A second null vector pairing to 1 with gem. -/
def gemDual (z : V 4) : V 6 :=
  let t := z 0
  (2 : ℝ)⁻¹ • tx (-Real.cos t) (tx (Real.cos t / 2) (tx (-Real.sin t) (sp z)))

/-- Unit timelike vector in the increasing-time direction. -/
def gemTime (z : V 4) : V 6 := pd 0 gem z

/-- The scale of `H X` relative to `gem z`. -/
def tint (z : V 4) (H : Mat 6 6) : ℝ := pair (H *ᵥ X) (gemDual z)

/-- Algebraic constraints on the marking tag and its lift. -/
structure Nick (z : V 4) (H : Mat 6 6) : Prop where
  cyl : z ∈ range cylMap
  ortho : IsOrtho H
  pos : 0 < tint z H
  ray : H *ᵥ X = tint z H • gem z
  time : timelike (middle (adj H *ᵥ gemTime z))
  adapted : Adapted (Tcr.ofVec (adj H *ᵥ pole))

class GemAPI : Prop where
  cd_gem (k : ℕ∞ω) : ContDiff ℝ k gem
  cd_gemDual (k : ℕ∞ω) : ContDiff ℝ k gemDual
  cd_gemTime (k : ℕ∞ω) : ContDiff ℝ k gemTime

  null_gem {z : V 4} (hz : z ∈ range cylMap) : pair (gem z) (gem z) = 0
  null_gemDual {z : V 4} (hz : z ∈ range cylMap) : pair (gemDual z) (gemDual z) = 0
  pair_gem_gemDual {z : V 4} (hz : z ∈ range cylMap) :
    pair (gem z) (gemDual z) = 1

  unit_pole : pair pole pole = 1
  pair_gem_pole (z : V 4) : pair (gem z) pole = 0

  unit_gemTime (z : V 4) : pair (gemTime z) (gemTime z) = -1
  pair_gem_gemTime (z : V 4) : pair (gem z) (gemTime z) = 0

  metric_gem (z v w : V 4) :
    pair (fderiv ℝ gem z v) (fderiv ℝ gem z w) = bil (eta 4) v w
  time_gem (z v : V 4) :
    pair (fderiv ℝ gem z v) (gemTime z) = -v 0

export GemAPI (cd_gem cd_gemDual cd_gemTime null_gem null_gemDual pair_gem_gemDual
  unit_pole pair_gem_pole unit_gemTime pair_gem_gemTime metric_gem time_gem)

/-- A smooth fiberwise retraction near Nicks. -/
structure Retractor (r : V 4 × Mat 6 6 → Mat 6 6) : Prop where
  fixed {z H} : Nick z H → r (z,H) = H
  near {z H} : Nick z H → ∀ᶠ b in 𝓝 (z,H),
    ContDiffAt ℝ ∞ r b ∧ (b.1 ∈ range cylMap → Nick b.1 (r b))

def nickFix : V 4 × Mat 6 6 → Mat 6 6 := Classical.epsilon Retractor

class RetractorAPI : Prop where
  retractor : Retractor nickFix

export RetractorAPI (retractor)

/-! ## Shadow, Plate, solution -/

/-- Shadow as a function of the matrix field and its partial derivatives. -/
def shadowMap (b : Mat 6 6 × Frm (Mat 6 6)) : Shadow :=
  let h := adj b.1
  (Tcr.ofVec (h *ᵥ pole), fun i => TAlg.ofMat (h * b.2 i))

/-- Shadow field, using the projection extension. -/
def shadow (d : Drum) (H : V 4 → Mat 6 6) (p : V 4) : Shadow :=
  let h := H ∘ d.retract
  shadowMap (h p, parts h p)

/-- Agreement with shadow data. -/
structure Tracks (d : Drum) (H : V 4 → Mat 6 6) (p : V 4) (b : Raw) : Prop where
  I : b.I = (shadow d H p).I
  A : pull₁ (d.tang p) b.A = pull₁ (d.tang p) (shadow d H p).A

/-- Raw to State fields (spatial encoding). -/
def writeState (u : V 4 → Raw) (p : V 4) : State :=
  stateOf (u p).spatial

/-- Ambient regularity in a neighborhood (also when k is infinite). -/
abbrev RegNear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ∞ω) (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k f y

lemma RegNear.of_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ∞ω} {f : E → F} {x : E}
    (h : RegNear k f x) (hl : l ≤ k) : RegNear l f x :=
  h.mono fun _ hy => hy.of_le hl

/-- Prescription of the marking and gauge.

* `z` marking tag in cylindrical coordinates (on wall)
* `H` Nick over `z` (on wall)
* `a` temporal gauge field
-/
structure Plate where
  z : V 4 → V 4
  H : V 4 → Mat 6 6
  a : V 4 → TAlg

namespace Plate

variable (B : Plate)

def problem (d : Drum) : Problem where
  a := B.a
  shadow := shadow d B.H

/-- Reading off a Wall from raw fields in the given gauge. -/
def marked (u : V 4 → Raw) : Wall (flat 4) where
  h := Lor.ofSlice (fun p => (u p).metric)
  Ω p := (u p).I.Ω
  mark p := Function.invFun cylMap (B.z p)

/-- Valid gauge prescription. Usually k ≥ 2. -/
structure Valid (d : Drum) (k : ℕ∞ω) (p : V 4) : Prop where
  reg : RegNear k B.a p
  reg_z : p ∈ d.wall → RegNear k (B.z ∘ d.retract) p
  reg_H : p ∈ d.wall → RegNear k (B.H ∘ d.retract) p
  nick : p ∈ d.wall → ∀ᶠ q in 𝓝[d.wall] p, Nick (B.z q) (B.H q)
  sync : p ∈ d.wall → (shadow d B.H p).A 0 = B.a p

/-- Exact solution in raw variables. No positivity requirement. -/
structure Sat (d : Drum) (k : ℕ∞ω) (u : V 4 → Raw) (p : V 4) : Prop where
  valid : B.Valid d k p
  reg : RegNear k u p
  thread : Thread (u p).cof 0
  exact_eq : Exact u 1 p 0
  temporal : (u p).A 0 = B.a p
  tracks : p ∈ d.wall → Tracks d B.H p (u p)

variable {B} {d : Drum} {k l : ℕ∞ω} {p : V 4} {u : V 4 → Raw}

lemma Valid.of_le (h : B.Valid d k p) (hl : l ≤ k) : B.Valid d l p where
  reg := h.reg.of_le hl
  reg_z hp := (h.reg_z hp).of_le hl
  reg_H hp := (h.reg_H hp).of_le hl
  nick := h.nick
  sync := h.sync

lemma Sat.of_le (h : B.Sat d k u p) (hl : l ≤ k) : B.Sat d l u p where
  valid := h.valid.of_le hl
  reg := h.reg.of_le hl
  thread := h.thread
  exact_eq := h.exact_eq
  temporal := h.temporal
  tracks := h.tracks

end Plate

/-! ## Contract -/

class PlateAPI : Prop where
  /- Shadow calculus -/

  cd_shadowMap (k : ℕ∞ω) : ContDiff ℝ k shadowMap

  cd_shadow {d : Drum} {H : V 4 → Mat 6 6} {p : V 4} {k : ℕ∞ω}
      (hh : ContDiffAt ℝ (k+1) (H ∘ d.retract) p) :
    ContDiffAt ℝ k (shadow d H) p

  shadow_diff {d : Drum} {H : V 4 → Mat 6 6} {p : V 4}
      (hp : p ∈ d.wall)
      (ho : ∀ᶠ q in 𝓝[d.wall] p, IsOrtho (H q))
      (hh : DifferentiableAt ℝ (H ∘ d.retract) p)
      (i : Fin 4) :
    pd i (H ∘ d.retract) p = H p * ((shadow d H p).A i).mat

  tracks_iff {d : Drum} {H : V 4 → Mat 6 6} {p : V 4}
      (hp : p ∈ d.wall)
      (ho : ∀ᶠ q in 𝓝[d.wall] p, IsOrtho (H q))
      (hh : DifferentiableAt ℝ (H ∘ d.retract) p)
      (b : Raw) :
    Tracks d H p b ↔
      H p *ᵥ b.I.vec = pole ∧
      ∀ v : V 4, d.conormal p ⬝ᵥ v = 0 →
        fderiv ℝ (H ∘ d.retract) p v = H p * evalOne b.conn v

  valid_problem {B : Plate} {d : Drum} {p : V 4} {k : ℕ∞ω}
      (hk : 2 ≤ k) (h : B.Valid d k p) :
    (B.problem d).Valid d p

  tag_marked {B : Plate} {d : Drum} {p : V 4} {k : ℕ∞ω}
      (h : B.Valid d k p) (hp : p ∈ d.wall) (u : V 4 → Raw) :
    cylMap ((B.marked u).mark p) = B.z p

  /-- Relation between two Nick lifts of the same tag value. -/
  nick_gauge {z : V 4} {H K : Mat 6 6} (h : Nick z H) (h' : Nick z K) :
    IsGauge (adj K * H) ∧ factor (adj K * H) = tint z K / tint z H

  /-- The induced wall metric in terms of the marking and tint. -/
  tracks_metric {B : Plate} {d : Drum} {p : V 4} {b : Raw}
      (h : B.Valid d 1 p)
      (hp : p ∈ d.wall)
      (hb : Tracks d B.H p b)
      {v w : V 4} (hv : d.conormal p ⬝ᵥ v = 0) (hw : d.conormal p ⬝ᵥ w = 0) :
    let D := fderiv ℝ (B.z ∘ d.retract) p
    bil b.metric v w = tint (B.z p) (B.H p) ^ 2 * bil (eta 4) (D v) (D w)

  /- PEC to Raw -/

  tracks_of_sol {B : Plate} {d : Drum} {p : V 4} {w : V 4 → State}
      (hp : p ∈ d.wall)
      (h : (B.problem d).Sol d w p) :
    Tracks d B.H p ((B.problem d).raw w p)

  sat_of_full {B : Plate} {d : Drum} {p : V 4} {k : ℕ∞ω} {w : V 4 → State}
      (hv : B.Valid d k p)
      (hw : RegNear k w p)
      (h : (B.problem d).Sol d w p)
      (hf : (B.problem d).Full w 1 p) :
    B.Sat d k ((B.problem d).raw w) p

  /- Raw to PEC -/

  reg_writeState {u : V 4 → Raw} {p : V 4} {k : ℕ∞ω}
      (hu : RegNear k u p)
      (ht : TimeFrame (u p).cof) :
    RegNear k (writeState u) p

  raw_writeState {B : Plate} {d : Drum} {p : V 4} {k : ℕ∞ω} {u : V 4 → Raw}
      (h : B.Sat d k u p) :
    (B.problem d).raw (writeState u) p = u p

  sol_writeState {B : Plate} {d : Drum} {p : V 4} {k : ℕ∞ω} {u : V 4 → Raw}
      (hk : 2 ≤ k) (hp : p ∈ d.tube)
      (h : ∀ᶠ q in 𝓝[d.tube] p, B.Sat d k u q) :
    (B.problem d).Sol d (writeState u) p ∧ (B.problem d).Full (writeState u) 1 p

  /- Raw to Wall -/

  zero_on_wall {B : Plate} {d : Drum} {p : V 4} {k : ℕ∞ω} {u : V 4 → Raw}
      (h : B.Sat d k u p) (hp : p ∈ d.wall) :
    (u p).I.Ω = 0

  /-- Recover a local marked solution. -/
  recover_local {B : Plate} {d : Drum} {U : Set (V 4)} {k : ℕ∞ω} {u : V 4 → Raw}
      (low : 3 ≤ k) (high : k ≤ ∞) (hU : RelOpen U d.tube)
      (h : ∀ p ∈ U, B.Sat d k u p)
      (hpos : ∀ p ∈ interior U, 0 < (u p).I.Ω) :
    (B.marked u).Local k U

export PlateAPI (cd_shadowMap cd_shadow shadow_diff tracks_iff valid_problem tag_marked
  nick_gauge tracks_metric
  tracks_of_sol sat_of_full reg_writeState raw_writeState sol_writeState zero_on_wall
  recover_local)

/-! ## Recoloring

Changing gauge by shooting vertical threads. Near a bottom
point, this is possible if the new tag and Nick agree with
the old along the edge: on the wall the ODE then just realizes
the desired change of wall data.

Among other things, this allows transferring corner
compatibility for PEC, *without* computing any high jets.
-/

/-- ODE along coordinate verticals, with destination temporal gauge a.
The coordinate map y goes back to the source solution u; G goes forward. -/
def ThreadODE (u : V 4 → Raw) (a : V 4 → TAlg) (y : V 4 → V 4)
    (G : V 4 → Mat 6 6) (p : V 4) : Prop :=
  (pd 0 y p, pd 0 G p) = cartanField (u (y p)).conn (a p).mat (G p)

/-- Wall relation for a coordinate/gauge change. -/
structure ThreadWall (d : Drum) (B B' : Plate) (y : V 4 → V 4)
    (G : V 4 → Mat 6 6) (p : V 4) : Prop where
  maps : y p ∈ d.wall
  tag : B'.z p = B.z (y p)
  nick : B'.H p * G p = B.H (y p)

class RecolorAPI : Prop where
  /-- Recolor a solution at a bottom point, keeping its spatial data. -/
  recolor {d : Drum} {k : ℕ∞ω} {U : Set (V 4)} {x : V 3}
      {u : V 4 → Raw} {B B' : Plate}
      (low : 3 ≤ k) (high : k ≤ ∞)
      (hU : RelOpen U d.tube) (hx : tx 0 x ∈ U)
      (h : ∀ p ∈ U, B.Sat d (k + 4) u p)
      (hpos : ∀ p ∈ interior U, 0 < (u p).I.Ω)
      (hv : ∀ᶠ p in 𝓝[d.tube] (tx 0 x), B'.Valid d (k + 4) p)
      (ht : Thread ((writeState u (tx 0 x)).cof (B'.a (tx 0 x))) 0)
      (hedge : ∀ᶠ w in 𝓝[d.rim] x,
        B'.z (tx 0 w) = B.z (tx 0 w) ∧ B'.H (tx 0 w) = B.H (tx 0 w)) :
    ∃ D u' y, RelOpen D d.tube ∧ tx 0 x ∈ D ∧ D ⊆ U ∧
      (∀ p ∈ D, B'.Sat d k u' p) ∧
      (∀ p ∈ interior D, 0 < (u' p).I.Ω) ∧
      (B'.marked u').Emb (B.marked u) k D U y ∧
      ∀ w, tx 0 w ∈ D →
        y (tx 0 w) = tx 0 w ∧ (u' (tx 0 w)).spatial = (u (tx 0 w)).spatial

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

export RecolorAPI (recolor recolorWall recolorAt)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge
