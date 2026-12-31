module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Good
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow

/-!
# Optical estimates

We state the estimates needed in the outward laser construction. Compare
the fixed-data normal through-ray estimates; here the experiments vary.
The estimates are external; uniformity is by testing at general
nonstandard points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Stab.Port Stab.Laser Stab.Laser.Ray Stab.Laser.Polar.Reef EAlg Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Laser.Polar (TameAt)

/-- Circle for inlet estimates (unit directions). -/
def circle : Set Pnt := {q | q ∈ Fleet.polar (15 * L) ∧ rad q.u = 1}

section

/-- In a zoom tile we have flatness to infinitesimal precision. -/
structure Fine (W : Hy Way) (i : Hy UnitID) (δ : Hy ℝ) : Prop where
  metric {X : Hy (V 4)} : Ev (‖X‖ < 1) →
    SmoothJetAt .base δ (fun Y => W.zoomG i Y - eta 4) X
  chart {z : Hy (V 4)} : Ev (‖z‖ ≤ 0.6) →
    SmoothJetAt .base δ (fun y => W.zoom i (W.chart i y) - W.turn i *ᵥ y) z
  loc {X : Hy (V 4)} : Ev (‖X‖ ≤ 0.5) →
    SmoothJetAt .base δ (fun Y => W.loc i (W.blow i Y) - (W.turn i)ᵀ *ᵥ Y) X
  stamp {t : Hy ℝ} : Ev (|t| ≤ 0.6) →
    SmoothJetAt .base δ (fun s => W.zoomTime i (W.stamp i s) - s) t
  phaseRem (p : Hy (V 4 → Reduced.Param)) {q : Hy Pnt} : Ev (q ∈ circle) →
    SmoothJetAt .base δ (W.inlet i p).c.cone.phaseRem q

end

local notation "tier" => Budget.level 1

/-- Pre-scale prices attached to a packet. -/
structure Fare (W : Hy Way) (i : Hy UnitID) : Prop where
  basis : ‖W.basis i‖ ≲[tier] 1
  basis_inv : ‖(W.basis i)⁻¹‖ ≲[tier] 1
  basis_det : (W.basis i).det ≐[tier] 1
  w : W.w i ≐[tier] 1
  ζ : W.ζ i ≐[tier] 1
  span : W.span i ≐[tier] 1
  narrow : W.w i ≺ 1
  turn : ‖W.turn i‖ ≲ 1

  zoomG {X : Hy (V 4)} : Ev (‖X‖ < 1) → TameAt .base (W.zoomG i) X
  zoomBase {X : Hy (V 4)} : Ev (‖X‖ < 1) → TameAt .base (W.zoomBase i) X
  blow {X : Hy (V 4)} : ‖X‖ ≲[tier] 1 →
    TameAt tier (fun Y => W.blow i Y - W.event i) X
  zoom {x : Hy (V 4)} : ‖x - W.event i‖ ≲[tier] 1 → TameAt tier (W.zoom i) x
  zoomTime {t : Hy ℝ} : i.age t ≲[tier] 1 → TameAt tier (W.zoomTime i) t
  chart {z : Hy (V 4)} : Ev (‖z‖ ≤ 0.6) →
    TameAt tier (fun y => W.chart i y - W.event i) z
  loc {x : Hy (V 4)} : Ev (‖W.zoom i x‖ ≤ 0.5) → TameAt tier (W.loc i) x
  stamp {s : Hy ℝ} : Ev (|s| ≤ 0.6) →
    TameAt tier (fun u => i.age (W.stamp i u)) s

  size {l : Hy Label} : ‖l‖ ≲[tier] 1 → TameAt tier (W.size i) l
  label {l : Hy Label} : Ev (l ∈ W.labels i) → ‖l‖ ≲ 1
  relabel {l : Hy Label} : ‖l‖ ≲[tier] 1 → TameAt tier (W.relabel i) l
  zoomLabel {l : Hy Label} : ‖l‖ ≲[tier] 1 → TameAt tier (W.zoomLabel i) l
  clock {l : Hy Label} : Ev (l ∈ W.labels i) →
    TameAt tier (fun s => i.age (W.clock i s)) l.1
  reach (b : Hy Bool) {l : Hy Label} {r : Hy ℝ} :
    Ev (l ∈ W.labels i) → Ev (r ∈ sleeve) →
    TameAt tier (fun p : Label × ℝ => i.age (W.reach b i p.1 p.2)) (l, r)
  start (b : Hy Bool) {l : Hy Label} : Ev (l ∈ W.labels i) →
    TameAt tier (fun l' => i.age (W.start b i l')) l
  reach_age (b : Hy Bool) {l : Hy Label} {r : Hy ℝ} :
    Ev (l ∈ W.labels i) → Ev (r ∈ sleeve) → i.age (W.reach b i l r) ≲[tier] 1
  start_age (b : Hy Bool) {l : Hy Label} : Ev (l ∈ W.labels i) → i.age (W.start b i l) ≲[tier] 1
  kick_age (b : Hy Bool) : i.age (W.kick b i) ≲[tier] 1
  covers {h : Hy ℝ} : Huge 1 h → Ev (W.Covers i h)

  harbor (a : Scale) {p : Hy (V 4 → Reduced.Param)} : Ev (W.Wet i p) →
    (∀ X : Hy (V 4), Ev (‖X‖ < 1) → TameAt .base p X) →
    1 ≲[a.slim] W.w i → (Harbor.mk (W.inlet i p) L a).Core
  density (p : Hy (V 4 → Reduced.Param)) {q : Hy Pnt} {l : Hy Label} :
    Ev (q ∈ circle) → Ev (l ∈ (W.inlet i p).labels) →
    Ev ((W.inlet i p).c.cone.launch q = l.pnt q.r) →
    TameAt .base (W.inlet i p).density (l, q.r)

structure MetFare (W : Hy Way) (b : Hy Bool) (x : Hy (V 4)) : Prop where
  met : TameAt tier (W.met b) x
  base : TameAt tier (W.base b) x
  inv : TameAt tier (fun y => (W.met b y)⁻¹) x
  vol : TameAt tier (W.vol b) x
  vol_order : W.vol b x ≐[tier] 1
  det : (W.met b x).det ≐[tier] 1
  lapse : (W.met b x)⁻¹ 0 0 ≐[tier] 1
  one : W.met b x 1 1 ≐[tier] 1

/-- Away or at definite zoom time. -/
def Far (W : Way) (b : Bool) (i : UnitID) (t : ℝ) : Prop :=
  b = i.origin → 0.001 * L ≤ |W.zoomTime i t|

/-- Lagrangian estimates through vertices too. -/
structure RayBill (W : Hy Way) (B : Budget) (b : Hy Bool) (i : Hy UnitID)
    (l : Hy Label) (t : Hy ℝ) : Prop where
  age : i.age t ≲[B] 1
  sky : TameAt B (fun p : Label × ℝ => W.sky b i p.1 p.2 - (W.event i, 0)) (l, t)
  place : TameAt B (fun p : Label × ℝ => W.place b i p.1 p.2 - W.event i) (l, t)
  space : TameAt B (fun p : Label × ℝ => sp (W.place b i p.1 p.2)) (l, t)
  map : TameAt B (fun y => W.map b i y - W.event i) (l.pack t)
  jac : TameAt B (jacmat (W.map b i)) (l.pack t)
  det : Ev (W.Far b i t) → (jacmat (W.map b i) (l.pack t)).det ≐[B] 1

/-- Away from vertices Eulerian estimates apply. -/
structure LaneBill (W : Hy Way) (B : Budget) (b : Hy Bool) (i : Hy UnitID)
    (x : Hy (V 4)) : Prop where
  age : i.age (x 0) ≲[B] 1
  label : TameAt B (W.label b) x
  phase : TameAt B (W.phase b) x
  proper : TameAt B (W.proper b) x
  k : TameAt B (W.k b) x
  null : TameAt B (W.nullVec b) x
  velocity : TameAt B (W.velocity b) x
  jac : TameAt B (fun y => jacmat (W.map b i) (W.inv b y)) x
  det : (jacmat (W.map b i) (W.inv b x)).det ≐[B] 1
  k_order : ‖W.k b x‖ ≐[B] 1
  null_order : W.nullVec b x 0 ≐[B] 1
  phase_grad : ‖grad (W.phase b) x‖ ≐[B] 1
  flux : SmoothJetAt B (Real.exp (-2 * i.age (x 0))) (W.flux b) x
  flux_order : W.flux b x ≐[B] Real.exp (-2 * i.age (x 0))
  flux_weighted : TameAt B (fun y => Real.exp (2 * i.age (y 0)) * W.flux b y) x

/-- Through-ray geometry and estimates of two types:
* Pre-scale, in the level-1 budget. Including through the reach region.
* To large ages in the sub-power budget of K.

Long estimates through `100 * H i`. Short estimates don't require the cutoff.
No smoothness assumptions on H. The echo parameters, if needed repeating,
are to be controlled by the user.

E.g., to estimate at a point in a lane, far from the vertex and within
the age bound, use `lane` to get a `LaneBill` there.
-/
structure Rig (W : Hy Way) (K : Hy ℝ) (H : Hy (UnitID → ℝ)) : Prop where
  good : Ev W.Good
  huge : Huge 1 K
  ticks : Std 1 W.ticks
  count : Std 1 ({i | W.has i ∧ i.Home W.ticks} : Set UnitID).ncard
  fare {i : Hy UnitID} : Ev (W.has i) → Fare W i
  fine : ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≺ 1 ∧ ∀ i : Hy UnitID, Ev (W.has i) → Fine W i δ
  metric (b : Hy Bool) {x : Hy (V 4)} : Ev (rad (sp x) ≤ 0.14) → MetFare W b x
  cabinet : ∃ S : Hy (Set (Mat 4 4)), Std 1 S ∧
    Ev (IsCompact S ∧ S ⊆ {G | Sliced G} ∧ ∀ b x, rad (sp x) ≤ 0.14 → W.met b x ∈ S)
  ray_short {b : Hy Bool} {i : Hy UnitID} {l : Hy Label} {t : Hy ℝ} :
    Ev (W.has i) → Ev (l ∈ W.labels i) → Ev (W.start b i l ≤ t) → i.age t ≲[tier] 1 →
    RayBill W tier b i l t
  lane_short {b : Hy Bool} {i : Hy UnitID} {l : Hy Label} {x : Hy (V 4)} :
    Ev (W.On b i l x) → Ev (W.Far b i (x 0)) → i.age (x 0) ≲[tier] 1 →
    LaneBill W tier b i x
  ray {b : Hy Bool} {i : Hy UnitID} {l : Hy Label} {t : Hy ℝ} :
    Ev (W.has i) → Ev (l ∈ W.labels i) → Ev (W.start b i l ≤ t) → Ev (i.age t ≤ 100 * H i) →
    RayBill W (.subpow 0 K) b i l t
  lane {b : Hy Bool} {i : Hy UnitID} {l : Hy Label} {x : Hy (V 4)} :
    Ev (W.On b i l x) → Ev (W.Far b i (x 0)) → Ev (i.age (x 0) ≤ 100 * H i) →
    LaneBill W (.subpow 0 K) b i x

/-! ## Convenience lemmas -/

lemma Patches.far {W : Way} (g : W.Patches) {b i l x} (h : W.On b i l x)
    (he : x ∈ W.exterior b) : W.Far b i (x 0) := by
  rintro rfl
  refine le_trans (le_trans ?_ (g.exterior_leg h he).le) ?_
  · norm_num [L]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul, Half.abs_sign, one_mul]

namespace Rig

variable {W : Hy Way} {K : Hy ℝ} {H : Hy (UnitID → ℝ)}
  (G : Rig W K H) {i : Hy UnitID} {b : Hy Bool} {l : Hy Label} {x : Hy (V 4)}

include G

lemma covers {h : Hy ℝ} (hi : Ev (W.has i)) (hh : Huge 1 h) : Ev (W.Covers i h) :=
  (G.fare hi).covers hh

lemma far (hon : Ev (W.On b i l x)) (he : Ev (x ∈ W.exterior b)) :
    Ev (W.Far b i (x 0)) := by
  filter_upwards [G.good, hon, he] with j g hon he using g.far hon he

lemma met_field (hx : Ev (x ∈ field)) (b : Hy Bool) : MetFare W b x :=
  G.metric b (hx.mono fun (h : rad (sp x) < 0.138) => h.le.trans (by norm_num))

lemma ray_pass {t : Hy ℝ} (hp : Ev (W.Pass b i l t)) (ha : Ev (i.age t ≤ 100 * H i)) :
    RayBill W (.subpow 0 K) b i l t :=
  G.ray (hp.mono Pass.has) (hp.mono Pass.small) (hp.mono fun h => h.after.le) ha

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way
