module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Shelf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Chill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RGeometryGlideGlacierKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Quay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Glider connector: elementary geometry

Here we reason at a single station. We collect some background
estimates and the elementary consequences on angles, clearances,
mouths, etc. Includes the halo version of apertures; in particular
we can read the test just from which leg and how deep in it.

Arithmetic with a number of different scales in these arguments
is aided by `chill`; also see `chill!` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Stage Silo

open ZoomCalc.Cart (size)

variable [Request] [Design] [Block]

/-- Scales and background estimates on a single dial. -/
structure Spray [Zoom] (h : Hall K) (w : D.Dial K) : Prop where
  frost : Chill h.d (Chill.flakes w)
  rg : ∃ u, h.ann.Regular u
  orient : h.ann.orient = -1
  coarse : h.ann.Coarse (1 / h.d ^ s 600)
  kin : h.ann.Kinematics h.d
  vel {q} : q ∈ h.ann.band → size (h.ann.vel q) ≤ 1 / h.d ^ s 600
  short : h.ann.len ≤ h.h
  region {x} : h.level x ≤ 2 * h.d ^ s 603 →
    |h.R x - 0.005| ≤ 1e-14 ∧ |x 3| ≤ 0.1 ∧ h.off x ≤ -1

class Chock [Forecast] [Aperture] [Vista] [Bell] [Rider] : Prop where
  event [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {i b w} :
    p.OK → Event p i b w → Spray b.hall b.slip.dial
  calm [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {i b w} :
    p.OK → Event p i b w → ∀ v x, |b.hall.level x| ≤ 10000 * b.slip.dial.Hdiam →
      b.nom v x = b.hall.ann.gCart x
  regular [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → p.hall.ann.Regular (Calendar.dw * annWidth .main)

end
end

public meta section

open Lean

def Chill.spring : KSolve.Config where
  unfold n := #[``gap,``tip,``depth,``View.clear,``tax,``toll,``D.Dial.edge].contains n

/-- Like `chill`, also unfolds gap, tip, depth, clear,
tax, toll and edge. Optional ksize plugin: `chill! +size ok [..]`. -/
scoped syntax &"chill! " ("+" &"size " )? term:max " [" term,* "]"
  (" with " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| chill! $[+%$sz size]? $v [$hs,*] $[with [$as,*]]?) =>
    let cfg := if sz.isSome then { Chill.spring with extra := KSize.extra } else Chill.spring
    Chill.eval `chill! cfg v hs.getElems (as.map (·.getElems) |>.getD #[])

end

public section
noncomputable section
open scoped KSolve

open ZoomCalc T.Glide
open ZoomCalc.Cart (size)

/-- Angle motion with some room at the hinge. -/
theorem sweep [Zoom] {g d s t k : K} (hb : |k| ≤ 2) (hg : 0 ≤ d) (hd : 2*d ≤ g)
    (hs : (s ≤ t ∧ -d ≤ s) ∨ (t ≤ s ∧ s ≤ d)) (z : K) :
    min (z+k*t) (z-g) ≤ z+k*s ∧ z+k*s ≤ max (z+k*t) (z+g) := by
  suffices h : ∃ u, |u| ≤ d ∧ ((u ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ u)) by
    obtain ⟨u,b,o⟩ := h
    have bu : -(2*d) ≤ k*u ∧ k*u ≤ 2*d := by
      exact abs_le.mp ((abs_mul _ _).trans_le
        (mul_le_mul hb b (abs_nonneg _) (by norm_num)))
    have e : (k*u ≤ k*s ∧ k*s ≤ k*t) ∨ (k*t ≤ k*s ∧ k*s ≤ k*u) := by
      ksolve [o,le_total 0 k]
    ksolve [bu,e,hd]
  rcases hs with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨-d, by rw [abs_neg,abs_of_nonneg hg], .inl ⟨b,a⟩⟩
  · exact ⟨d, by rw [abs_of_nonneg hg], .inr ⟨a,b⟩⟩

namespace Spray
open scoped Chill
variable [Request] [Design] [Block] [Zoom] {h : Hall K} {w : D.Dial K} (r : Spray h w)
include r

theorem span {v} (hv : View.Good h v) : v.Span h :=
  ⟨hv.1, by chill! r.frost [hv.2]⟩

theorem band {q : K4} (hq : |q 2| ≤ 2 * tip h) : q ∈ h.ann.pocketBand :=
  r.kin.at_band (by chill! r.frost [hq])

theorem admit {v : View} (hv : |v.x| ≤ 2 * tip h) {j} :
    w.Admit h.ann j (v.cart h.ann) ↔ w.Ap h.ann j v.Y := by
  obtain ⟨_, rg⟩ := r.rg
  exact D.Dial.admit_pocket rg (r.band hv)

theorem a : h.d ^ s 600 ≤ h.ann.a ∧ h.ann.a ≤ 1 := by
  obtain ⟨_,rg⟩ := r.rg
  exact ⟨by chill r.frost [r.coarse.a.1],rg.a_le⟩

theorem door : h.d ^ s 601 ≤ h.ann.a * h.ann.door := by
  chill r.frost [r.a.1,r.coarse.door.1]

theorem quiet {x} (hx : |x| ≤ h.d ^ s 602) : h.ann.Quiet (h.ann.atDepth x) := by
  unfold Spine.Quiet Ann.atDepth
  obtain ⟨_,rg⟩ := r.rg
  have : |x / h.ann.a| ≤ h.d ^ s 601 := by chill r.frost [hx,r.a.1]
  chill r.frost [this,rg.pdag,r.coarse.quiet.1]

theorem near {x} (hx : |x| ≤ 2 * tip h) : h.ann.Near (h.ann.atDepth x) := by
  obtain ⟨_,rg⟩ := r.rg
  exact rg.quiet_near (r.quiet (by chill! r.frost [hx]))

theorem edge_hi (j : K) (hj : -1000 ≤ j) :
    w.edge h.ann j ≤ 0.6 * (h.ann.a * h.ann.door) := by
  chill! r.frost [hj,r.door]

theorem edge_lo (j : K) (hj : j ≤ 1000) :
    h.d ^ s 602 ≤ w.edge h.ann j := by
  chill! r.frost [hj,r.door]

theorem gap_room (x : K) :
    gap h ≤ gapAt h w x ∧ gapAt h w x ≤ w.edge h.ann 435 := by
  have he : gap h ≤ w.edge h.ann 435 := by
    exact le_trans (by chill! r.frost []) (r.edge_lo _ (by norm_num))
  let u := 20 * (x / w.Hdiam - 0.25)
  unfold gapAt
  dsimp only
  ksolve [he, K.smoothTransition.nonneg u, K.smoothTransition.le_one u]

theorem gap_small {x : K} (hx : x ≤ 0.25 * w.Hdiam) :
    gapAt h w x = w.edge h.ann 435 := by
  rw [gapAt, K.smoothTransition.zero_of_nonpos (by chill r.frost [hx])]
  rw [zero_mul,zero_add,sub_zero,one_mul]

theorem gap_big {x : K} (hx : 0.30 * w.Hdiam ≤ x) :
    gapAt h w x = gap h := by
  rw [gapAt, K.smoothTransition.one_of_one_le (by chill r.frost [hx])]
  rw [one_mul,sub_self,zero_mul,add_zero]

theorem envelope {v : View} {k} (hv : Viewer.Envelope h w k v) :
    0.9959 * w.a ≤ v.x ∧ v.x ≤ tip h := by
  chill! r.frost [hv.depth]

/-! ## Legs and mouths -/

open Gulf

theorem quarter : Quay.Quarter h.ann := by
  obtain ⟨_,rg⟩ := r.rg
  exact Quay.quarter rg

variable {v : View}

theorem to_hinge (hv : 0 ≤ v.margin h.ann) :
    |v.Y - h.ann.a * v.leg.hinge| ≤ 2 * h.ann.a := by
  obtain ⟨hl,hr⟩ := r.quarter.offset v.leg
  unfold View.margin at hv
  ksolve [hv,r.quarter.scale,hl,hr,Quay.pi_bounds]

theorem to_mouth (v : View) (i) {t} (ht : Turn t) :
    v.margin h.ann ≤ |v.Y - h.ann.a * (h.ann.center i + t)| := by
  unfold View.margin
  ksolve [r.quarter.center_clearY v.leg i ht,
    mul_pos r.quarter.scale r.quarter.door]

-- Uses no quantitative bounds, but include Spray for uniform API.

set_option linter.unusedSectionVars false in
theorem nearest (hv : 0 ≤ v.margin h.ann) :
    ∃ i t, Turn t ∧ |v.Y - h.ann.a * (h.ann.center i + t)| = v.margin h.ann := by
  unfold View.margin at *
  rcases le_total (v.Y - _) (_ - v.Y) with g | g
  · obtain ⟨i,t,ht,e⟩ := Quay.mouth_lo h.ann v.leg
    refine ⟨i,t,ht,?_⟩
    rw [← e,min_eq_left g]
    exact abs_of_nonneg (le_min_iff.mp hv).1
  · obtain ⟨i,t,ht,e⟩ := Quay.mouth_hi' h.ann v.leg
    refine ⟨i,t,ht,?_⟩
    rw [← e,min_eq_right g, abs_sub_comm]
    exact abs_of_nonneg (le_min_iff.mp hv).2

theorem ap_iff (hv : 0 ≤ v.margin h.ann) {j} :
    w.Ap h.ann j v.Y ↔
    ∀ e : ℝ, 0 < e → v.margin h.ann ≤ w.edge h.ann j + K.real e * w.Δ := by
  constructor
  · rintro (g|⟨i,t,ht,b⟩)
    · exact False.elim (by ksolve [g,r.orient])
    · exact fun e he => (r.to_mouth _ i ht).trans (b e he)
  · intro g
    obtain ⟨i,t,ht,d⟩ := r.nearest hv
    exact .inr ⟨i,t,ht,fun e he => d.le.trans (g e he)⟩

theorem ap_of_le (hv : 0 ≤ v.margin h.ann) {j}
    (g : v.margin h.ann ≤ w.edge h.ann j) :
    w.Ap h.ann j v.Y := by
  apply (r.ap_iff hv).mpr
  intro e he
  have : 0 < K.real e := (map_zero K.real).symm.trans_lt (K.real_strictMono he)
  exact g.trans (le_add_of_nonneg_right (mul_nonneg this.le (by chill r.frost [])))

theorem le_of_ap (hv : 0 ≤ v.margin h.ann) {j} (g : w.Ap h.ann j v.Y) :
    v.margin h.ann ≤ w.edge h.ann j + (1 / 2) * w.Δ := by
  have := (r.ap_iff hv).mp g (1/2) (by norm_num)
  rwa [map_div₀,map_one,map_ofNat] at this

theorem not_ap (hv : 0 ≤ v.margin h.ann)
    (hx : v.x ≤ 0.25 * w.Hdiam) (hc : -9 ≤ v.clear h w) {j} (hj : 445 ≤ j) :
    ¬w.Ap h.ann j v.Y := by
  intro hg
  unfold View.clear at hc
  rw [r.gap_small hx] at hc
  chill! r.frost [hc,r.le_of_ap hv hg,hj]

theorem margin_aft {y} (hy : y ∈ v.aft h) :
    min (v.margin h.ann) (h.ann.a * h.ann.door) ≤ (v.bend h.ann y).margin h.ann := by
  obtain ⟨yl,yr⟩ := hy
  have : gap h < h.ann.a * h.ann.door := by chill! r.frost [r.door]
  change min (min (v.Y - _) (_ - v.Y)) _ ≤ min (y - _ * v.leg.lo _) (_ * v.leg.hi _ - y)
  ksolve [this,yl,yr,r.quarter.hinge_clearY v.leg,
    mul_pos r.quarter.scale r.quarter.door]

theorem good_aft (hv : v.Good h) {y} (hy : y ∈ v.aft h) :
    (v.bend h.ann y).Good h :=
  ⟨hv.1,(le_min hv.2 (by chill! r.frost [r.door])).trans (r.margin_aft hy)⟩

theorem span_aft (hv : v.Span h) {y} (hy : y ∈ v.aft h) :
    (v.bend h.ann y).Span h :=
  ⟨hv.1,(lt_min hv.2 (mul_pos r.quarter.scale r.quarter.door)).trans_le (r.margin_aft hy)⟩

theorem swing (hv : v.Span h) {y} (hy : y ∈ v.aft h) : |y - v.Y| ≤ 4 * h.ann.a := by
  have he : |y - h.ann.a * v.leg.hinge| ≤ 2 * h.ann.a :=
    r.to_hinge (r.span_aft hv hy).2.le
  ksolve [he,r.to_hinge hv.2.le]

theorem ap_aft (hv : v.Span h) {y} (hy : y ∈ v.aft h) {j} (hj : -1000 ≤ j)
    (hna : ¬w.Ap h.ann j v.Y) : ¬w.Ap h.ann j y := by
  intro g
  have hy' := (r.span_aft hv hy).2.le
  have m : v.margin h.ann ≤ (v.bend h.ann y).margin h.ann := by
    rcases min_le_iff.mp (r.margin_aft hy) with m | b
    · exact m
    exfalso
    chill r.frost [b,r.door,r.edge_hi j hj,r.le_of_ap hy' g]
  apply hna
  exact (r.ap_iff hv.2.le).mpr (fun e he => m.trans ((r.ap_iff hy').mp g e he))

end Spray
end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
