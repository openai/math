module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GeoScallopsVisor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Compass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Weave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomHelpers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Dawn

/-!
# Waste routes

Here we develop the waste route geometry. This is prior to
populating lanes with actual pieces of pencils.

* Voyage (trail and clearance methods)
* Pooling safe regions (interface to Canals)
* Backdrop common to dawn and renewal
* Reef (renewal regions, corners and chart tools)
* Lantern (dawn aperture descent and opening the relay)

## Voyage

Kit for the stationary waste-basins construction (ADS rell).
We discharge into a reservoir via trails to the equator,
after clearance has been found.

* `Voyage.home` means there's such a trail from here, with a cost bound.
* `launch`: taking an initial step in a cone establishes clearance
  and starts such a trail.

`openSea` and `shore` are the safe region with and without slack;
`port` reserves the endpoint region if needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped D.Geo.Shore KSolve

section

open Ultra ZoomCalc Canals Set

variable [Zoom]

structure Voyage where
  h : K
  ρ : K
  m : K
  openSea : Set (KV 4)
  shore : Set (KV 4)
  port : Set (KV 4)
  small : h ∈ Ioc 0 1
  radius : ρ ∈ Ioc 0 1
  buffer : m ≤ ρ^2

namespace Voyage

variable (v : Voyage)

def clear (x : KV 4) : Prop := cube x v.m ⊆ v.openSea

def home (x : KV 4) (cost : ℝ) : Prop :=
  ∃ z : KV 4, z 3 = 0 ∧ cube z v.m ⊆ v.port ∧ Trail v.h v.clear x z cost

def launch (x : KV 4) : Prop :=
  ∃ d : KV 4, Cart.size d ≤ v.ρ ∧
    (∀ y ∈ v.shore, Cart.size (y-x) ≤ v.ρ → ∀ t ∈ Ioc (0:K) 1,
      cube (y + t • d) (t*v.ρ^2) ⊆ v.openSea) ∧
    v.home (x+d) (10^8)

variable {v} {x y : KV 4} {C D : ℝ}

theorem home.raise (p : v.home x C) (h : C ≤ D) : v.home x D :=
  let ⟨z, e, b, t⟩ := p
  ⟨z, e, b, t.raise h⟩

theorem head (t : Trail v.h v.clear x y C) (p : v.home y D) : v.home x (C+D) :=
  let ⟨z, e, b, tail⟩ := p
  ⟨z, e, b, t.trans tail⟩

private theorem start (t : Trail v.h v.clear x y C) : v.clear x := by
  induction t with
  | single g =>
    obtain ⟨_, _, rfl, _, m, _⟩ := g
    exact m ⟨le_rfl, zero_le_one⟩
  | trans _ _ ih => exact ih

theorem home.clear (p : v.home x C) : v.clear x :=
  let ⟨_, _, _, t⟩ := p
  start t

theorem home_by_ferry [StairTheory] {mark dest : Set (KV 4)}
    (g : Ferry v.h mark dest x)
    (safe : ∀ z ∈ mark, v.clear z)
    (finish : ∀ z ∈ dest, v.home z C) :
    v.home x (1e5 + C) := by
  rcases g with d | ⟨_, _, _, _, _, cru, s, t, rfl, d, path⟩
  · exact (finish _ d).raise (le_add_of_nonneg_left (by norm_num))
  · exact head (cru.trail v.small (uIcc_subset_Icc s t) (fun _ h =>
      (path _ h).elim (safe _) (fun e => (finish _ e).clear))) (finish _ d)

/-- Transit through ranks. At each level, reach the lower set on
one cleared lane. -/
theorem descend [StairTheory] (d : Course) (same : d.h = v.h)
    {n : ℕ} (small : n ≤ 10)
    (base : ∀ z ∈ d.dock, v.home z 1e5)
    (safe : ∀ i < n, ∀ z ∈ d.zone i, v.clear z)
    (p : x ∈ d.before n) :
    v.home x (10^8) := by
  have aux i (hi : i ≤ n) : ∀ z ∈ d.before i, v.home z (((i:ℝ)+1)*1e5) := by
    induction i with
    | zero => rw [Course.before_zero, Nat.cast_zero, zero_add, one_mul]; exact base
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm _ (1e5:ℝ)]
      intro z hz
      rw [Course.before_succ, d.reach_iff, same] at hz
      exact home_by_ferry hz (safe i hi) (ih (Nat.le_of_succ_le hi))
  have h : (n:ℝ) ≤ 10 := by exact_mod_cast small
  exact (aux n le_rfl x p).raise (by linarith only [h])

variable {θ : K} {S B : Hy (Set (V 4))}

theorem home.route (p : v.home x C) (hm : v.m = K.sqrt θ)
    (u : v.openSea ⊆ kernel S) (w : v.port ⊆ kernel B) :
    RouteOK v.h θ S B x := by
  unfold RouteOK; rw [← hm]
  obtain ⟨z, e, b, t⟩ := p
  exact ⟨z, e, b.trans w, C, t.mono (fun _ hx _ hy => u (hx hy))⟩

theorem cone (hm : v.m = K.sqrt θ) (r : v.ρ = K.sqrt (K.sqrt v.m))
    (u : v.openSea ⊆ hull S) (w : hull S ⊆ v.shore) (a : v.port ⊆ kernel B)
    (p : ∀ x ∈ v.shore, v.launch x) :
    Canals.Cone v.h θ S B := by
  intro x hx
  obtain ⟨d, size, tip, z, e, b, t⟩ := p x (w hx)
  unfold ConeAt
  rw [← hm, ← r]
  exact ⟨d, size, fun y hy g s hs => (tip y (w hy) g s hs).trans u,
    z, e, b.trans a, _, le_rfl, t.mono (fun _ hx _ hy => u (hx hy))⟩

/-! ## Stars -/

theorem sqrt_small {h : K} (p : h ∈ Icc 0 1) :
    K.sqrt h ≤ 1 ∧ h ≤ K.sqrt h := by
  have h1 : K.sqrt h ≤ 1 :=
    le_of_sq_le_sq (by rw [K.sq_sqrt p.1, one_pow]; exact p.2) zero_le_one
  exact ⟨h1, calc
    h = _ := (K.sq_sqrt p.1).symm
    _ ≤ K.sqrt h := pow_le_of_le_one (K.sqrt_nonneg _) h1 (by decide)⟩

variable [GenericAPI.SizeTheory]

theorem size_leg (x y z : KV 4) :
    Cart.size (z-x) ≤ Cart.size (z-y) + Cart.size (y-x) := by
  simpa only [sub_add_sub_cancel] using Cart.size_add_le (z-y) (y-x)

theorem size_flip (x y : KV 4) :
    Cart.size (x-y) = Cart.size (y-x) :=
  (congrArg Cart.size (neg_sub y x)).symm.trans (Cart.size_neg _)

theorem center {δ : K} (h : 0 ≤ δ) (x : KV 4) :
    Cart.size (x-x) ≤ δ := by rw [sub_self, Cart.size_zero]; exact h

theorem scaled {t : K} (p : t ∈ Icc 0 1) (x : KV 4) :
    Cart.size (t • x) ≤ Cart.size x := by
  rw [Cart.size_smul, abs_of_nonneg p.1]
  exact mul_le_of_le_one_left (Cart.size_nonneg _) p.2

variable [StairTheory]

omit [GenericAPI.SizeTheory] in
private theorem beach (d : Cart.size (y-x) ≤ K.sqrt v.h)
    (eq : y 3 = 0) (land : cube y v.m ⊆ v.port)
    (path : ∀ t ∈ Icc (0:K) 1, v.clear (x + t • (y-x))) :
    v.home x 1 := by
  refine ⟨y, eq, land, trail_short v.small zero_lt_one ?_ path⟩
  rw [map_one, one_mul]
  exact d.trans (sqrt_small ⟨K.sqrt_nonneg _,
    (sqrt_small ⟨v.small.1.le, v.small.2⟩).1⟩).2

variable {ζ : K} {S U Cup : Set (KV 4)}

theorem home_star (e : Excellent ζ (K.sqrt v.h) S U Cup) (ζ0 : 0 ≤ ζ) (mζ : v.m ≤ ζ)
    (water : U ⊆ v.clear) (land : Cup ⊆ v.port) (hx : x ∈ S) (init : v.clear x) :
    v.home x 1 := by
  obtain ⟨y, star⟩ := e x hx
  refine beach star.size star.equ (fun _ q => land (star.heart (q.trans mζ))) ?_
  intro t ht
  rcases ht.1.eq_or_lt with eq|pos
  · rw [← eq, zero_smul, add_zero]
    exact init
  · exact water (star.tip x hx (center ζ0 _) t ⟨pos, ht.2⟩
      (center (mul_nonneg pos.le ζ0) _))

theorem launch_star (e : Excellent ζ (K.sqrt v.h) S U Cup) (big : v.ρ ≤ ζ)
    (water : U ⊆ v.openSea) (land : Cup ⊆ v.port)
    (hx : x ∈ S) (main : v.shore ∩ cube x v.ρ ⊆ S) :
    v.launch x := by
  obtain ⟨y, star⟩ := e x hx
  have ρ0 := v.radius.1
  have ρ1 := v.radius.2
  have mr := v.buffer.trans (pow_le_of_le_one ρ0.le ρ1 (by decide))
  have ζ0 := ρ0.le.trans big
  refine ⟨v.ρ • (y-x), ?_, ?_, ?_⟩
  · rw [Cart.size_smul, abs_of_pos ρ0]
    exact mul_le_of_le_one_right ρ0.le
      (star.size.trans (sqrt_small ⟨v.small.1.le, v.small.2⟩).1)
  · intro z hz d t ht
    rw [smul_smul]
    have p := mul_pos ht.1 ρ0
    refine fun _ h => water (star.tip z (main ⟨hz, d⟩) (d.trans big)
      (t*v.ρ) ⟨p, (mul_le_of_le_one_right ht.1.le ρ1).trans ht.2⟩ (h.trans ?_))
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left big p.le
  · have eq : y - (x + v.ρ • (y-x)) = (1-v.ρ) • (y-x) := by
      rw [sub_smul, one_smul, ← sub_sub]
    have p := sub_nonneg.mpr ρ1
    refine (beach ?_ star.equ
      (fun _ h => land (star.heart (h.trans (mr.trans big)))) ?_).raise (by norm_num)
    · rw [eq]
      exact (scaled ⟨p, sub_le_self 1 ρ0.le⟩ _).trans star.size
    · intro t ht
      rw [eq, smul_smul, add_assoc, ← add_smul]
      let w := v.ρ + t*(1-v.ρ)
      have wp : v.ρ ≤ w := le_add_of_nonneg_right (mul_nonneg ht.1 p)
      have w1 : w ≤ 1 := (add_le_add le_rfl
        (mul_le_of_le_one_left p ht.2)).trans_eq (add_sub_cancel _ _)
      have mw : v.m ≤ w * ζ := v.buffer.trans (by
        rw [sq]; exact mul_le_mul wp big ρ0.le (ρ0.le.trans wp))
      exact fun _ h => water (star.tip x hx (center ζ0 _) w
        ⟨ρ0.trans_le wp, w1⟩ (h.trans mw))

/-! ## The corners

We will often travel in a particular active region. It has
a local defining function, positive on the good side, giving
a way home once we reach a certain level. A direction improving
the active defining function serves for navigation (`works`).

When regions meet, to launch it would suffice to find one such direction
working for *all* active constraints in a neighborhood.
Fortunately we only need this near the bad set, where we have
good control of the corners. In general it's enough to have *some*
direction for reaching a navigable point.
-/

omit [StairTheory]

section
omit [GenericAPI.SizeTheory]

theorem sq_radius : v.ρ ^ 2 ≤ v.ρ :=
  pow_le_of_le_one v.radius.1.le v.radius.2 (by decide)

def entry (v : Voyage) (x : KV 4) :=
  ∃ d : KV 4, Cart.size d ≤ v.ρ ∧ v.home (x+d) (10^8)

structure Works (v : Voyage) (x d : KV 4) : Prop where
  size : Cart.size d ≤ v.ρ
  home : v.home (x+d) (10^8)
  tip (t : K) : t ∈ Ioc (0:K) 1 → cube (x+t • d) (t*v.ρ^2) ⊆ v.openSea

theorem Works.entry {d : KV 4} (g : Works v x d) : v.entry x :=
  ⟨_, g.size, g.home⟩

end

theorem home.entry (p : v.home x (10^8)) : v.entry x :=
  ⟨0, (Cart.size_zero).trans_le v.radius.1.le, (add_zero x).symm ▸ p⟩

theorem near_cube {d : KV 4} (p : Cart.size d ≤ v.ρ)
    {t : K} (pt : t ∈ Ioc (0:K) 1) :
    cube (x+t • d) (t*v.ρ^2) ⊆ cube x (2*v.ρ) := by
  rw [two_mul]
  have step : Cart.size ((x+t • d)-x) ≤ v.ρ := by
    rw [add_sub_cancel_left]
    exact (scaled ⟨pt.1.le, pt.2⟩ d).trans p
  have radius := (mul_le_of_le_one_left (sq_nonneg _) pt.2).trans v.sq_radius
  exact fun z g => (size_leg _ _ _).trans (add_le_add (g.trans radius) step)

theorem interior_launch (p : v.entry x) (h : cube x (3*v.ρ) ⊆ v.openSea) :
    v.launch x := by
  obtain ⟨d, small, nav⟩ := p
  refine ⟨d, small, fun y _ near t t1 z g => h ?_, nav⟩
  rw [show (3:K) = 2+1 by norm_num, add_mul, one_mul]
  exact (size_leg _ y _).trans (add_le_add (near_cube small t1 g) near)

theorem corner (hx : x ∈ v.shore) (p : v.entry x)
    (common : ∀ z ∈ cube x (3*v.ρ), z ∉ v.openSea →
      ∃ d, ∀ y ∈ v.shore, y ∈ cube x v.ρ → Works v y d) :
    v.launch x := by
  by_cases h : cube x (3*v.ρ) ⊆ v.openSea
  · exact interior_launch p h
  obtain ⟨z, near, bad⟩ := not_subset.mp h
  obtain ⟨d, works⟩ := common z near bad
  have go := works x hx (center v.radius.1.le _)
  exact ⟨d, go.size, fun y u n => (works y u n).tip, go.home⟩

theorem throttle {d : KV 4} (short : Cart.size d ≤ v.ρ)
    {f : KV 4 → K} {L speed : K} (Lpos : 0 ≤ L)
    (win : L * v.ρ^2 < speed)
    (lip : ∀ y ∈ cube x (2*v.ρ), ∀ z ∈ cube x (2*v.ρ),
      f y ≤ f z + L * Cart.size (z-y))
    (slope : ∀ t ∈ Ioc (0:K) 1, f x + t * speed ≤ f (x+t • d))
    (active : 0 ≤ f x)
    (valid : ∀ z ∈ cube x (2*v.ρ), 0 < f z → z ∈ v.openSea)
    (deep : speed ≤ f (x+d) → v.home (x+d) (10^8)) :
    Works v x d := by
  have reach t ht := (le_add_of_nonneg_left active).trans (slope t ht)
  have endpt := reach 1 ⟨zero_lt_one, le_rfl⟩
  rw [one_mul, one_smul] at endpt
  refine ⟨short, deep endpt, fun t ht z g => ?_⟩
  have close := near_cube (x := x) short ht
  apply valid _ (close g)
  have b := (reach _ ht).trans (lip _ (close (center (mul_nonneg ht.1.le (sq_nonneg _)) _))
    _ (close g))
  refine pos_of_lt_add_left (lt_of_lt_of_le ?_ b)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left g Lpos)
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left win ht.1

end Voyage

namespace Voyage

/-! ## A radial channel -/

open AxK Compass

/-- Simple radial region in the open sea, between a graph and
an outer radius. We don't require the graph to depend only on direction. -/
structure Channel (v : Voyage) (lo : KV 4 → K) (hi : K) : Prop where
  tiny : v.ρ ≤ 0.0001
  cool : v.h ≤ 0.0001
  lower (x : KV 4) : lo x ∈ Icc 2 3.1
  upper : hi ∈ Icc 3.31 4
  lip (x y : KV 4) : |lo x - lo y| ≤ 0.01 * Cart.size (x-y)
  enter {x} : lo x < srad x → srad x < hi → x ∈ v.openSea
  free (x) : x ∈ v.port

namespace Channel
open scoped KArith

variable {v : Voyage} {lo : KV 4 → K} {hi : K} (c : Channel v lo hi)
  {x y : KV 4}

include c

theorem win : 4 * v.ρ^2 < v.ρ / 2 := by
  karith [c.tiny * v.radius.1, v.radius.1]

variable [GenericAPI.SizeTheory]

theorem clearance (a : v.ρ / 2 ≤ srad x - lo x)
    (b : v.ρ / 2 ≤ hi - srad x) :
    v.clear x := by
  intro y near
  have d : Cart.size (y-x) ≤ v.ρ^2 := near.trans v.buffer
  apply c.enter
  · karith [a, d, c.win, abs_le.mp (c.lip y x), abs_le.mp (srad_lip y x), Cart.size_nonneg (y-x)]
  · karith [b, d, c.win, abs_le.mp (srad_lip y x), Cart.size_nonneg (y-x)]

variable [StairTheory]

theorem anchor (a : 3.2 ≤ srad x)
    (b : v.ρ / 2 ≤ hi - srad x) :
    v.home x 100 := by
  obtain ⟨y, e, _, t⟩ := trail_equator (x := x) (U := v.clear)
    ⟨v.small.1, c.cool⟩
    ⟨by karith [a], by karith [b, v.radius.1, c.upper.2]⟩
    (fun z p => c.clearance (by karith [p.1, a, c.tiny, (c.lower z).2])
      (by rw [p.1]; exact b))
  exact ⟨y, e, fun _ _ => c.free _, t⟩

theorem home (a : v.ρ / 2 ≤ srad x - lo x)
    (b : v.ρ / 2 ≤ hi - srad x) :
    v.home x (10^8) := by
  rcases le_total 3.2 (srad x) with big|small
  · exact (c.anchor big b).raise (by norm_num)
  have x1 : 1 ≤ srad x := by karith [a, (c.lower x).1, v.radius.1]
  have hx := (zero_lt_one.trans_le x1).ne'
  have rail (r : K) (hr : r ∈ uIcc (srad x) 3.2) :
      v.clear (ktx (x 0) (r • sdir x)) := by
    rw [uIcc_of_le small] at hr
    apply c.clearance
    · rw [srad_ray _ (Compass.unit hx) _ ((K.sqrt_nonneg _).trans hr.1)]
      let z := ktx (x 0) (r • sdir x)
      change _ ≤ r - lo z
      have dist : Cart.size (z-x) ≤ r-srad x := by
        unfold z
        rw [on_ray hx, add_sub_cancel_left, Cart.size_smul,
          abs_of_nonneg (sub_nonneg.mpr hr.1)]
        exact mul_le_of_le_one_right (sub_nonneg.mpr hr.1) (dr_size x)
      karith [dist, a, abs_le.mp (c.lip z x), hr.1]
    · rw [srad_ray _ (Compass.unit hx) _ ((K.sqrt_nonneg _).trans hr.1)]
      karith [hr.2, c.upper.1, c.tiny]
  have t := trail_radial (U := v.clear) ⟨v.small.1, c.cool⟩
    ⟨x1, small.trans (by norm_num)⟩ (by norm_num : (3.2 : K) ∈ Icc 1 5)
    (Compass.unit hx) rail
  rw [decomp hx, ktx_ksp] at t
  have eq := srad_ray _ (Compass.unit hx) (x 0) (by norm_num : (0:K) ≤ 3.2)
  exact (head t (c.anchor eq.ge (by karith [eq, c.tiny, c.upper.1]))).raise (by norm_num)

/-- Near the inner face of the channel, we can use an outward step. -/
theorem outward (a : lo x ≤ srad x) (b : srad x ≤ 3.26)
    (near : Cart.size (x-y) ≤ 1/120) :
    v.Works x (v.ρ • dr y) := by
  have small : Cart.size (v.ρ • dr y) ≤ v.ρ := by
    rw [Cart.size_smul, abs_of_pos v.radius.1]
    exact mul_le_of_le_one_right v.radius.1.le (dr_size y)
  have buf {z} (d : Cart.size (z-x) ≤ 2*v.ρ) :
      v.ρ / 2 ≤ hi - srad z := by
    karith [c.upper.1, c.tiny, b, d, abs_le.mp (srad_lip z x)]
  refine throttle (f := fun x => srad x - lo x) small (by norm_num) c.win
    (fun z _ u _ => by
      karith [abs_le.mp (c.lip u z), abs_le.mp (srad_lip u z), Cart.size_nonneg (u-z)])
    ?_ (sub_nonneg.mpr a)
    (fun _ d h => c.enter (sub_pos.mp h)
      (sub_pos.mp ((half_pos v.radius.1).trans_le (buf d))))
    (fun h => c.home h (buf (by
      rw [add_sub_cancel_left]; exact small.trans (by karith [v.radius.1]))))
  intro t ht
  rw [smul_smul]
  have t0 := mul_pos ht.1 v.radius.1
  have x1 : 1 ≤ srad x := by karith [(c.lower x).1, a]
  let z := x + (t*v.ρ) • dr y
  have d : Cart.size (z-x) ≤ t*v.ρ := by
    unfold z
    rw [add_sub_cancel_left, Cart.size_smul, abs_of_pos t0]
    exact mul_le_of_le_one_right t0.le (dr_size y)
  have q := near_step x1 near (add_nonneg (K.sqrt_nonneg _) t0.le)
  rw [abs_of_pos t0] at q
  karith [abs_le.mp q, d, t0, abs_le.mp (c.lip z x)]

/-- Near the outer boundary we use an inward step. -/
theorem inward (a : 3.24 ≤ srad x) (b : srad x ≤ hi)
    (near : Cart.size (x-y) ≤ 1/120) :
    v.Works x ((-v.ρ) • dr y) := by
  have small : Cart.size ((-v.ρ) • dr y) ≤ v.ρ := by
    rw [Cart.size_smul, abs_neg, abs_of_pos v.radius.1]
    exact mul_le_of_le_one_right v.radius.1.le (dr_size y)
  have buf {z} (d : Cart.size (z-x) ≤ 2*v.ρ) :
      v.ρ / 2 ≤ srad z - lo z := by
    karith [(c.lower z).2, c.tiny, a, d, abs_le.mp (srad_lip z x)]
  refine throttle (f := fun x => hi - srad x) small (by norm_num) c.win
    (fun z _ u _ => by karith [abs_le.mp (srad_lip u z), Cart.size_nonneg (u-z)])
    ?_ (sub_nonneg.mpr b)
    (fun _ d h => c.enter (sub_pos.mp ((half_pos v.radius.1).trans_le (buf d))) (sub_pos.mp h))
    (fun h => c.home (buf (by
      rw [add_sub_cancel_left]; exact small.trans (by karith [v.radius.1]))) h)
  intro t ht
  rw [smul_smul, mul_neg]
  have xp : 0 ≤ srad x + -(t*v.ρ) := by
    karith [a, c.tiny, mul_le_of_le_one_left v.radius.1.le ht.2]
  have t0 := mul_pos ht.1 v.radius.1
  have q := near_step (by karith [a]) near xp
  rw [abs_neg, abs_of_pos t0] at q
  karith [abs_le.mp q, t0]

end Channel
end Voyage

/-! ## Graph patches -/

namespace Voyage

/-- Smooth defining function on a cube, with gradient bound. -/
structure Faceline (U : Set (KV 4)) (f : KV 4 → K) (L : K) : Prop where
  lifts : LiftsOn f U
  hol : ∀ y ∈ U, HolAt f y
  bound : ∀ y ∈ U, ∀ w, Cart.size w ≤ 1 → difZ f y w ≤ L

namespace Faceline

variable {x y z : KV 4} {r L : K}

theorem mix_cube [GenericAPI.SizeTheory] (hx : x ∈ cube z r) (hy : y ∈ cube z r)
    {t : K} (ht : t ∈ Icc 0 1) :
    x + t • (y-x) ∈ cube z r := by
  have q := sub_nonneg.mpr ht.2
  show Cart.size _ ≤ r
  rw [show x + t • (y-x) - z = (1-t) • (x-z) + t • (y-z) by
    rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
    abel]
  apply (Cart.size_add_le ..).trans
  rw [Cart.size_smul, Cart.size_smul, abs_of_nonneg q, abs_of_nonneg ht.1]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx q)
    (mul_le_mul_of_nonneg_left hy ht.1)).trans
  rw [← add_mul, sub_add_cancel, one_mul]

variable [GenericAPI.SizeTheory] [IntegrationTheory] [ArcTheory]
  {f : KV 4 → K}

/-- Some secant derivative realizes the increment. -/
theorem secant (g : Faceline (cube z r) f L) (hx : x ∈ cube z r)
    (hy : y ∈ cube z r) :
    ∃ u ∈ cube z r, f y - f x = difZ f u (y-x) := by
  have d (t : K) : HasDifZ (fun s => x + s • (y-x)) t 1 (y-x) := by
    simpa only [one_smul, smul_zero, add_zero, zero_add] using
      (HasDifZ.const x).add ((HasDifZ.id (x := t) (v := 1)).smul (.const (y-x)))
  have lift := g.lifts.comp ((LiftsOn.const x).add (LiftsOn.id.smul (.const (y-x))))
    (fun _ h => mix_cube hx hy h)
  obtain ⟨t, ht, e⟩ := mean_valueZ zero_lt_one lift
    (fun t h => (d t).comp (g.hol _ (mix_cube hx hy (Ioo_subset_Icc_self h))))
  refine ⟨_, mix_cube hx hy (Ioo_subset_Icc_self ht), ?_⟩
  rwa [zero_smul, one_smul, add_zero, add_sub_cancel, sub_zero, mul_one] at e

theorem lip (g : Faceline (cube z r) f L) (hx : x ∈ cube z r)
    (hy : y ∈ cube z r) :
    f x ≤ f y + L * Cart.size (y-x) := by
  rw [size_flip y x]
  rcases (Cart.size_nonneg (x-y)).eq_or_lt with h|p
  · rw [← h, mul_zero, add_zero, sub_eq_zero.mp (Cart.size_eq_zero.mp h.symm)]
  rw [add_comm, ← sub_le_iff_le_add]
  obtain ⟨u, m, e⟩ := g.secant hy hx
  have c : Cart.size ((Cart.size (x-y))⁻¹ • (x-y)) ≤ 1 := by
    rw [Cart.size_smul, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
  have b := g.bound u m _ c
  rw [(g.hol u m).difZ_dir_smul, ← e, smul_eq_mul] at b
  rw [← div_le_iff₀ p, div_eq_inv_mul]
  exact b

variable {v : Voyage}

/-- Step from an active point in a direction improving the constraint.
All within a (possibly larger) cube. -/
theorem works (g : Faceline (cube z r) f L)
    (sub : cube x (2*v.ρ) ⊆ cube z r)
    {d : KV 4} (unit : Cart.size d ≤ 1)
    {κ : K} (Lpos : 0 ≤ L)
    (win : L * v.ρ^2 < v.ρ * κ)
    (slope : ∀ u ∈ cube z r, κ ≤ difZ f u d)
    (active : 0 ≤ f x)
    (valid : ∀ u ∈ cube z r, 0 < f u → u ∈ v.openSea)
    (deep : ∀ u ∈ cube z r, v.ρ * κ ≤ f u → v.home u (10^8)) :
    Works v x (v.ρ • d) := by
  have p := v.radius.1
  have b : Cart.size (v.ρ • d) ≤ v.ρ := by
    rw [Cart.size_smul, abs_of_pos p]
    exact mul_le_of_le_one_right p.le unit
  have a : v.ρ ≤ 2*v.ρ := le_mul_of_one_le_left p.le (by norm_num)
  refine throttle b Lpos win (fun _ i _ j => g.lip (sub i) (sub j)) ?_ active
    (fun _ i => valid _ (sub i))
    (deep _ (sub (by show Cart.size _ ≤ _; rw [add_sub_cancel_left]; exact b.trans a)))
  intro t ht
  have endpt : x + t • v.ρ • d ∈ cube z r := sub (by
    show Cart.size _ ≤ _
    rw [add_sub_cancel_left]
    exact (scaled ⟨ht.1.le, ht.2⟩ _).trans (b.trans a))
  obtain ⟨u, m, e⟩ := g.secant (sub (center (p.le.trans a) _)) endpt
  rw [← le_sub_iff_add_le', e, add_sub_cancel_left,
    (g.hol _ m).difZ_dir_smul, (g.hol _ m).difZ_dir_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (slope _ m) p.le) ht.1.le

end Faceline
end Voyage

end

/-!
# Pooling safe regions

Given geometric data including ways home by cleared trails, produce
admissible waste reservoirs. The actual basins are built from these at
the raw level. Here we check banks criteria:

* Dawn: separate safe from committed using scores, and pool
  safe regions so the raw sets are increasing.
* Renewal: use score bands directly, and check the cones criterion.
-/

section

open Ultra ZoomCalc Canals Set AxK

section Score

variable [Zoom]

/-- Scalar marker with a good lifting and symmetries. -/
structure Mild (f : KV 4 → K) : Prop where
  lifts : LiftsOn f univ
  time (x) : StationaryAt f x
  axial (z : K) (x) : f (rot z x) = f x
  turn (x) : f (rev x) = f x

namespace Mild

theorem const (c : K) : Mild (fun _ => c) where
  lifts := .const c
  time _ _ := rfl
  axial _ _ := rfl
  turn _ := rfl

variable {f g : KV 4 → K}

private theorem unary (p : Mild f) (u : K → K)
    (l : LiftsOn (fun x => u (f x)) univ) :
    Mild (fun x => u (f x)) where
  lifts := l
  time _ _ := congrArg u (p.time _ _)
  axial _ _ := congrArg u (p.axial _ _)
  turn _ := congrArg u (p.turn _)

private theorem binary (p : Mild f) (q : Mild g) (u : K → K → K)
    (l : LiftsOn (fun x => u (f x) (g x)) univ) :
    Mild (fun x => u (f x) (g x)) where
  lifts := l
  time _ _ := congrArg₂ u (p.time _ _) (q.time _ _)
  axial _ _ := congrArg₂ u (p.axial _ _) (q.axial _ _)
  turn _ := congrArg₂ u (p.turn _) (q.turn _)

theorem neg (p : Mild f) : Mild (fun x => -f x) :=
  p.unary (-·) p.lifts.neg

theorem abs (p : Mild f) : Mild (fun x => |f x|) :=
  p.unary _ p.lifts.abs

theorem add (p : Mild f) (q : Mild g) : Mild (fun x => f x + g x) :=
  p.binary q (fun a b => a + b) (p.lifts.add q.lifts)

theorem sub (p : Mild f) (q : Mild g) : Mild (fun x => f x - g x) :=
  p.binary q (fun a b => a - b) (p.lifts.sub q.lifts)

theorem mul (p : Mild f) (q : Mild g) : Mild (fun x => f x * g x) :=
  p.binary q (fun a b => a * b) (p.lifts.mul q.lifts)

theorem max (p : Mild f) (q : Mild g) : Mild (fun x => max (f x) (g x)) :=
  p.binary q Max.max (p.lifts.max q.lifts)

theorem min (p : Mild f) (q : Mild g) : Mild (fun x => min (f x) (g x)) :=
  p.binary q Min.min (p.lifts.min q.lifts)

variable [AxK.Theory]

theorem srad : Mild srad where
  lifts := ⟨_, model_srad⟩
  time _ _ := srad_shiftT ..
  axial := srad_rot
  turn := srad_rev

theorem cylrad : Mild cylrad where
  lifts := ⟨_, model_cylrad⟩
  time _ _ := cylrad_shiftT ..
  axial := cylrad_rot
  turn := cylrad_rev

end Mild

/-- Two sets are separated by a score. -/
def Apart (U W : Set (KV 4)) : Prop :=
  ∃ f, Mild f ∧ (∀ x ∈ U, 0 < f x) ∧ (∀ x ∈ W, f x < 0)

namespace Apart

variable {U W U' W' : Set (KV 4)}

theorem symm (p : Apart U W) : Apart W U :=
  let ⟨_, m, l, h⟩ := p
  ⟨_, m.neg, fun _ i => neg_pos.mpr (h _ i), fun _ i => neg_lt_zero.mpr (l _ i)⟩

theorem mono (p : Apart U W) (h : U' ⊆ U) (g : W' ⊆ W) : Apart U' W' :=
  let ⟨_, m, a, b⟩ := p
  ⟨_, m, fun _ i => a _ (h i), fun _ i => b _ (g i)⟩

theorem union (p : Apart U W) (q : Apart U' W) : Apart (U ∪ U') W :=
  let ⟨_, m, a, b⟩ := p
  let ⟨_, n, d, e⟩ := q
  ⟨_, m.max n, fun _ i => lt_max_iff.mpr (i.imp (a _) (d _)),
    fun _ i => max_lt (b _ i) (e _ i)⟩

theorem right (p : Apart U W) (q : Apart U W') : Apart U (W ∪ W') :=
  (p.symm.union q.symm).symm

/-- Split one population on an arbitrary condition. -/
theorem cases (cond : KV 4 → Prop) (p : Apart {x | x ∈ U ∧ cond x} W)
    (q : Apart {x | x ∈ U ∧ ¬ cond x} W) :
    Apart U W :=
  (p.union q).mono (fun x h => (em (cond x)).imp (And.intro h) (And.intro h))
    (Subset.refl W)

theorem via {f : KV 4 → K} (p : Mild f) {a b : K} (gap : a < b)
    (l : ∀ x ∈ U, f x ≤ a) (h : ∀ x ∈ W, b ≤ f x) :
    Apart U W := by
  obtain ⟨c, ac, cb⟩ := exists_between gap
  exact ⟨_, (Mild.const c).sub p, fun _ i => sub_pos.mpr ((l _ i).trans_lt ac),
    fun _ i => sub_neg.mpr (cb.trans_le (h _ i))⟩

end Apart
end Score

open Room Room.Banks Room.Station Ell

section Pool
variable [Zoom]

/-- Capture the first population with certainty, exclude the second. -/
structure Captures (c : ℝ) (U W : Set (KV 4)) (S : Hy (Set (V 4))) : Prop where
  region : Ev (Region S)
  shell : Ev (S ⊆ rawShell c)
  lower : U ⊆ kernel S
  upper : W ⊆ (hull S)ᶜ

theorem Apart.capture [AxK.Theory] {U W : Set (KV 4)} (p : Apart U W)
    {c : ℝ} (small : c ≤ 0.4) (shell : ∀ x ∈ U, |srad x - 3| < K.real c) :
    ∃ S, Captures c U W S := by
  obtain ⟨f, m, l, u⟩ := p
  have g := m.min ((Mild.const (K.real c)).sub (Mild.srad.sub (.const 3)).abs)
  obtain ⟨S, r⟩ := score_region
    ⟨g.lifts, g.time, g.axial, g.turn, fun _ h => sub_pos.mp (lt_min_iff.mp h).2, small⟩
  exact ⟨S, r.region, r.shell,
    fun _ i => r.lower _ (lt_min (l _ i) (sub_pos.mpr (shell _ i))),
    fun _ i h => (u _ i).not_ge (le_min_iff.mp (r.upper _ h)).1⟩

omit [Zoom] in
private theorem allBelow {p : Year.Rank → Hy Prop} (j : Year.Rank)
    (h : ∀ i ≤ j, Ev (p i)) : Ev (∀ i ≤ j, p i) :=
  Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (h i)

/-- Pool the raw regions across ranks. -/
theorem pool {U W : Year.Rank → Set (KV 4)} {c : ℝ}
    (cap : ∀ j ≤ 9, ∃ S, Captures c (U j) (W j) S)
    (anti : ∀ {i j}, i ≤ j → j ≤ 9 → W j ⊆ W i) :
    ∃ T : Year.Rank → Hy (Set (V 4)), (∀ j ≤ 9, Captures c (U j) (W j) (T j)) ∧
      (∀ {i j}, i ≤ j → Ev (T i ⊆ T j)) := by
  choose! S good using cap
  let T (j : Year.Rank) : Hy (Set (V 4)) := {x | ∃ i ≤ j, x ∈ S i}
  refine ⟨T, fun j j9 => ?_, fun h => .of_forall (fun [_] _ ⟨_, i, s⟩ => ⟨_, i.trans h, s⟩)⟩
  refine ⟨?_, ?_, (good j j9).lower.trans (kernel_mono (.of_forall
    (fun [_] _ s => ⟨j, le_rfl, s⟩))), ?_⟩
  · have ev : Ev (∀ i ≤ j, Region (S i)) := allBelow j (fun i h => (good i (h.trans j9)).region)
    exact ev.mono fun g =>
      ⟨fun x ⟨i, h, s⟩ => (g i h).radial x s,
       fun t _ ⟨i, h, s⟩ => ⟨i, h, (g i h).time t s⟩,
       fun z _ ⟨i, h, s⟩ => ⟨i, h, (g i h).axial z s⟩,
       fun _ ⟨i, h, s⟩ => ⟨i, h, (g i h).rev s⟩⟩
  · have ev : Ev (∀ i ≤ j, S i ⊆ rawShell c) :=
      allBelow j fun i h => (good i (h.trans j9)).shell
    exact ev.mono fun g _ ⟨i, h, s⟩ => g i h s
  · rintro x hx ⟨y, r, m⟩
    have ev : Ev (∀ i ≤ j, y ∉ S i) := allBelow j fun i h => ev_not.mpr fun s =>
      (good i (h.trans j9)).upper (anti h j9 hx) ⟨_, r, s⟩
    exact ev_not.mp (ev.mono fun g ⟨i, h, s⟩ => g i h s) m

end Pool

/-- Served with routes within a safe area. -/
def served [Zoom] (v : Voyage) : Set (KV 4) :=
  {x | ∃ C, v.home x C}

section Build

variable [Request] [Design] [Forecast] [Block] [Backdrop] [Silo.Vista]

/-- Permitted port area. -/
def buried (g : Hall K) : Set (KV 4) :=
  {x | g.level x ≤ -0.9 * (g.ann.a * g.ann.wide) ∨ 1.2 ≤ g.off x}

/-- Dawn bond from route availability. -/
theorem day_bond [AxK.Theory] (g : Hall K) (commit taper : Year.Rank → Set (KV 4))
    (pipe : Pipe) (p : pipe.Sound)
    (v : Year.Rank → Voyage) (port : Set (KV 4))
    (vh : ∀ j, (v j).h = K.of h)
    (vm : ∀ j, (v j).m = K.sqrt (K.of clearance))
    (vp : ∀ j, (v j).port ⊆ port)
    (small : ∀ x ∈ port, |srad x - 3| < K.real 0.34)
    (safe : Apart port (buried g)ᶜ)
    (anti : ∀ {i j}, i ≤ j → j ≤ 9 → commit j ⊆ commit i)
    (shell : ∀ j ≤ 9, ∀ x ∈ (v j).openSea, |srad x - 3| < K.real 0.34)
    (sep : ∀ j ≤ 9, Apart (v j).openSea (commit j))
    (reg : Ev (Region (Function.support dawnGround.SD)))
    (disk : ∀ x ∈ hull (Function.support dawnGround.SD),
      |x 3| < 1/2 ∧ stack x ⊆ port ∩ served (v 0))
    (start : hull (Function.support dawnGround.S) ⊆ served (v 0))
    (ends : ∀ j ≤ 9, taper j ⊆ served (v j))
    (exit : strip pipe ⊆ served (v 9)) :
    ∃ d, Bond g commit taper pipe d := by
  obtain ⟨B, b⟩ := safe.capture (by norm_num) small
  obtain ⟨S, cap, grow⟩ := pool (fun j h => (sep j h).capture
    (by norm_num) (shell j h)) anti
  let d : Banks.Dawn := ⟨S, B⟩
  have route j (j9 : j ≤ 9) : served (v j) ⊆ d.route j := by
    rintro x ⟨C, go⟩
    show RouteOK (K.of h) _ _ _ _
    exact vh j ▸ go.route (vm j) (cap j j9).lower ((vp j).trans b.lower)
  refine ⟨d, ?_, ?_, start.trans (route 0 (by decide)), ?_, exit.trans (route 9 le_rfl),
    p, fun _ probes tr => ?_⟩
  · exact fun j9 => (cap _ j9).upper
  · exact fun x => by_contra fun w => b.upper w x
  · intro j k jk k9 x t
    have j9 := jk.trans k9
    exact RouteOK.mono (route j j9 (ends j j9 t)) (grow jk)
  · refine ⟨fun j j9 => (cap j j9).region, fun j j9 => (cap j j9).shell,
      fun ij _ => grow ij, b.region.mono (fun r => ⟨r.time, r.axial, r.rev⟩),
      reg, fun x s => ?_, probes, tr⟩
    obtain ⟨h, g⟩ := disk x s
    exact ⟨h, g.trans (inter_subset_inter b.lower (route 0 (by decide)))⟩

open Stage Stage.Scenario

variable [Script] [Bell] [AlmanacTables] [Zoom]
  [Desk] [Desk.Compact] [Scenario]

/-- Treat side of a band. -/
def treat (f : KV 4 → K) (a : ℝ) : Set (KV 4) :=
  {x | ∀ b, a < b → f x ≤ K.real b}

def levels := Icc (7.8 : ℝ) 8

/-- Renewal bond criterion. -/
theorem year_bond [AxK.Theory] (main : lane = Lane.main)
    {f : KV 4 → K} (mild : Mild f)
    (shell : ∀ x, K.real 7.8 < f x → |srad x - 3| < K.real 0.335)
    (gap : ∀ a ∈ levels, ∀ b ∈ levels, a < b →
      ∀ x ∈ treat f a, disc renewal.first x ⊆ treat f b)
    (reg : Ev (Region (Function.support point.ground.SD)))
    (disk : ∀ x ∈ hull (Function.support point.ground.SD),
      |x 3| < 1/2 ∧ stack x ⊆ (treat f 8)ᶜ)
    (good : ∀ a ∈ levels, ∃ v : Voyage, v.h = ground.h ∧
      v.m = K.sqrt (K.of worldClearance) ∧ v.ρ = K.sqrt (K.sqrt v.m) ∧
      v.openSea ⊆ {x | K.real a < f x} ∧ {x | K.real a ≤ f x} ⊆ v.shore ∧
      ∀ x ∈ v.shore, v.launch x) :
    BandBond (treat f) := by
  have exists_region a (ha : a ∈ levels) :
      ∃ S, Rated (fun x => f x - K.real a) 0.335 S :=
    let g := mild.sub (.const (K.real a))
    score_region ⟨g.lifts, g.time, g.axial, g.turn, fun _ h => shell _
      ((K.real_strictMono.monotone ha.1).trans_lt (sub_pos.mp h)), by norm_num⟩
  choose! S r using exists_region
  refine ⟨S, fun p probes tr => ⟨main, by show (7.8:ℝ) < 8; norm_num, ?_,
    fun a ha => (r a ha).region, fun a ha => (r a ha).shell, ?_, reg, disk, probes, tr⟩⟩
  · intro a b lo ab hi
    have ha : a ∈ levels := ⟨lo, ab.le.trans hi⟩
    have hb : b ∈ levels := ⟨lo.trans ab.le, hi⟩
    obtain ⟨c, ac, cb⟩ := exists_between ab
    refine ⟨fun x i h =>
      ((i c ac).trans_lt (K.real_strictMono cb)).not_ge (sub_nonneg.mp ((r b hb).upper _ h)),
      fun x h t bt => ?_, gap a ha b hb ab⟩
    exact le_of_not_gt fun w => h ((r a ha).lower _
      (sub_pos.mpr ((K.real_strictMono (ab.trans bt)).trans w)))
  · intro a ha
    obtain ⟨v, vh, vm, vr, low, up, go⟩ := good a ha
    exact vh ▸ Voyage.cone vm vr
      (fun _ i => kernel_subset_hull ((r a ha).lower _ (sub_pos.mpr (low i))))
      (fun _ i => up (sub_nonneg.mp ((r a ha).upper _ i)))
      (fun _ _ _ _ => .of_forall (mem_univ _)) go

end Build

end

/-!
# Local backdrop for waste basins

Some common setup for both waste bank constructions
(ADS annuli of rgeo, waste paths of rell). Record a few standing
bounds. Import also the stellar cones: these give a simple solution
inside a tiny region near the high-curvature circle.

Most scale comparisons in this geometry need to be absolute, not
asymptotic: `g.d` needn't be infinitesimal. We want room to make
moves at a fixed positive power of the world clearance.
-/

section

open Ultra ZoomCalc Canals Room Room.Station AxK Set T.Bridge

variable [Request] [Design] [Block] [Zoom]

abbrev step (θ : K) : K := K.sqrt (K.sqrt (K.sqrt θ))

abbrev wide (g : Hall K) : K := g.ann.a * g.ann.wide

/-- Near the high-curvature circle. -/
structure Close (g : Hall K) (x : KV 4) : Prop where
  radial : |g.R x - 0.005| ≤ 0.001
  low : |x 3| ≤ g.h

structure Locale (g : Hall K) (θ : K) : Prop where
  half : 0 < g.d ∧ g.d ≤ 0.5
  scales : g.h = g.d ^ s 400
  thin : g.s ∈ Icc g.h 0.001
  step_pos : 0 < step θ
  step_le : step θ ≤ g.d ^ s 790
  main {x} : g.level x ≤ 0.1 * wide g → Close g x
  dry {x} : g.level x ≤ 0.1 * wide g → g.off x ≤ -1.5
  sat {x} : -1 ≤ g.off x → Close g x
  star (r : K) : |r| ≤ 0.1 * wide g →
    Excellent (g.h^2) g.h.sqrt {x | g.level x ≤ r} {x | g.level x < r}
      {x | g.level x ≤ -wide g}
  satellite (r : K) : |r| ≤ 1 →
    Excellent (g.h^2) g.h.sqrt {x | r ≤ g.off x} {x | r < g.off x}
      {x | 1.5 ≤ g.off x}

structure Stores (g : Hall K) (G : Hy (Ground ℝ)) : Prop where
  region : Ev (Ell.Region (Function.support G.SD))
  disk : ∀ x ∈ hull (Function.support G.SD), ∀ y ∈ stack x,
    1.5 ≤ g.off y ∨ g.level y ≤ -wide g
  source {x} : x ∈ hull (Function.support G.S) →
    1.5 ≤ g.off x ∨ g.level x ≤ -g.d ^ s 579.6

variable {g : Hall K} {θ : K}

omit [Request] [Design] [Block] in
theorem r_eq (g : Hall K) (x : KV 4) : g.R x = (srad x - 3) / g.s := rfl

/-- Obtain the locale from the backbone sector (at either call). -/
theorem locale [T.Ridge] [T.Glide.Loop] {G : Hy (Ground ℝ)}
    (m : T.Magnitude) {w : ℝ} (v : m.Valid w)
    (sector : Sector m g.ann g.off G)
    (gd : g.d = m.pow 1) (gh : g.h = m.h) (gs : g.s = m.s)
    (fee : θ = m.pow clearanceFee) (half : g.d ≤ 0.5) :
    Locale g θ ∧ Stores g G := by
  have dial : KSolve.Dial g.d m.pow := ⟨v.add, v.pos, v.anti.antitone, gd.symm, half⟩
  have hp : 0 < g.d := gd.symm ▸ v.pos 1
  have pay : (8 : ℝ) * s 790 ≤ clearanceFee := by
    unfold clearanceFee; rw [Stage.Lane.startWt]; price []
  have step_le : step θ ≤ g.d ^ s 790 := by
    unfold step; rw [fee]
    apply le_of_sq_le_sq _ (pow_nonneg hp.le _)
    rw [K.sq_sqrt (K.sqrt_nonneg _)]
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [K.sq_sqrt (K.sqrt_nonneg _)]
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [K.sq_sqrt (v.pos _).le]
    apply (v.anti.antitone pay).trans
    ksolve (dial := dial) []
  have close {x} (h : Tiny m x) : Close g x := by
    refine ⟨?_, h.2.trans_eq gh.symm⟩
    have s_pos : 0 < m.s := v.pos _
    have t : m.pow (s 299) ≤ 0.001 := by ksolve (dial := dial) []
    have b := h.1.trans (mul_le_mul_of_nonneg_left t s_pos.le)
    unfold T.Magnitude.rad at b
    rw [r_eq, gs]
    kshore (units := [s_pos]) [b, show ridgeR = (0.005:ℝ) by norm_num [ridgeR]]
  refine ⟨⟨⟨hp, half⟩, ?_, ?_, ?_, step_le,
    fun h => close (sector.main h).1, fun h => (sector.main h).2,
    fun h => close (sector.satellite h).1, ?_, ?_⟩,
    sector.region, (fun _ i _ j => (sector.disk i _ j).2), ?_⟩
  · rw [gh]; ksolve (dial := dial) []
  · rw [gs, gh, mem_Icc]; ksolve (dial := dial) []
  · rw [step, fee, K.sqrt_pos, K.sqrt_pos, K.sqrt_pos]; exact v.pos _
  · rw [gh]; exact sector.star_main
  · rw [gh]; exact sector.star_satellite
  · have eq : g.d ^ s 579.6 = m.pow (s 579.6) := by ksolve (dial := dial) []
    intro x h
    rw [eq]
    exact (sector.source h).2

namespace Locale

variable (l : Locale g θ)
include l

theorem h_pos : 0 < g.h := l.scales.symm ▸ pow_pos l.half.1 _

theorem s_pos : 0 < g.s := l.h_pos.trans_le l.thin.1

theorem cool : g.h ≤ 0.0001 := by
  rw [l.scales]; ksolve (dial := l.half) []

theorem good : g.h ∈ Ioc 0 1 := ⟨l.h_pos, l.cool.trans (by norm_num)⟩

theorem step_h : step θ ≤ g.h^2 := l.step_le.trans (by
  rw [l.scales]; ksolve (dial := l.half) [])

theorem step_small : step θ ≤ 0.0001 :=
  l.step_h.trans ((pow_le_of_le_one l.h_pos.le l.good.2 (by decide)).trans l.cool)

theorem step_one : step θ ≤ 1 := l.step_small.trans (by norm_num)

omit l [Request] [Design] [Block] in
theorem step_sq (θ : K) : step θ ^ 2 = K.sqrt (K.sqrt θ) := K.sq_sqrt (K.sqrt_nonneg _)

theorem buffer : K.sqrt θ ≤ step θ ^ 2 := by
  rw [step_sq]
  have sq : K.sqrt (K.sqrt θ) ≤ 1 :=
    (step_sq θ).symm.trans_le ((pow_le_of_le_one l.step_pos.le l.step_one
      (by decide)).trans l.step_one)
  exact (K.sq_sqrt (K.sqrt_nonneg _)).symm.trans_le
    (pow_le_of_le_one (K.sqrt_nonneg _) sq (by decide))

theorem clip : K.sqrt θ ≤ step θ :=
  l.buffer.trans (pow_le_of_le_one l.step_pos.le l.step_one (by decide))

/-- Routes at this locale/fee, for given populations. -/
def voyage (water shore port : Set (KV 4)) : Voyage where
  h := g.h
  ρ := step θ
  m := K.sqrt θ
  openSea := water
  shore := shore
  port := port
  small := l.good
  radius := ⟨l.step_pos, l.step_one⟩
  buffer := l.buffer

variable {x : KV 4}

/-- Transferring simple R bounds. -/
theorem radius_eq (x : KV 4) : srad x = 3 + g.R x * g.s := by
  rw [r_eq, div_mul_cancel₀ _ l.s_pos.ne', add_sub_cancel]

theorem close_shell (p : Close g x) : |srad x - 3| ≤ 0.01 := by
  have h := abs_le.mp p.radial
  rw [l.radius_eq x]
  kshore [h * (show g.s ∈ Icc 0 0.001 from ⟨l.s_pos.le, l.thin.2⟩)]

theorem disk_low {G : Hy (Ground ℝ)} (w : Stores g G) (wide_pos : 0 ≤ wide g)
    (i : x ∈ hull (Function.support G.SD)) : |x 3| < 1/2 := by
  have p : Close g x := by
    rcases w.disk x i x ⟨rfl, le_rfl⟩ with h|h
    · exact l.sat ((by norm_num : (-1:K) ≤ 1.5).trans h)
    · exact l.main (by kshore [h, wide_pos])
  exact p.low.trans_lt (l.cool.trans_lt (by norm_num))

end Locale

/-! ## Anatomy of a safe region in renewal

Besides a radial channel, the satellites and the main cup,
there are other lanes (strong scores in pencil sleeves).
This leaves the launches along these lanes and near corners
to deal with. -/

open Voyage

def bulge (g : Hall K) : K := g.d ^ s 630

/-- Shape conditions for the populations in a renewal voyage (at a
fixed band fee). Like the open sea and shore in `Voyage`, `water` and
`shore` are strictly and weakly active regions. `lanes` is the set of
weak activity for the collective sleeve constraint.

`floor` gives a threshold for discharging to waste in the radial
region, in radial-level units. Thus this part resembles the epigraph
of a function, with some shell cutoff. -/
structure Reef (g : Hall K) (θ : K) where
  l : Locale g θ
  water : Set (KV 4)
  shore : Set (KV 4)
  lanes : Set (KV 4)
  floor : KV 4 → K
  hi : K
  τ : K
  breadth : 20 * bulge g ≤ wide g
  calm {x y} : Cart.size (y-x) ≤ 10 * step θ →
    |g.level y - g.level x| ≤ 0.01 * bulge g ∧ |g.off y - g.off x| ≤ 0.01
  floor_range (x) : floor x ∈ Icc 0.1 0.3
  floor_lip (x y) : g.s * |floor x - floor y| ≤ 0.01 * Cart.size (x-y)
  hi_range : hi ∈ Icc 3.31 3.32
  offset : τ ∈ Icc 0.5 0.6
  inner {x} : g.level x ≤ 1.5 * bulge g → x ∈ water
  outlying {x} : τ < g.off x → x ∈ water
  enter {x} : floor x < g.R x → srad x < hi → x ∈ water
  shape {x} : x ∈ shore → τ ≤ g.off x ∨ g.level x ≤ bulge g ∨
    (floor x ≤ g.R x ∧ srad x ≤ hi) ∨ x ∈ lanes
  position {x} : x ∈ lanes → |srad x - 3| ≤ 0.1 ∧ g.off x ≤ 0.1

namespace Reef

variable (r : Reef g θ) {x y : KV 4}

abbrev v := r.l.voyage r.water r.shore univ

def lo (x) := 3 + r.floor x * g.s

def Radial (x) := r.floor x ≤ g.R x ∧ srad x ≤ r.hi

theorem lo_range (x) : r.lo x ∈ Icc 3 3.1 := by
  unfold lo
  kshore [r.floor_range x * (show g.s ∈ Icc 0 0.001 from ⟨r.l.s_pos.le, r.l.thin.2⟩)]

theorem lift (h : r.floor x ≤ g.R x) : r.lo x ≤ srad x := by
  rw [r.l.radius_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h r.l.s_pos.le)

include r

theorem bulge_pos : 0 < bulge g := pow_pos r.l.half.1 _

theorem substantial : 1.5 * bulge g ≤ 0.1 * wide g := by
  kshore [r.breadth, r.bulge_pos]

theorem channel : Channel r.v r.lo r.hi where
  tiny := r.l.step_small
  cool := r.l.cool
  lower x := ⟨(by norm_num : (2:K) ≤ 3).trans (r.lo_range x).1, (r.lo_range x).2⟩
  upper := ⟨r.hi_range.1, r.hi_range.2.trans (by norm_num)⟩
  lip x y := by
    rw [lo, lo, add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos r.l.s_pos, mul_comm]
    exact r.floor_lip x y
  enter hx h := r.enter (by
    rw [lo, r.l.radius_eq] at hx
    exact lt_of_mul_lt_mul_right (lt_of_add_lt_add_left hx) r.l.s_pos.le) h
  free _ := mem_univ _

theorem shell (i : x ∈ r.shore) : |srad x - 3| < K.real 0.335 := by
  rcases r.shape i with h|h|⟨h, o⟩|h
  · kshore [r.l.close_shell (r.l.sat (x := x) (by kshore [h, r.offset.1]))]
  · have c := r.l.main (h.trans (by kshore [r.substantial, r.bulge_pos]))
    kshore [r.l.close_shell c]
  · kshore [o, r.lift h, (r.lo_range x).1, r.hi_range.2]
  · kshore [(r.position h).1]

theorem reach_inner (h : g.level x ≤ 1.4 * bulge g) : r.v.clear x := by
  intro y d
  apply r.inner
  kshore [h, (r.calm (d.trans (r.l.clip.trans (by kshore [r.l.step_pos])))).1, r.bulge_pos]

theorem isolated (i : x ∈ r.shore) (off : 0.3 ≤ g.off x) : r.τ ≤ g.off x := by
  rcases r.shape i with h|h|⟨h, _⟩|h
  · exact h
  · have d := r.l.dry (h.trans (by kshore [r.substantial, r.bulge_pos]))
    kshore [off, d]
  · have c : Close g x := r.l.sat (by kshore [off])
    kshore [c.radial, h, (r.floor_range x).1]
  · kshore [off, (r.position h).2]

variable [GenericAPI.SizeTheory] [StairTheory]

theorem dock (h : g.level x ≤ 1.4 * bulge g) : r.v.home x 1 :=
  home_star (r.l.star _ (by kshore [r.substantial, r.bulge_pos])) (sq_nonneg _)
    (r.l.clip.trans r.l.step_h) (fun _ i => r.reach_inner (le_of_lt i))
    (subset_univ _) h (r.reach_inner h)

theorem launch_inner (h : g.level x ≤ 1.3 * bulge g) : r.v.launch x := by
  have h' := (r.dock (h.trans (by kshore [r.bulge_pos]))).raise (by norm_num : (1:ℝ) ≤ 10^8)
  apply interior_launch h'.entry
  intro y d
  change Cart.size (y-x) ≤ 3 * step θ at d
  apply r.inner
  kshore [h, (r.calm (d.trans (by kshore [r.l.step_pos]))).1, r.bulge_pos]

theorem launch_sat (off : r.τ ≤ g.off x) : r.v.launch x := by
  refine launch_star (r.l.satellite r.τ (by kshore [r.offset])) r.l.step_h
    (fun _ i => r.outlying i) (subset_univ _) off ?_
  rintro y ⟨i, d⟩
  change Cart.size (y-x) ≤ step θ at d
  apply r.isolated i
  kshore [(r.calm (d.trans (by kshore [r.l.step_pos]))).2, off, r.offset.1]

theorem radial_entry (h : r.Radial x) : r.v.entry x := by
  have d := Voyage.center (by norm_num : (0:K) ≤ 1/120) x
  rcases le_total (srad x) 3.26 with low|high
  · exact (r.channel.outward (r.lift h.1) low d).entry
  · exact (r.channel.inward (by kshore [high]) h.2 d).entry

variable {z : KV 4}

omit [StairTheory] in
private theorem crease (bad : z ∉ r.water) (low : srad z ≤ 3.25)
    (d : Cart.size (x-z) ≤ 4 * step θ) (h : r.Radial x) :
    |g.R z - r.floor z| ≤ g.d ^ s 680 := by
  have ub : g.R z ≤ r.floor z :=
    le_of_not_gt fun w => bad (r.enter w (by kshore [low, r.hi_range.1]))
  have gap : 20 * step θ ≤ g.d ^ s 680 * g.s :=
    calc
      _ ≤ g.d ^ s 680 * g.h := by
        ksolve (dial := r.l.half) [r.l.step_le] with [r.l.scales]
      _ ≤ _ := mul_le_mul_of_nonneg_left r.l.thin.1 (pow_nonneg r.l.half.1.le _)
  have floor_diff := r.floor_lip x z
  rw [← abs_of_pos r.l.s_pos, ← abs_mul] at floor_diff
  rw [abs_of_nonpos (sub_nonpos.mpr ub)]
  apply le_of_mul_le_mul_right _ r.l.s_pos
  kshore [gap, d, floor_diff, r.l.step_pos,
    Compass.srad_lip x z, r.l.radius_eq x, r.l.radius_eq z, h.1 * r.l.s_pos]

/-- Direction work at a corner.
We need only entry in general; near a bad point we need a joint
direction. In the latter case, when near the radial channel face,
we prescribe the radial direction. -/
structure Rows : Prop where
  entry {x : KV 4} : x ∈ r.lanes → 1.3 * bulge g ≤ g.level x → r.v.entry x
  repair {z : KV 4} : z ∉ r.water → 1.2 * bulge g ≤ g.level z →
    ∃ d, ∀ x ∈ r.lanes, Cart.size (x-z) ≤ 4 * step θ → r.v.Works x d
  seam {z : KV 4} : z ∉ r.water → 1.2 * bulge g ≤ g.level z →
    |g.R z - r.floor z| ≤ g.d ^ s 680 →
    ∀ x ∈ r.lanes, Cart.size (x-z) ≤ 4 * step θ →
      r.v.Works x (step θ • dr z)

private theorem joint (rows : r.Rows) (bad : z ∉ r.water)
    (far : 1.2 * bulge g ≤ g.level z) (dry : g.off z ≤ 0.45) :
    ∃ d, ∀ x ∈ r.shore, Cart.size (x-z) ≤ 4 * step θ → r.v.Works x d := by
  have short {x} (d : Cart.size (x-z) ≤ 4 * step θ) : Cart.size (x-z) ≤ 1/120 := by
    kshore [d, r.l.step_small]
  have near {x} (d : Cart.size (x-z) ≤ 4 * step θ) :
      |srad x - srad z| ≤ 0.01 := (Compass.srad_lip x z).trans (by kshore [d, r.l.step_small])
  have kind {x} (i : x ∈ r.shore) (d : Cart.size (x-z) ≤ 4 * step θ) :
      r.Radial x ∨ x ∈ r.lanes := by
    have c := r.calm (d.trans (by kshore [r.l.step_pos]))
    rcases r.shape i with h|h|h
    · exfalso; kshore [c.2, h, dry, r.offset.1]
    · exfalso; kshore [c.1, h, far, r.bulge_pos]
    · exact h
  rcases le_total 3.25 (srad z) with high|low
  · refine ⟨(-step θ) • dr z, fun x i d => ?_⟩
    rcases kind i d with h|h
    · exact r.channel.inward (by kshore [near d, high]) h.2 (short d)
    · exfalso; kshore [(r.position h).1, near d, high]
  by_cases seam : |g.R z - r.floor z| ≤ g.d ^ s 680
  · refine ⟨step θ • dr z, fun x i d => ?_⟩
    rcases kind i d with h|h
    · exact r.channel.outward (r.lift h.1) (by kshore [near d, low]) (short d)
    · exact rows.seam bad far seam x h d
  obtain ⟨d, g⟩ := rows.repair bad far
  refine ⟨d, fun x i h => g x ((kind i h).resolve_left fun radial =>
    seam (r.crease bad low h radial)) h⟩

/-- The launches suffice if we can enter lanes and row near corners. -/
theorem launch (rows : r.Rows) (i : x ∈ r.shore) : r.v.launch x := by
  rcases le_total (g.level x) (1.3 * bulge g) with h|far
  · exact r.launch_inner h
  rcases le_total 0.3 (g.off x) with h|dry
  · exact r.launch_sat (r.isolated i h)
  refine corner i ?_ ?_
  · rcases r.shape i with h|h|h|h
    · exfalso; kshore [dry, h, r.offset.1]
    · exfalso; kshore [far, h, r.bulge_pos]
    · exact r.radial_entry h
    · exact rows.entry h far
  · intro z near bad
    change Cart.size (z-x) ≤ 3 * step θ at near
    have c := r.calm (near.trans (by kshore [r.l.step_pos]))
    obtain ⟨d, g⟩ := r.joint rows bad (by kshore [far, c.1, r.bulge_pos]) (by kshore [c.2, dry])
    refine ⟨d, fun y i h => g y i ((size_leg z x y).trans ?_)⟩
    change Cart.size (y-x) ≤ step θ at h
    kshore [size_flip x z, h, near]

/-! ## Clinical tools for lanes

Support for proving the corner obligations, using certificates on
boxes. Even if the scores have gotten very sharp, near a bad point
we expect to have good defining functions. In particular a modest
bound for their gradient. (One should not divide such a function
by a sharp width.)

The clearance, stepping distance, etc., are small even in comparison
with this box scale.
-/

end Reef

def stroke (g : Hall K) : K := g.d ^ s 700

abbrev ward (g : Hall K) (z : KV 4) : Set (KV 4) := cube z (g.d ^ s 650)

namespace Locale

variable (l : Locale g θ)
include l

theorem stroke_pos : 0 < stroke g := pow_pos l.half.1 _

theorem stroke_small : stroke g < 1 := by
  rw [stroke]; ksolve (dial := l.half) []

theorem stride : step θ < stroke g ^ 2 := l.step_le.trans_lt (by
  rw [stroke]; ksolve (dial := l.half) [])

theorem paid : step θ ≤ stroke g :=
  l.stride.le.trans (pow_le_of_le_one l.stroke_pos.le l.stroke_small.le (by decide))

theorem token_pos : 0 < step θ ^ 2 := sq_pos_of_pos l.step_pos

theorem token_small : step θ ^ 2 ≤ g.d ^ s 700 :=
  (pow_le_of_le_one l.step_pos.le l.step_one (by decide)).trans l.paid

theorem ward_size : 10 * step θ ≤ g.d ^ s 650 := by
  ksolve (dial := l.half) [l.step_le]

theorem throttle : (stroke g)⁻¹ * step θ ^ 2 < step θ * stroke g := by
  rw [inv_mul_lt_iff₀ l.stroke_pos, mul_left_comm, ← sq, sq (step θ)]
  exact mul_lt_mul_of_pos_left l.stride l.step_pos

theorem covers : (stroke g)⁻¹ * K.sqrt θ < step θ ^ 2 := by
  rw [inv_mul_lt_iff₀ l.stroke_pos,
    show K.sqrt θ = (step θ ^ 2)^2 by rw [step_sq, K.sq_sqrt (K.sqrt_nonneg _)]]
  rw [sq]
  exact mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (pow_le_of_le_one l.step_pos.le l.step_one (by decide))
      (l.stride.trans_le (pow_le_of_le_one l.stroke_pos.le l.stroke_small.le (by decide))))
    l.token_pos

end Locale

namespace Reef

variable (r : Reef g θ)

/-- Patch with a defining function on a box. Reaching a particular
depth in this patch gives access to a path in the descent scheme. -/
structure Patch (c : Course) (z : KV 4) (f : KV 4 → K) : Prop where
  chart : Faceline (ward g z) f (stroke g)⁻¹
  openSea (x) : x ∈ ward g z → 0 < f x → x ∈ r.water
  claim (x) : x ∈ ward g z → step θ ^ 2 ≤ f x → x ∈ c.before 9

/-- A descent scheme where lanes can be shown to be clear.
All marked points (members of a zone) need to have already paid:
if near any point of the bad set and outside the inner buffer,
they are deep enough in some patch, for *that* bad point. -/
structure RoutePlan (c : Course) : Prop where
  same : c.h = g.h
  land (x) : x ∈ c.dock → g.level x ≤ 1.4 * bulge g
  paid (z) : z ∉ r.water → 1.2 * bulge g ≤ g.level z →
    ∀ i < 9, ∀ x ∈ c.zone i, x ∈ ward g z →
      ∃ f, r.Patch c z f ∧ step θ ^ 2 ≤ f x

variable {r} [GenericAPI.SizeTheory] [ArcTheory] [IntegrationTheory] [StairTheory]
  {c : Course} {x z : KV 4}

/-- All the marked points in the descending scheme get
clearance from the bad-point patches. -/
theorem RoutePlan.home (p : r.RoutePlan c) (h : x ∈ c.before 9) :
    r.v.home x (10^8) := by
  refine Voyage.descend c p.same (by decide)
    (fun _ h => (r.dock (p.land _ h)).raise (by norm_num)) ?_ h
  intro i lt y marked z near
  by_contra bad
  have far : 1.2 * bulge g ≤ g.level z :=
    le_of_not_gt fun w => bad (r.inner (by kshore [w, r.bulge_pos]))
  have ward_pos := pow_pos r.l.half.1 (s 650)
  have bz : z ∈ ward g z := center ward_pos.le _
  have sy : y ∈ ward g z :=
    (size_flip y z).trans_le ((near.trans r.l.clip).trans
      ((by kshore [r.l.step_pos] : step θ ≤ 10 * step θ).trans r.l.ward_size))
  obtain ⟨f, patch, deep⟩ := p.paid z bad far i lt y marked sy
  apply bad
  apply patch.openSea z bz
  have adv := deep.trans (patch.chart.lip sy bz)
  exact pos_of_lt_add_left (((mul_le_mul_of_nonneg_left near
    (inv_pos.mpr r.l.stroke_pos).le).trans_lt r.l.covers).trans_le adv)

theorem Patch.works (p : r.RoutePlan c) {f : KV 4 → K}
    (b : r.Patch c z f) (d : Cart.size (x-z) ≤ 4 * step θ)
    (active : 0 ≤ f x)
    {w : KV 4} (small : Cart.size w ≤ 1)
    (slope : ∀ y ∈ ward g z, stroke g ≤ difZ f y w) :
    r.v.Works x (step θ • w) := by
  refine b.chart.works ?_ small (inv_pos.mpr r.l.stroke_pos).le
    r.l.throttle slope active b.openSea (fun y i h =>
      p.home (b.claim _ i ((?_: step θ ^ 2 ≤ step θ * stroke g).trans h)))
  · intro y hy
    change Cart.size (y-x) ≤ 2 * step θ at hy
    exact (size_leg z x y).trans (le_trans (by kshore [hy, d, r.l.step_pos]) r.l.ward_size)
  · rw [sq]
    exact mul_le_mul_of_nonneg_left r.l.paid r.l.step_pos.le

end Reef
end

/-!
# Lantern: routes at dawn

Geometric construction of reservoirs at dawn (ADS rgeo, rell).
Reserve a port at very low level (also satellite ports). Then at
each stage:

1. Use stellar cones to go home in the low-level region.
2. In an aperture descend to this region by vertical trails,
   allowed at stages where we can use an earlier short-chord layer.
3. This opens a dock for the relay layers. In the relay we will
   follow lanes to this dock.

We must respect commitments including a higher or polar chamber,
so add quantitative parameters tracking when we're under and away
from the chamber. Similarly we have to keep the aperture descent
inside the aperture at a certain rung; we might have to stay on a
layer until we have descended to very low level. We get separation
from commitments using scores; this enables pooling to form the
actual reservoirs.
-/

open Ultra ZoomCalc Canals Set AxK D T.Glide

variable [Request] [Design] [Block]

section
variable [Zoom]

/-- More precise setup at dawn, including credit for aperture
descents from relay lanes as well as taper points. -/
structure Lantern (g : Hall K) (d : Dial K) (θ : K) (thru : ℤ → KV 4 → K) where
  l : Locale g θ
  w : ℝ
  regular : g.ann.Regular w
  diam_pos : 0 < d.Ldiam
  diam_small : 100 * d.Ldiam ≤ d.Hdiam
  width : 100 * d.Hdiam ≤ g.ann.a * g.ann.near
  chart_size : 1000 * d.Hdiam ≤ g.ann.a * g.h
  ground : d.Hdiam ≤ g.d ^ s 579.6
  aperture : 0 < d.Δ
  clearance : 100 * K.sqrt θ < g.ann.len
  fee : 100 * K.sqrt θ / g.ann.len ≤ d.Δ
  calm {x y} : Cart.size (y-x) ≤ K.sqrt θ →
    |g.level y - g.level x| ≤ 0.001 * d.Ldiam ∧ |g.off y - g.off x| ≤ 0.01
  through_low {x i} : 0 ≤ i → g.level x ∈ Icc (-0.2 * d.Ldiam) (0.75 * d.Ldiam) →
    d.Admit g.ann 220 x → 18 ≤ thru i x
  through_high {x i} : 2 ≤ i → g.level x ∈ Icc (-0.2 * d.Ldiam) (0.75 * d.Hdiam) →
    d.Admit g.ann 370 x → 18 ≤ thru i x
  mono {i j} : i ≤ j → ∀ x, thru i x ≤ thru j x
  p : K
  grain : p ∈ Icc g.d 0.001
  crest : KV 4 → K
  lip (x y) : g.s * |crest x - crest y| ≤ 0.01 * Cart.size (x-y)
  crest_range (x) : crest x ∈ Icc 0.115 0.245
  mild_crest : Mild crest
  mild_level : Mild g.level
  mild_off : Mild g.off
  mild_thru (i : ℤ) : i ≤ 8 → Mild (thru i)

namespace Lantern

variable {g : Hall K} {d : Dial K} {θ : K} {thru : ℤ → KV 4 → K} (a : Lantern g d θ thru)
  {x y : KV 4}

/-- Protected chamber eligibility. -/
def Allowed (upper : Set (KV 4)) : Prop :=
  ∀ x ∈ upper, |srad x - 3| ≤ 0.2 →
    cylrad x ≤ 0.626 * a.p * srad x ∨ a.crest x - g.R x ≤ g.d ^ s 264

structure Inner (x : KV 4) : Prop where
  shell : |srad x - 3| ≤ 0.1
  latitude : 0.63 * a.p * srad x ≤ cylrad x
  height : g.d ^ s 262 ≤ a.crest x - g.R x

/-- Admission to waste, provisional test. Away from the low
level ports, uses both a footprint score and (for moderate
positive or tiny negative levels) an aperture test. -/
def paid (g : Hall K) (d : Dial K) (f : KV 4 → K) (x : KV 4) : Prop :=
  g.level x ≤ -0.002 * d.Ldiam ∨ 0.85 ≤ g.off x ∨
    (18 ≤ f x ∧ (2.2 * d.Ldiam ≤ g.level x ∨
      (|g.level x| ≤ d.Hdiam ∧ d.Admit g.ann 250 x)))

def harbor (g : Hall K) : Set (KV 4) :=
  {x | g.level x ≤ -wide g ∨ 1.5 ≤ g.off x}

def pond (i : ℤ) : Set (KV 4) := {x | a.Inner x ∧ paid g d (thru i) x}

abbrev v (i : ℤ) : Voyage := a.l.voyage (a.pond i) (a.pond i) (harbor g)

include a

theorem broad : d.Hdiam ≤ 0.1 * wide g := by
  unfold wide
  kshore [a.width, a.regular.near_small * a.regular.a.pos, a.diam_small, a.diam_pos]

theorem wide_pos : 0 < wide g := by
  kshore [a.diam_small, a.diam_pos, a.broad]

theorem p_pos : 0 < a.p := a.l.half.1.trans_le a.grain.1

theorem tiny_point (pitch : K) (small : |g.ann.x pitch| ≤ d.Hdiam) :
    g.ann.Near pitch := by
  have h : |pitch - g.ann.pdag| ≤ 0.01 * g.ann.near := by
    apply le_of_mul_le_mul_left _ a.regular.a.pos
    rw [← abs_of_pos a.regular.a.pos, ← abs_mul, abs_of_pos a.regular.a.pos]
    unfold Ann.x at small
    kshore [small, a.width]
  unfold Spine.Near
  kshore [h, a.regular.pdag, a.regular.quiet_small, a.regular.near.pos]

theorem in_band {q : KV 4} (h : |g.ann.x (q 2)| ≤ d.Hdiam) : q ∈ g.ann.band :=
  a.regular.near_wide (a.tiny_point _ h)

/-! ## Apertures -/

omit [Request] [Design] [Block] a in
private theorem turn {r t Y Y' : K}
    (h : d.Ap g.ann t Y) (gap : |Y' - Y| ≤ (t-r)*d.Δ) :
    d.Ap g.ann r Y' := by
  rcases h with h|⟨i, v, m, H⟩
  · exact Or.inl h
  · right
    refine ⟨i, v, m, fun u hu => ?_⟩
    specialize H u hu
    unfold Dial.edge at H ⊢
    kshore [H, gap]

theorem widen {r t : K} (rt : r ≤ t) (h : d.Admit g.ann t x) :
    d.Admit g.ann r x :=
  let ⟨_, w, e, p⟩ := h
  ⟨_, w, e, turn p (by
    rw [sub_self, abs_zero]
    exact mul_nonneg (sub_nonneg.mpr rt) a.aperture.le)⟩

/-- We can separate deep aperture points even though the
definition of aperture allows a halo. -/
theorem strip_apart [VisorTheory] :
    Apart {x | |g.level x| ≤ d.Hdiam ∧ d.Admit g.ann 250 x}
      {x | ¬ d.Admit g.ann 240 x} := by
  obtain ⟨p, pay⟩ := exists_low a.aperture.ne'
  have pos : 0 < max p 1 := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨φ, v⟩ := VisorTheory.visor a.regular pos a.aperture (pay.mono (le_max_left ..))
    (by norm_num : (0:K) ≤ 240)
  obtain ⟨β, b⟩ := VisorTheory.drape a.regular pos.le v.uniform v.range v.turn v.rev
  have mild : Mild β := ⟨b.uniform.lifts, fun _ _ => b.time .., b.rot, b.rev⟩
  refine (Apart.via mild zero_lt_one ?_ ?_).symm
  · intro x bad
    by_contra! p
    obtain ⟨q, w, rfl⟩ := a.regular.onto (b.support p.ne')
    exact bad ⟨q, w, rfl, v.support (p.trans_le (b.mul q w)).ne'⟩
  · rintro x ⟨low, i⟩
    obtain ⟨q, w, rfl, h⟩ := a.widen (by norm_num : (240:K)+1 ≤ _) i
    have near := a.tiny_point _ low
    rw [a.regular.pitch_chart w] at near
    rw [b.near q near, v.on h]

/-! ## Separation -/

variable {upper : Set (KV 4)}

theorem chamber_apart [AxK.Theory] (h : a.Allowed upper) :
    Apart {x | a.Inner x} upper := by
  apply Apart.symm
  apply Apart.cases (fun x => |srad x - 3| ≤ 0.2)
  · apply Apart.cases (fun x => cylrad x ≤ 0.626 * a.p * srad x)
    · have gap : 0 < 0.004 * a.p := mul_pos (by norm_num) a.p_pos
      apply Apart.via (Mild.cylrad.sub ((Mild.const (0.626 * a.p)).mul Mild.srad)) gap
        (fun _ i => sub_nonpos.mpr i.2)
      intro x i
      change a.Inner x at i
      have rad : 1 ≤ srad x := by kshore [i.shell]
      kshore [rad * a.p_pos, i.latitude]
    · have gap : g.d ^ s 264 < g.d ^ s 262 := by ksolve (dial := a.l.half) []
      have mild : Mild g.R := by
        have : g.R = fun x => (srad x - 3) * (g.s)⁻¹ :=
          funext fun x => (r_eq g x).trans (div_eq_mul_inv ..)
        rw [this]
        exact (Mild.srad.sub (.const _)).mul (.const _)
      exact Apart.via (a.mild_crest.sub mild) gap
        (fun _ i => (h _ i.1.1 i.1.2).resolve_left i.2) (fun _ i => Inner.height i)
  · exact (Apart.via (Mild.srad.sub (.const 3)).abs (by norm_num : (0.1:K) < 0.2)
      (fun _ i => Inner.shell i) (fun _ i => le_of_not_ge i.2)).symm

abbrev prev (j : Year.Rank) : ℤ := (j.val : ℤ) - 1

theorem pond_apart [AxK.Theory] [VisorTheory] (h : a.Allowed upper)
    {j : Year.Rank} (hj : j ≤ 9) :
    Apart (a.pond (prev j)) (Admit g d thru upper j) := by
  let f := thru (prev j)
  let U := {x | g.off x ≤ 0.8 ∧ -0.001 * d.Ldiam ≤ g.level x ∧
    (f x ≤ 17.5 ∨ (g.level x ≤ 2.1 * d.Ldiam ∧ ¬ d.Admit g.ann 240 x))}
  change Apart _ (upper ∪ U)
  refine ((a.chamber_apart h).mono (fun _ i => i.1) (Subset.refl _)).right ?_
  suffices h : Apart {x | paid g d f x} U from h.mono (fun _ i => i.2) (Subset.refl U)
  change Apart ({x | g.level x ≤ -0.002 * d.Ldiam} ∪ ({x | 0.85 ≤ g.off x} ∪
    {x | 18 ≤ f x ∧ (2.2 * d.Ldiam ≤ g.level x ∨
      (|g.level x| ≤ d.Hdiam ∧ d.Admit g.ann 250 x))})) U
  refine Apart.union (Apart.via a.mild_level
    (by kshore [a.diam_pos] : -0.002 * d.Ldiam < -0.001 * d.Ldiam)
    (fun _ i => i) (fun _ i => i.2.1))
    (Apart.union ((Apart.via a.mild_off (by norm_num : (0.8:K) < 0.85)
      (fun _ i => i.1) (fun _ i => i)).symm) ?_)
  change j.val ≤ 9 at hj
  apply Apart.symm
  apply Apart.cases (fun x => f x ≤ 17.5)
  · have mild := a.mild_thru (prev j) (by unfold prev; omega)
    exact Apart.via mild (by norm_num : (17.5:K) < 18) (fun _ i => i.2) (fun _ i => i.1)
  apply Apart.symm
  apply Apart.cases (fun x => 2.2 * d.Ldiam ≤ g.level x)
  · apply Apart.symm
    exact Apart.via a.mild_level (by kshore [a.diam_pos] : 2.1 * d.Ldiam < 2.2 * d.Ldiam)
      (fun _ i => (i.1.2.2.resolve_left i.2).1) (fun _ i => i.2)
  · exact a.strip_apart.mono
      (fun _ i => i.1.2.resolve_left i.2) (fun _ i => (i.1.2.2.resolve_left i.2).2)

theorem anti {j k : Year.Rank} (jk : j ≤ k) :
    Admit g d thru upper k ⊆ Admit g d thru upper j :=
  fun _ i => i.imp_right fun ⟨h, v, w⟩ => ⟨h, v, w.imp_left
    (le_trans (a.mono (sub_le_sub_right (Int.ofNat_le.mpr jk) _) _))⟩

/-! ## Star paths -/

open Voyage

variable [AxK.Theory] (i : ℤ)

theorem inner (c : Close g x) : a.Inner x := by
  have sh := a.l.close_shell c
  refine ⟨sh.trans (by norm_num), ?_, ?_⟩
  · have big : 1 ≤ cylrad x := by
      ksolve [sh, c.low.trans a.l.cool, cylrad_nonneg x, srad_sq' x]
    kshore [a.grain.2, a.p_pos, (abs_le.mp sh).2 * a.p_pos, big]
  · ksolve (dial := a.l.half) [c.radial, (a.crest_range x).1]

theorem main_clear (h : g.level x ≤ -0.004 * d.Ldiam) : (a.v i).clear x := by
  intro y near
  have bound : g.level y ≤ -0.002 * d.Ldiam := by
    kshore [(a.calm near).1, h, a.diam_pos]
  exact ⟨a.inner (a.l.main (by kshore [bound, a.diam_pos, a.wide_pos])), Or.inl bound⟩

variable [GenericAPI.SizeTheory] [StairTheory]

theorem main_home (h : g.level x ≤ -0.004 * d.Ldiam) : (a.v i).home x 1 :=
  home_star (a.l.star (-0.004 * d.Ldiam) (by kshore [a.broad, a.diam_small, a.diam_pos]))
    (sq_nonneg _) (a.l.clip.trans a.l.step_h)
    (fun _ h => a.main_clear i (le_of_lt h)) (fun _ h => Or.inl h) h (a.main_clear i h)

theorem sat_home (h : 0.9 ≤ g.off x) : (a.v i).home x 1 := by
  have c {z} (h : 0.9 ≤ g.off z) : (a.v i).clear z := by
    intro y near
    have bound : 0.85 ≤ g.off y := by kshore [(a.calm near).2, h]
    exact ⟨a.inner (a.l.sat (by kshore [bound])), Or.inr (Or.inl bound)⟩
  exact home_star (a.l.satellite 0.9 (by norm_num)) (sq_nonneg _) (a.l.clip.trans a.l.step_h)
    (fun _ h => c (le_of_lt h)) (fun _ h => Or.inr h) h (c h)

/-! ## The pocket descent -/

omit [AxK.Theory] [StairTheory] in
private theorem persist {r : K} (ap : d.Admit g.ann r x)
    (near : Cart.size (y-x) ≤ K.sqrt θ) (low : |g.level y| ≤ d.Hdiam) :
    d.Admit g.ann (r-1) y := by
  obtain ⟨q, w, rfl, p⟩ := ap
  obtain ⟨u, wu, e, b⟩ := a.regular.branch_near (K.sqrt θ) w
    (show y ∈ g.ann.tube from a.regular.near_wide (a.tiny_point _ low))
    (fun j => (Compass.comp (y - g.ann.chart q) j).trans near) a.clearance
  refine ⟨u, wu, e, turn p ?_⟩
  rw [← mul_sub, abs_mul, abs_of_pos a.regular.a.pos, sub_sub_cancel, one_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) a.regular.a_le).trans ((b 3).trans a.fee)

omit [StairTheory] in
private theorem dock_clear {r H : K} (h : H ∈ Icc d.Ldiam d.Hdiam) (rung : 251 ≤ r)
    (through : ∀ x, g.level x ∈ Icc (-0.2 * d.Ldiam) (0.75 * H) →
      d.Admit g.ann (r-1) x → 18 ≤ thru i x)
    (low : g.level x ∈ Icc (-0.1 * d.Ldiam) (0.65 * H))
    (ap : d.Admit g.ann r x) :
    (a.v i).clear x := by
  intro y near
  have hy : g.level y ∈ Icc (-0.2 * d.Ldiam) (0.75 * H) := by
    kshore [(a.calm near).1, low, h.1, a.diam_pos]
  have bound : |g.level y| ≤ d.Hdiam := by kshore [hy, h, a.diam_pos]
  have stay := a.persist ap near bound
  exact ⟨a.inner (a.l.main ((le_abs_self _).trans (bound.trans a.broad))),
    Or.inr (Or.inr ⟨through y hy stay, Or.inr ⟨bound, a.widen (by kshore [rung]) stay⟩⟩)⟩

omit [StairTheory] [AxK.Theory] in
private theorem by_chart (q dir : KV 4)
    (size : 100 * Cart.size dir ≤ g.h)
    (band : ∀ t ∈ Icc (0:K) 1, q + t • dir ∈ g.ann.band)
    (safe : ∀ t ∈ Icc (0:K) 1, (a.v i).clear (g.ann.chart (q + t • dir))) :
    Trail g.h (a.v i).clear (g.ann.chart q) (g.ann.chart (q+dir)) 1 := by
  refine .single ⟨zero_lt_one, fun t => g.ann.chart (q + t • dir),
    by simp only [zero_smul, add_zero], by simp only [one_smul], fun _ h => safe _ h,
    a.regular.chart_reg.lifts.comp ((LiftsOn.const q).add (LiftsOn.id.smul (.const dir)))
      (fun _ h => band _ h), ?_⟩
  intro s hs t ht
  have speed : Cart.size (g.ann.chart (q+t • dir) - g.ann.chart (q+s • dir)) ≤ |t-s| * g.h := by
    have b := a.regular.chart_lip _ (band _ ht) (band _ hs)
      (fun j => Compass.comp ((q+t • dir)-(q+s • dir)) j)
    rw [add_sub_add_left_eq_sub, ← sub_smul, Cart.size_smul, mul_left_comm] at b
    exact Compass.size_le (mul_nonneg (abs_nonneg _) a.l.h_pos.le)
      (fun j => (b j).trans (mul_le_mul_of_nonneg_left size (abs_nonneg _)))
  rw [map_one, one_mul]
  have sh := sqrt_small (Ioc_subset_Icc_self a.l.good)
  have le := sh.2.trans (sqrt_small ⟨K.sqrt_nonneg _, sh.1⟩).2
  exact ⟨speed.trans (mul_le_of_le_one_right (abs_nonneg _) a.l.good.2), fun _ _ =>
    speed.trans (mul_le_mul_of_nonneg_left le (abs_nonneg _))⟩

omit [AxK.Theory] [GenericAPI.SizeTheory] [StairTheory] in
private theorem chart_level {q : KV 4} (h : q ∈ g.ann.band) :
    g.level (g.ann.chart q) = g.ann.x (q 2) :=
  congrArg g.ann.x (a.regular.pitch_chart h)

private theorem dock {r H : K} (h : H ∈ Icc d.Ldiam d.Hdiam) (rung : 251 ≤ r)
    (through : ∀ x, g.level x ∈ Icc (-0.2 * d.Ldiam) (0.75 * H) →
      d.Admit g.ann (r-1) x → 18 ≤ thru i x)
    (low : g.level x ∈ Icc (-0.1 * d.Ldiam) (0.65 * H))
    (ap : d.Admit g.ann r x) :
    (a.v i).home x 1e5 := by
  obtain ⟨q, w, rfl, p⟩ := ap
  rw [a.chart_level w] at low
  let D := g.ann.x (q 2) - (-0.1 * d.Ldiam)
  let dir : KV 4 := Pi.single 2 (-(D/g.ann.a))
  have ns := a.regular.a.pos
  have Dpos : 0 ≤ D := sub_nonneg.mpr low.1
  have eq (t : K) :
      g.ann.x ((q+t • dir) 2) = g.ann.x (q 2) - t*D := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, show dir 2 = _ from Pi.single_eq_same _ _]
    unfold Ann.x
    kshore (units := [ns])
  have low' (t : K) (ht : t ∈ Icc 0 1) :
      g.ann.x ((q+t • dir) 2) ∈ Icc (-0.1 * d.Ldiam) (0.65 * H) := by
    rw [eq]
    exact ⟨le_sub_comm.mp (mul_le_of_le_one_left Dpos ht.2),
      (sub_le_self _ (mul_nonneg ht.1 Dpos)).trans low.2⟩
  have band t ht := a.in_band (q := q + t • dir)
    (by kshore [low' t ht, h, a.diam_pos])
  refine (head (a.by_chart i q dir ?_ band ?_) (a.main_home i ?_)).raise (by norm_num)
  · have b : Cart.size dir ≤ D/g.ann.a := by
      apply Compass.size_le (div_nonneg Dpos ns.le)
      intro j
      by_cases e : j = 2
      · rw [e, show dir 2 = _ from Pi.single_eq_same _ _, abs_neg,
          abs_of_nonneg (div_nonneg Dpos ns.le)]
      · rw [show dir j = 0 from Pi.single_eq_of_ne e _, abs_zero]
        exact div_nonneg Dpos ns.le
    unfold D at b
    kshore (units := [ns]) [a.chart_size, b, low.2, h, a.diam_pos]
  · intro t ht
    refine a.dock_clear i h rung through (by rw [a.chart_level (band t ht)]; exact low' t ht)
      ⟨_, band t ht, rfl, ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, show dir 3 = 0 by simp [dir], smul_zero, add_zero]
    exact p
  · rw [← one_smul K dir, a.chart_level (band _ (right_mem_Icc.mpr zero_le_one)), eq,
      one_mul, sub_sub_cancel]
    kshore [a.diam_pos]

theorem dock_low (hi : 0 ≤ i)
    (low : g.level x ∈ Icc (-0.1 * d.Ldiam) (0.65 * d.Ldiam))
    (ap : d.Admit g.ann 270 x) :
    (a.v i).home x 1e5 :=
  a.dock i ⟨le_rfl, by kshore [a.diam_small, a.diam_pos]⟩ (by norm_num)
    (fun _ l p => a.through_low hi l (a.widen (by norm_num) p)) low ap

theorem dock_high (hi : 2 ≤ i)
    (low : g.level x ∈ Icc (-0.1 * d.Ldiam) (0.65 * d.Hdiam))
    (ap : d.Admit g.ann 410 x) :
    (a.v i).home x 1e5 :=
  a.dock i ⟨by kshore [a.diam_small, a.diam_pos], le_rfl⟩ (by norm_num)
    (fun _ l p => a.through_high hi l (a.widen (by norm_num) p)) low ap

/-! ## The relay lanes -/

omit [StairTheory] [AxK.Theory] in
/-- Clearance at a deep point in a relay lane.
Uses some spatial thickness with respect to the through score. -/
theorem jewel
    (level : 0.45 * d.Hdiam ≤ g.level x)
    (shell : |srad x - 3| ≤ 0.01)
    (latitude : 0.639 * a.p * srad x ≤ cylrad x)
    (height : g.R x ≤ a.crest x - g.d ^ s 260)
    (deep : ∀ y ∈ cube x (K.sqrt θ), 18 ≤ thru i y) :
    (a.v i).clear x := by
  intro y near
  refine ⟨⟨?_, ?_, ?_⟩, Or.inr <| Or.inr ⟨deep y near, Or.inl (by
    kshore [(a.calm near).1, level, a.diam_small, a.diam_pos])⟩⟩
  · kshore [shell, near.trans (a.l.clip.trans a.l.step_small), Compass.srad_lip y x]
  · have r := abs_le.mp (Compass.srad_lip y x)
    have tiny : Cart.size (y-x) ≤ 0.0001 * a.p :=
      (near.trans a.l.clip).trans (by
        -- g.d may be 1/2, but the exponent is huge.
        have b : g.d ^ s 400 ≤ g.d := pow_le_of_le_one a.l.half.1.le
          (a.l.half.2.trans (by norm_num)) (s_pos (by decide)).ne'
        ksolve (dial := a.l.half) [b.trans a.grain.1, a.l.step_le])
    kshore [(abs_le.mp shell).1 * a.p_pos, latitude, tiny,
      r.2 * a.p_pos, a.grain.2 * Cart.size_nonneg (y-x), Compass.cylrad_lip y x]
  · have gap : 4 * Cart.size (y-x) ≤ (g.d ^ s 260 - g.d ^ s 262) * g.s := by
      ksolve (dial := a.l.half) [near.trans (a.l.clip.trans a.l.step_le), a.l.thin.1]
        with [a.l.scales]
    have lip := a.lip y x
    rw [← abs_of_pos a.l.s_pos, ← abs_mul] at lip
    apply le_of_mul_le_mul_left _ a.l.s_pos
    kshore [height * a.l.s_pos, gap, lip, a.l.radius_eq x, a.l.radius_eq y,
      Compass.srad_lip y x, Cart.size_nonneg (y-x)]

omit [GenericAPI.SizeTheory] [StairTheory] [AxK.Theory] in
private theorem harbor_small (hx : x ∈ harbor g) : |srad x - 3| < K.real 0.34 := by
  have c : Close g x := by
    rcases hx with h|h
    · exact a.l.main (by kshore [h, a.wide_pos])
    · exact a.l.sat (by kshore [h])
  kshore [a.l.close_shell c]

theorem harbor_home (hx : x ∈ harbor g) : (a.v i).home x 1 := by
  rcases hx with h|h
  · exact a.main_home i (by kshore [h, a.broad, a.diam_small, a.diam_pos])
  · exact a.sat_home i (by kshore [h])

end Lantern
end

/-! ## Bank for dawn -/

open Room Room.Station

variable [Forecast] [Backdrop] [Silo.Vista]
  {g : Hall K} {d : Dial K} {thru : ℤ → KV 4 → K}

namespace Lantern

variable (a : Lantern g d (K.of Station.clearance) thru)
include a

omit [Forecast] [Backdrop] [Silo.Vista] in
private theorem safe : Apart (harbor g) (buried g)ᶜ := by
  change Apart ({x | g.level x ≤ -wide g} ∪ {x | 1.5 ≤ g.off x}) _
  apply Apart.union
  · exact Apart.via a.mild_level (by kshore [a.wide_pos] : -wide g < -0.9 * wide g)
      (fun _ h => h) (fun _ h => le_of_not_ge fun e => h (Or.inl e))
  · apply Apart.symm
    exact Apart.via a.mild_off (by norm_num : (1.2:K) < 1.5)
      (fun _ h => le_of_not_ge fun e => h (Or.inr e)) (fun _ h => h)

theorem bank [AxK.Theory] [GenericAPI.SizeTheory] [StairTheory] [VisorTheory]
    {upper : Set (KV 4)} (hi : a.Allowed upper)
    (speed : g.h = K.of h) (stores : Stores g dawnGround)
    {taper : Year.Rank → Set (KV 4)} {pipe : Banks.Pipe}
    (sound : pipe.Sound)
    (ends : ∀ j ≤ 9, taper j ⊆ served (a.v (prev j)))
    (exit : strip pipe ⊆ served (a.v (prev 9))) :
    ∃ bank, Bond g (Admit g d thru upper) taper pipe bank := by
  refine day_bond _ _ _ _ sound (fun j => a.v (prev j)) _
    (fun _ => speed) (fun _ => rfl) (fun _ => Subset.refl _)
    (fun _ => a.harbor_small) a.safe (fun jk _ => a.anti jk) ?_
    (fun _ hj => a.pond_apart hi hj) stores.region ?_ ?_ ends exit
  · intro j _ x sea; kshore [sea.1.shell]
  · intro x i
    refine ⟨a.l.disk_low stores a.wide_pos.le i, fun y k => ?_⟩
    have port : y ∈ harbor g := (stores.disk _ i _ k).symm
    exact ⟨port, 1, a.harbor_home _ port⟩
  · intro x i
    refine ⟨1, ?_⟩
    rcases stores.source i with h|h
    · exact a.sat_home _ (by kshore [h])
    · exact a.main_home _ (by kshore [h, a.ground, a.diam_small, a.diam_pos])

end Lantern

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty
