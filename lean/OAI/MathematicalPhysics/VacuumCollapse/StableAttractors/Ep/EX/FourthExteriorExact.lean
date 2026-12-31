module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorGround
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorSingle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Clip
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewAccess
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlur
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondECapAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyRegularity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriodExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.JetPds

/-!
# Anchored solution of the slow exterior equations

Cf. EXLow.3 and EXVac.1–2.
Use Cauchy evolution and finite memory in the annulus; in the exterior
use stabilization with actuators in the tail. The stabilization is for
the *limit* wave operator (our anchor); it then suffices to keep those
very channels for the actual wave.

## Organization

For use both in the low-frequency construction and in recovering its
vacuum constraints, we separate the finite-order and smoothing
steps. Everything here assumes the marker geometry estimates when needed;
it does not import their proofs.

* Periodic solver spec `Exact`, descent of supports, etc.
* Cone collars from the geometric marker estimates.
* Finite memory in the annulus (maturation on overlapping slabs).
* Exact annulus solution by Cauchy evolution.
* Exact exterior solution by stabilization.
* Anchoring (actuating at a distance from the post-marker horizon).
* Anchor verification at station and host.
* Slow solution by smoothing (cost/precision tradeoff).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Price

open Cyl
open Wave hiding tube
open Fourth.Twin Set Filter
open scoped Real Topology

/-!
## Periodic solver for low inputs

Here we set up what is needed before smoothing. Though `m` is finite
(a high order, but below `J`), we get solutions which are exact in
a neighborhood, supported precisely, and controlled through `m`.
-/

variable {ι : Type} [Fintype ι]

/-- Exact finite order solver for a medium. -/
@[expose] public def Exact [Epoch] (m : ℕ) (s : Side) (L : ℋ (LinearEq ι)) : Prop :=
  ∀ (a b T : ℋ ℝ),
    Ev (a ∈ Icc 0.25 60) →
    Cv b 0 →
    Ev (∃ n : ℕ, n > 0 ∧ T = n * Δ) →
    ∀ f : ℋ (Field4 ι),
      Ev (PerX T f ∧ StartsX s a f) →
      (∃ d, (View.all H _).Low (m+20) d f) →
    ∃ u : ℋ (Field4 ι),
      Ev (PerX T u ∧ StartsX s a u ∧
        ∀ x ∈ zoneX s 0.2 b, single L u =ᶠ[𝓝 x] f) ∧
      ∀ j, 2 ≤ j → j ≤ m → ∀ d,
        (View.all H _).Low (j+20) d f → (View.all H _).Low j d u

/-! ### Finite speed

For our cylinders it is convenient to work entirely with homogeneous
solutions on neighborhoods (arranging even at the incoming rim of
the exterior for the solution to extend homogeneously by zero).
Then support descends. A handful of clocks suffice to expel it on
the domains where uniqueness is needed.
-/

section
variable {x : X 4}

lemma periodic_tsupp {T : ℝ} {E : Type} [Zero E] {f : X 4 → E} (hf : Periodic f T) :
    Periodic (fun x => x ∈ tsupport f) T :=
  Periodic.closure_mem (hf.comp (· ≠ 0))

/-- Silence up to any level of a periodic height, if at all possible
support points up to that level:
* the equation holds locally,
* the height is temporal,
* the support is locally within the cylinder. -/
public lemma silence {T : ℝ} (hT : 0 < T) (L : LinearEq ι) {u : Field4 ι}
    (hp : Periodic u T)
    {f : X 4 → ℝ} (hf : Continuous f) (hfp : Periodic f T)
    (hx : x ∈ tube 1)
    (test : ∀ y ∈ tube 1, y ∈ tsupport u → f y ≤ f x →
      (∀ᶠ z in 𝓝 y, Hom L u z) ∧ ClockAt (L y).p.metric f y ∧
      tube 1 ∈ 𝓝[tsupport u] y) :
    u x = 0 := by
  by_contra h
  have hxu := subset_tsupport u h
  have per : Periodic (fun y => y ∈ tube 1 ∩ tsupport u) T := by
    intro y
    simp only [mem_inter_iff, tube_time, periodic_tsupp hp y]
  have pc := (PeriodCompact.tube hT 1).subset inter_subset_left
    ((tube_closed 1).inter (isClosed_tsupport u)) per
  obtain ⟨y, ⟨hy, hs⟩, lo⟩ := pc.exists_isMinOn ⟨x, hx, hxu⟩ hfp hf.continuousOn
  obtain ⟨eq, time, near⟩ := test y hy hs (lo ⟨hx, hxu⟩)
  apply (descends hs eq).noTop _ time.1 time.2
  filter_upwards [near, self_mem_nhdsWithin] with z hz hs
  exact lo ⟨hz, hs⟩

end

/-!
## Cone collars in exterior cylinders

The clocks used in both exact solvers are consequences of the geometric
marker speed estimates, stable in the indicated metric neighborhood.
-/

section
variable {g : Mat 4} {f : X 4 → ℝ} {x : X 4}

theorem future_speed_pos (ht : Temporal g)
    (h : ∀ v : X 4, v 0 = 1 → Future g dtCov v → 0 < fderiv ℝ f x v) {v : X 4}
    (hv : Future g dtCov v) (hne : v ≠ 0) : 0 < fderiv ℝ f x v := by
  have ha : 0 < v 0 := by simpa using ht.dot_pos hv hne
  have := h ((v 0)⁻¹ • v) (inv_mul_cancel₀ ha.ne') (hv.smul (inv_nonneg.mpr ha.le))
  rw [map_smul, smul_eq_mul] at this
  exact pos_of_mul_pos_right this (inv_nonneg.mpr ha.le)

public theorem clock_of_speed (ht : Temporal g) (hf : CAt 1 f x)
    (h : ∀ v : X 4, v 0 = 1 → Future g dtCov v → 0 < fderiv ℝ f x v) : ClockAt g f x := by
  refine ⟨hf, ht.isTime_iff.mpr fun v hv hne => ?_⟩
  rw [dotProduct_comm]
  have := future_speed_pos ht h hv hne
  rw [fderiv_eq_sum] at this
  exact this

end

section
variable [Epoch] [Cur]

@[expose] public section

/-- The principal coefficient comes from a metric in the marker comparison window. -/
def Cone (s : Side) (p : WP) (x : X 4) : Prop :=
  ∃ g, Temporal g ∧ dist g (station.G s x) ≤ widthX^12 ∧ p = wpOf g

/-- Echo-periodic medium in the cone collar, with regularity
and local hyperbolicity. -/
structure Collar (k : ℕ) (s : Side) (L : LinearEq ι) : Prop where
  periodic : Periodic L Δ
  reg : COn k L (tube 1)
  cone (x) : x ∈ tube 1 → Cone s (L x).p x
  hyper (x) : x ∈ tube 1 → ∀ᶠ y in 𝓝 x, Hyper L y

end

variable {s : Side} {p : WP} {x : X 4} {C : ℝ}

theorem Cone.good (h : Cone s p x) : p.Good := by
  obtain ⟨g, ht, _, rfl⟩ := h
  exact ht.wpOf_good

theorem Cone.speed (h : Cone s p x)
    (mk : MarkerPointX C) (hx : x ∈ tube 1)
    (v : X 4) (hv : v 0 = 1) (hf : Future p.metric dtCov v) : SpeedX C s x v := by
  obtain ⟨g, ht, hd, rfl⟩ := h
  exact mk.speed s x g v hx hd ht hv (ht.wpOf_future.mp hf)

public theorem Cone.pre (h : Cone s p x)
    (mk : MarkerPointX C) (hw : 0 < widthX) (hx : x ∈ tube 1)
    (hs : 0.15 ≤ startX s x) (hp : postX s x ≤ -widthX) :
    ClockAt p.metric (postX s) x :=
  clock_of_speed h.good.temporal
    ((mk.post_reg s x trivial).of_le (by simp))
    fun v hv hf => (pow_pos hw 2).trans_le ((h.speed mk hx v hv hf).pre hs hp)

end

/-!
## Finite memory in the annulus

There are two times: coordinate time for solving the wave equation;
a periodic height bounding the duration of past dependence once the
zero incoming support condition is imposed. This section proves
maturation of Cauchy solutions computed from sufficiently early
zero data. We work through a fixed-radius cylinder with a little
spare room in which the equation holds.
-/

/-- A little within equation radius (0.99); beyond solution radius (0.97). -/
def core : Set (X 4) := tube 0.985

lemma core_one {x : X 4} (hx : x ∈ core) : x ∈ tube 1 :=
  (tube_mem.mp hx).trans (by norm_num)

lemma core_compact (l r : ℝ) :
    IsCompact {x | x ∈ core ∧ x 0 ∈ Icc l r} := by
  apply (slab_compact (isCompact_Icc : IsCompact (Icc l r))).of_isClosed_subset
  · exact (tube_closed _).inter (isClosed_Icc.preimage (continuous_apply 0))
  · exact fun _ hx => ⟨core_one hx.1, hx.2⟩

section Memory

variable [Epoch] [Cur]

/-- A duration ramp `h`: nonnegative, bounded by `d`, with
`h(x) − time(x)` still strictly increasing near the support. -/
structure Ramp (L : LinearEq ι) (h : X 4 → ℝ) (d : ℝ) : Prop where
  cont : Continuous h
  nonneg (x) : x ∈ core → 0 ≤ h x
  le (x) : x ∈ core → h x ≤ d
  hyper : ∀ x ∈ core, ∀ᶠ y in 𝓝 x, Hyper L y
  clocks (x) : x ∈ core → 0.18 ≤ startX .inner x →
    ClockAt (L x).p.metric (startX .inner) x ∧
    ClockAt (L x).p.metric (fun y => h y - y 0) x

section Basin
variable {C : ℝ} (mk : MarkerPointX C)
include mk

lemma core_low {x : X 4} (hx : x ∈ core) (hs : startX .inner x ≤ 60) :
    core ∈ 𝓝 x := by
  rw [core, ← mem_interior_iff_mem_nhds, tube_interior]
  refine lt_of_le_of_ne (tube_mem.mp hx) fun e => ?_
  have h := mk.apart _ x hs
  rw [(mk.post_overlap x ⟨by rw [e]; norm_num, core_one hx⟩).1, e] at h
  norm_num at h

lemma core_back {x : X 4} (hx : x ∈ core) :
    ∀ᶠ y in 𝓝 x, startX .inner y ≤ startX .inner x → y ∈ core := by
  rcases (tube_mem.mp hx).lt_or_eq with lt | eq
  · filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds lt)] with y hy
    exact fun _ => (show rad y < 0.985 from hy).le
  · have hxo : x ∈ over := ⟨by rw [eq]; norm_num, core_one hx⟩
    have nh : over ∈ 𝓝 x :=
      continuous_rad.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (by rw [eq]; norm_num) (by rw [eq]; norm_num))
    filter_upwards [nh] with y hy
    rw [mk.start_annulus, mk.start_annulus,
      div_le_div_iff_of_pos_right mk.delta_pos]
    have ex := (mk.post_overlap x hxo).1
    have ey := (mk.post_overlap y hy).1
    rw [mk.post_annulus] at ex ey
    intro h
    exact tube_mem.mpr (by price only [ex, ey, h, eq])

lemma start_cont (s : Side) : Continuous (startX s) :=
  continuous_iff_continuousAt.mpr fun x => (mk.start_reg _ x trivial).continuousAt

end Basin

/-- A solution on an open slab, with the zero inlet condition. -/
structure PastSol (L : LinearEq ι) (f : Field4 ι) (a l r : ℝ) (u : Field4 ι) : Prop where
  solves (x : X 4) : rad x < 0.99 → x 0 ∈ Ioo l r →
    CAt 2 u x ∧ single L u x = f x
  inlet (x : X 4) : x ∈ core → x 0 ∈ Ioo l r → startX .inner x < a → u x = 0

variable {L : LinearEq ι} {h : X 4 → ℝ} {d C a l r : ℝ} {f u : Field4 ι}

/-- The zero inlet condition follows from zero Cauchy data. -/
lemma of_cauchy (mk : MarkerPointX C) (rh : Ramp L h d)
    (ha : a ∈ Icc 0.25 60) (hf : StartsX .inner a f)
    (he : ∀ x : X 4, rad x < 0.99 → x 0 ∈ Icc l r →
      CAt 2 u x ∧ single L u x = f x)
    (hz : ∀ x : X 4, x 0 = l → Wave.jet u (pd 0 u) x = 0) :
    PastSol L f a l r u := by
  refine ⟨fun x hx ht => he x hx (Ioo_subset_Icc_self ht), ?_⟩
  intro x xc xt xs
  by_contra xu
  let b := max 0.18 (startX .inner x)
  have ba : b < a := max_lt (lt_of_lt_of_le (by norm_num) ha.1) xs
  let S := closure {y : X 4 | l < y 0 ∧ y ∈ tsupport u}
  let D := {y | y ∈ core ∧ y 0 ∈ Icc l (x 0)} ∩ S ∩ {y | startX .inner y ≤ b}
  have compact : IsCompact D :=
    ((core_compact _ _).inter_right isClosed_closure).inter_right
      (isClosed_le (start_cont mk .inner) continuous_const)
  have xd : x ∈ D :=
    ⟨⟨⟨xc, xt.1.le, le_rfl⟩, subset_closure ⟨xt.1, subset_closure xu⟩⟩,
      (show startX _ x ≤ b from le_max_right _ _)⟩
  obtain ⟨y, ⟨⟨⟨yc, ylo, yhi⟩, ys⟩, ysb⟩, minimal⟩ :=
    compact.exists_isMinOn ⟨x, xd⟩ (continuous_apply 0).continuousOn
  change startX .inner y ≤ b at ysb
  have yl := ysb.trans_lt ba
  have cy := core_low mk yc (yl.le.trans ha.2)
  have hom : ∀ᶠ z in 𝓝 y, l ≤ z 0 → Hom L u z := by
    filter_upwards [cy, rh.hyper y yc,
        (start_cont mk .inner).continuousAt.eventually (gt_mem_nhds yl),
        (continuous_apply 0).continuousAt.eventually
          (gt_mem_nhds (yhi.trans_lt xt.2))] with z zc zh zl zt
    intro hzlo
    have hq := he z ((tube_mem.mp zc).trans_lt (by norm_num))
      ⟨hzlo, (show z 0 < r from zt).le⟩
    exact ⟨zh, hq.1, hq.2.trans (hf z zl)⟩
  have ybot : l < y 0 := by
    refine lt_of_le_of_ne ylo fun e => ?_
    subst l
    exact off_bottom hom (Eventually.of_forall hz) ys
  have yu : y ∈ tsupport u :=
    closure_minimal (fun _ hy => hy.2) (isClosed_tsupport u) ys
  have ep : ∀ᶠ z in 𝓝 y, z ∈ core ∧ l < z 0 :=
    Eventually.and cy ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds ybot))
  have desc := descends yu ((hom.and ep).mono fun z hz => hz.1 hz.2.2.le)
  -- A descent from the minimizing point is too early if it respects
  -- the start cut. If on that face, request descent in start as well.
  have nope : ∀ᶠ z in 𝓝[tsupport u] y, z 0 < y 0 → ¬ startX .inner z ≤ b := by
    filter_upwards [ep.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hz zu zt zl
    exact zt.not_ge (minimal ⟨⟨⟨hz.1, hz.2.le, zt.le.trans yhi⟩,
      subset_closure ⟨hz.2, zu⟩⟩, zl⟩)
  rcases ysb.lt_or_eq with lt | eq
  · apply desc ∅ (by simp)
    have near := (start_cont mk .inner).continuousAt.eventually_lt_const lt
    filter_upwards [nope, near.filter_mono nhdsWithin_le_nhds] with z hz lt d
    exact hz d.1 lt.le
  · have clock := (rh.clocks y yc (eq.symm ▸ le_max_left _ _)).1
    apply desc {startX .inner} (by simpa using clock)
    filter_upwards [nope] with z hz d
    exact hz d.1 ((d.2 _ (Finset.mem_singleton_self _)).le.trans ysb)

/-- Mature solutions agree on a neighborhood when both sufficiently old. -/
lemma mature (mk : MarkerPointX C) (rh : Ramp L h d)
    (ha : a ∈ Icc 0.25 60)
    {v : Field4 ι} {l' r' : ℝ}
    (hu : PastSol L f a l r u) (hv : PastSol L f a l' r' v)
    {x : X 4} (xc : x ∈ core)
    (lo : max l l' + d < x 0) (hi : x 0 < min r r') :
    u =ᶠ[𝓝 x] v := by
  let θ := fun y : X 4 => h y - y 0
  have cont : Continuous θ := rh.cont.sub (continuous_apply 0)
  let D := {y | y ∈ core ∧ y 0 ∈ Icc (max l l') (x 0)} ∩
    tsupport (u - v)
  have compact : IsCompact D := (core_compact _ _).inter_right (isClosed_tsupport _)
  suffices x ∉ tsupport (u - v) from
    (notMem_tsupport_iff_eventuallyEq.mp this).mono fun y hy => sub_eq_zero.mp hy
  intro bad
  have xd : x ∈ D :=
    ⟨⟨xc, by price only [lo, rh.le x xc, rh.nonneg x xc], le_rfl⟩, bad⟩
  obtain ⟨y, ⟨⟨yc, -, yhi⟩, ys⟩, minimal⟩ := compact.exists_isMinOn ⟨x, xd⟩ cont.continuousOn
  have yb : h y - y 0 ≤ h x - x 0 := minimal xd
  have ylo : max l l' < y 0 := by
    price only [yb, lo, rh.nonneg y yc, rh.le x xc]
  have yt : ∀ᶠ z in 𝓝 y, z 0 ∈ Ioo l r ∧ z 0 ∈ Ioo l' r' := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (Ioo_mem_nhds ylo (yhi.trans_lt hi))] with z zt
    exact ⟨⟨(le_max_left _ _).trans_lt zt.1, zt.2.trans_le (min_le_left ..)⟩,
      (le_max_right _ _).trans_lt zt.1, zt.2.trans_le (min_le_right ..)⟩
  have yl : a ≤ startX .inner y := by
    by_contra! lt
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) ys
    filter_upwards [yt, core_low mk yc (lt.le.trans ha.2),
      (start_cont mk .inner).continuousAt.eventually (gt_mem_nhds lt)] with z zt zc zl
    exact sub_eq_zero.mpr ((hu.inlet z zc zt.1 zl).trans (hv.inlet z zc zt.2 zl).symm)
  have hom : ∀ᶠ z in 𝓝 y, Hom L (u-v) z := by
    have y99 : rad y < 0.99 := (tube_mem.mp yc).trans_lt (by norm_num)
    filter_upwards [yt, rh.hyper y yc,
      continuous_rad.continuousAt.eventually (gt_mem_nhds y99)] with z zt zh zr
    obtain ⟨us, ue⟩ := hu.solves z zr zt.1
    obtain ⟨vs, ve⟩ := hv.solves z zr zt.2
    refine ⟨zh, us.sub vs, ?_⟩
    rw [single_sub _ us vs, ue, ve, sub_self]
  have clocks := rh.clocks y yc (le_trans (by norm_num) (ha.1.trans yl))
  -- Descend in both clocks: θ for minimality, start to stay in core.
  classical
  apply descends ys hom {startX .inner, θ} (by simpa using clocks)
  have near := (core_back mk yc).and ((continuous_apply 0).continuousAt.eventually
    (lt_mem_nhds ylo))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz zs d
  apply (d.2 θ (by simp)).not_ge
  exact minimal ⟨⟨hz.1 (d.2 _ (by simp)).le, le_of_lt hz.2, d.1.le.trans yhi⟩, zs⟩

lemma PastSol.translate (hu : PastSol L f a l r u)
    {T : ℝ} (hp : Periodic L T) (hf : Periodic f T)
    (hm : Periodic (startX .inner) T) :
    PastSol L f a (l-T) (r-T) (fun y => u (y + X.cons T 0)) := by
  have move (x : X 4) (ht : x 0 ∈ Ioo (l-T) (r-T)) :
      (x + X.cons T 0 : X 4) 0 ∈ Ioo l r :=
    ⟨sub_lt_iff_lt_add.mp ht.1, lt_sub_iff_add_lt.mp ht.2⟩
  constructor
  · intro x xr xt
    obtain ⟨us, ue⟩ := hu.solves _ (by rw [rad_time]; exact xr) (move x xt)
    refine ⟨?_, ?_⟩
    · let g := fun y : X 4 => y + X.cons T 0
      have cg : CAt 2 g x := contDiffAt_id.add contDiffAt_const
      exact (show CAt 2 u (g x) from us).comp x cg
    · rw [single_translate hp, ue, hf]
  · intro x xc xt xs
    exact hu.inlet _ (tube_time.mpr xc) (move x xt) (by rw [hm]; exact xs)

/-- Mature solutions patch and are periodic. -/
lemma assemble (mk : MarkerPointX C) (rh : Ramp L h d)
    (hd : 0 ≤ d) (ha : a ∈ Icc 0.25 60)
    {w : ℝ → Field4 ι} (hw : ∀ t, PastSol L f a (t - d - 1) (t + 1) (w t))
    {T : ℝ} (hp : Periodic L T) (hf : Periodic f T)
    (hm : Periodic (startX .inner) T) :
    ∃ v : Field4 ι, ∀ x, rad x < 0.985 →
      v =ᶠ[𝓝 x] w (x 0) ∧ single L v x = f x ∧
      (startX .inner x < a → v x = 0) ∧
      v (x + X.cons T 0) = v x := by
  let v : Field4 ι := fun y => w (y 0) y
  refine ⟨v, ?_⟩
  intro x xr
  have xc : x ∈ core := xr.le
  have e : v =ᶠ[𝓝 x] w (x 0) := by
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds xr),
      (continuous_apply 0).continuousAt.eventually
        (Ioo_mem_nhds (sub_one_lt (x 0)) (lt_add_one (x 0)))] with y yr yt
    exact (mature mk rh ha (hw (y 0)) (hw (x 0))
      (show y ∈ core from (show rad y < _ from yr).le)
      (by price only [yt.1])
      (lt_min (lt_add_one _) yt.2)).eq_of_nhds
  have xt : x 0 ∈ Ioo (x 0 - d - 1) (x 0 + 1) :=
    ⟨by price only [hd], lt_add_one _⟩
  refine ⟨e, ?_, (hw _).inlet x xc xt, ?_⟩
  · rw [single_congr _ e]
    exact ((hw _).solves x (xr.trans (by norm_num)) xt).2
  · exact (mature mk rh ha ((hw (x 0 + T)).translate hp hf hm) (hw (x 0)) xc
      (by price only)
      (lt_min (by price only) xt.2)).eq_of_nhds

end Memory

/-!
## Exact solver in the annulus

Apply finite slab energy over the duration prescribed by a ramp.
The coordinate cylinder solver is the torus Cauchy solver: a fixed
smooth spatial retraction extends the medium to the torus.
-/

/-! ### Spatial retraction

Use two fixed spatial “retractions”:
to extend the coefficients, then to extend the mature solution.
-/
open Cyl.Clip

section
variable {R r : ℝ} {p : X 4 → X 4} (pr : Retract R r p)
include pr

lemma retract_bound (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j p x‖ ≤ C := by
  obtain ⟨b, hb⟩ := exists_jetBound_of_isCompact (isCompact_closedBall (0 : X 4) π)
    (n := n) (f := p) (fun _ _ => (pr.smooth _).contDiffAt)
  refine ⟨max 1 b, le_max_left .., ?_⟩
  rintro (_ | j) hj jn x
  · omega
  -- Bring x to time 0 over the fundamental cell. p changes by translation.
  have smooth : ContDiff ℝ ((j+1:ℕ) : WithTop ℕ∞) p := pr.smooth _
  let t := X.cons (-x 0) (0 : X 3)
  obtain ⟨k, hk⟩ := foldX_repr x
  have he : (fun y => p (y + (X.cons 0 (Torus.step k) + t))) =
      p + fun _ => t := by
    funext y; rw [← add_assoc, pr.add, pr.space]; rfl
  have eq : iteratedFDeriv ℝ (j+1) p (foldX x + t) = iteratedFDeriv ℝ (j+1) p x := by
    rw [hk, add_assoc, ← iteratedFDeriv_comp_add_right, he,
      iteratedFDeriv_add_apply smooth.contDiffAt contDiffAt_const,
      iteratedFDeriv_succ_const, Pi.zero_apply, add_zero]
  rw [← eq]
  refine ((hb _ ?_).bound _ jn).trans (le_max_right ..)
  rw [Metric.mem_closedBall, dist_zero_right]
  dsimp only [t]
  have e : foldX x + X.cons (-x 0) 0 = X.cons 0 (X.tail (foldX x)) := by
    have h := X.cons_add ((foldX x) 0) (-x 0) (X.tail (foldX x)) 0
    rw [X.cons_tail, foldX_time, add_neg_cancel, add_zero] at h
    exact h.symm
  rw [e, X.norm_cons, norm_zero]
  exact max_le Real.pi_pos.le (foldX_norm _)

lemma retract_compose (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) : ∃ C : ℝ, ∀ (f : X 4 → F) (B : ℝ),
      (∀ y, rad y < R → JetBound n f y B) →
      ∀ x, JetBound n (f ∘ p) x (C * B) := by
  obtain ⟨D, hD, h⟩ := retract_bound pr n
  have dp := zero_lt_one.trans_le hD
  refine ⟨n.factorial * D^n, fun f B hf x => ?_⟩
  have op : IsOpen {y | rad y < R} := isOpen_lt continuous_rad continuous_const
  have smooth : ContDiff ℝ n p := pr.smooth _
  have hx := hf _ (pr.maps x)
  refine ⟨hx.smooth.comp x smooth.contDiffAt, fun k hk => ?_⟩
  calc
    _ ≤ k.factorial * B * D^k :=
      norm_iteratedFDeriv_comp_le' (range_subset_iff.mpr pr.maps) op.uniqueDiffOn
        (fun y hy => (hf y hy).smooth.contDiffWithinAt)
        smooth (by exact_mod_cast hk) x
        (fun i hi => by
          erw [iteratedFDerivWithin_of_isOpen i op (pr.maps x)]
          exact hx.bound _ (hi.trans hk))
        (fun i i1 hi => (h _ i1 (hi.trans hk) x).trans (le_self_pow₀ hD (by omega)))
    _ = k.factorial * D^k * B := mul_right_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
      (Nat.cast_le.mpr (Nat.factorial_le hk))
      (pow_le_pow_right₀ hD hk) (pow_nonneg dp.le _) (Nat.cast_nonneg _))
      hx.nonneg

end

/-! ### Solve on any slab -/

lemma toJet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X 4 → F} {n : ℕ} {D : Set (X 4)} {B : ℝ}
    (h : JetsBd n f D B) {x} (hx : x ∈ D) :
    JetBound n f x (4^n * B) := by
  simpa only [Nat.cast_ofNat] using JetBound.of_pds (by decide) (h.smooth x hx)
    (fun w hw => h.bound w (by exact_mod_cast hw) x hx)

lemma zero_initial {u : Field4 ι} {l r : ℝ} (hlr : l < r)
    (hz : ydata u l = 0) (hs : COn 2 u (Wave.slab (Icc l r))) :
    ∀ x : X 4, x 0 = l → Wave.jet u (pd 0 u) x = 0 := by
  rintro x rfl
  have hx := jet_ydata ((hs (X.cons (x 0) (X.tail x)) ⟨le_rfl, hlr.le⟩).diff (by decide))
  rw [X.cons_tail, hz] at hx
  rw [← hx]
  funext i
  cases i with
  | none => rfl
  | some i => exact Fin.cases rfl (fun j => pd_const j _) i

/-- Solve on any time slab with estimates. -/
def LocalSolver (m : ℕ) (C : ℝ) (L : LinearEq ι) : Prop :=
  ∀ (T : ℝ) (f : Field4 ι), PerX T f → COn (m+3) f univ →
  ∀ l r : ℝ, l < r →
  ∃ w : Field4 ι,
    (∀ x : X 4, rad x < 0.99 → x 0 ∈ Icc l r →
      CAt 2 w x ∧ single L w x = f x) ∧
    (∀ x : X 4, x 0 = l → Wave.jet w (pd 0 w) x = 0) ∧
    ∀ j, j ≤ m → ∀ B : ℝ, (∀ y, JetBound (j+3) f y B) →
      ∀ x : X 4, x 0 ∈ Icc l r → JetBound j w x (C * Real.exp (C*(r-l)) * B)

theorem solver [Epoch] {k m : ℕ} {L : ℋ (LinearEq ι)} {R : LinearEq ι}
    (ht : 0 < Δ) (hm : 10 ≤ m) (hmk : m+3 ≤ k)
    (hc : Ev (Collar k .inner L)) (hj : JetsCv k (tube 1) L R)
    (hr : ∀ x ∈ tube 1, (R x).p.Good) :
    ∃ C : ℝ, Ev (LocalSolver m C L) := by
  -- Uniform control of jets and hyperbolicity from periodicity and convergence.
  have hp : Ev (Periodic L Δ) := by evt [hc]; exact hc.periodic
  obtain ⟨J, hJ⟩ := jetsCv_bd ht hj hp
  have hh : IsCompact (R.prin '' Cyl.slab (Icc 0 Δ)) :=
    (slab_compact isCompact_Icc).image_of_continuousOn
      ((jetsCv_reg hj).continuousOn.fst.mono fun _ h => h.1)
  obtain ⟨u, ho, hs, M, -, he⟩ := exists_quad_bound_open hh (by
    rintro _ ⟨x, hx, rfl⟩; exact (hr x hx.1).2)
  have he' : Ev (∀ x ∈ tube 1, (L x).p ∈ u) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨y, hy, hj⟩ := wrap_jet ht hj hp hx
    have hh : Cv ((L x).p) (R y).p := continuous_fst.continuousAt.tendsto.comp hj.val
    exact hh.eventually (ho.mem_nhds (hs ⟨y, hy, rfl⟩))
  -- Now extend coefficients to the torus with uniform bound K.
  obtain ⟨p, pr⟩ := retract (r := 0.99) (R := 1) (by norm_num) (by norm_num) le_rfl
  obtain ⟨D, comp⟩ := retract_compose pr (Coeff ι) (m+3)
  let K := max (D * (4^k * J)) M
  obtain ⟨C, -, solve⟩ := LinearEq.cauchy_classical ι ℝ (m+3) (by omega) K
  refine ⟨C, ?_⟩
  evt [hc, hJ, he']
  have map (x) : p x ∈ tube 1 := (pr.maps x).le
  have good (x) := (hc.cone _ (map x)).good
  have jets := comp L _ (fun y hy => (toJet hJ hy.le).lower hmk)
  have ell (x ξ) : ‖ξ‖^2 ≤ K * (L (p x)).p.quad ξ :=
    (he _ (he' _ (map x)) ξ).trans (mul_le_mul_of_nonneg_right
      (le_max_right ..) ((good x).quad_nonneg ξ))
  have per (t) : Torus.Per (slice (L ∘ p) t) := by
    intro z k
    have e := X.cons_add t 0 z (Torus.step k)
    rw [add_zero] at e
    simp only [slice, Function.comp_apply, e, pr.space]
  -- Solve with zero initial data; read back on a smaller cylinder.
  intro T f fp fs l r hlr
  obtain ⟨w, ww, wz, -, wb⟩ := solve hlr (left_mem_Icc.mpr hlr.le)
    (A := L ∘ p) (fun x _ => (jets x).mono (le_max_left _ _))
    (fun _ _ => per _) (fun x _ => good x) (fun x _ => ell x)
    (f := f) (by rw [Nat.cast_add, Nat.cast_ofNat]; exact fun x _ => fs x trivial)
    (fun _ _ => fp.slice _)
  refine ⟨w, fun x xr xt => ⟨ww.smooth x xt, ?_⟩,
    zero_initial hlr wz ww.smooth, fun j jm _ h => wb j (by omega) (fun _ _ => h _)⟩
  rw [single, ww.eqn x xt, Function.comp_apply, pr.eq x xr, add_sub_cancel_left]

/-! ### Matured solution -/

lemma radius [Epoch] [Cur] {C : ℝ} (mk : MarkerPointX C)
    {x : X 4} (hx : ‖X.tail x‖ ≤ π) (hp : postX .inner x ≤ 0.01) :
    rad x < 0.97 := by
  by_contra! hr
  rcases lt_or_ge (rad x) 1 with lt | ge
  · rw [(mk.post_overlap x ⟨by price only [hr], lt.le⟩).1] at hp
    price only [hp, hr]
  · price only [hp, (mk.outside x hx ge).1]

/-- Extend solution to the torus. -/
lemma on_retract [Epoch] [Cur] {C T a b : ℝ}
    {p : X 4 → X 4} {L : LinearEq ι} {f v : Field4 ι}
    (mk : MarkerPointX C) (pr : Retract 0.985 0.97 p)
    (ha : a ∈ Icc 0.25 60) (hb : b ≤ 0.01)
    (hv : ∀ x, rad x < 0.985 →
      single L v x = f x ∧ (startX .inner x < a → v x = 0) ∧
      v (x + X.cons T 0) = v x) :
    PerX T (v ∘ p) ∧ StartsX .inner a (v ∘ p) ∧
      ∀ x ∈ zoneX .inner 0.2 b, single L (v ∘ p) =ᶠ[𝓝 x] f := by
  refine ⟨⟨fun x k => congrArg v (pr.space x k), ?_⟩, ?_, ?_⟩
  · intro x
    exact (congrArg v (pr.add x T)).trans (hv _ (pr.maps x)).2.2
  · intro x hx
    have hx' : startX .inner (foldX x) < a := by rwa [(mk.start _).fold]
    have hr := radius mk (foldX_norm _)
      ((mk.apart _ _ (hx'.le.trans ha.2)).trans (by norm_num))
    have eq : p (foldX x) = p x := by
      obtain ⟨k, e⟩ := foldX_repr x
      rw [e, pr.space]
    rw [Function.comp_apply, ← eq, pr.eq _ hr]
    exact (hv _ (hr.trans (by norm_num))).2.1 hx'
  · intro x hx
    have hr := radius mk ((tail_mem hx.1).trans pi_gt.le) (hx.2.2.trans hb)
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hr)] with y hy
    change rad y < 0.97 at hy
    have e : v ∘ p =ᶠ[𝓝 y] v := by
      filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hy)] with z hz
      exact congrArg v (pr.eq z hz)
    rw [single_congr _ e]
    exact (hv _ (hy.trans (by norm_num))).1

/-! ### Building the ramp

On the part where the ramp velocity matters we have uniform lower
speed of log(start); and start is bounded by some subpower B globally.
So use a multiple of log(start), truncated from below. `delay` is
its range bound; even exponential costs in this delay are subpower. -/

section

variable [Epoch]

section
variable [Cur] {p : WP} {x : X 4} {C : ℝ}
variable (mk : MarkerPointX C) (hC : 0 < C) {k : ℕ} {L : LinearEq ι}

include mk hC in
theorem h_speed (h : Cone .inner p x) (hx : x ∈ tube 1)
    (hx' : 0.18 ≤ startX .inner x) :
    ClockAt p.metric (startX .inner) x ∧
      ClockAt p.metric
        (fun y => 2*C * (Real.log (max (startX .inner y) 0.15) - Real.log 0.15) - y 0) x := by
  let f := startX .inner
  have hx15 : 0.15 < f x := lt_of_lt_of_le (by norm_num) hx'
  have hp : 0 < f x := lt_trans (by norm_num) hx15
  have hb (v : X 4) (hv : v 0 = 1) (hf : Future p.metric dtCov v) :
      C⁻¹ * f x ≤ fderiv ℝ f x v := (h.speed mk hx v hv hf).annulus rfl hx15.le
  have hr : CAt 1 f x := (mk.start_reg _ x trivial).of_le (by simp)
  refine ⟨clock_of_speed h.good.temporal hr (fun v hv hf =>
    (mul_pos (inv_pos.mpr hC) hp).trans_le (hb v hv hf)), ?_⟩
  let g (y : X 4) := max (f y) 0.15
  have he : g =ᶠ[𝓝 x] f :=
    (continuousAt_const.eventually_lt hr.continuousAt hx15).mono fun _ hy => max_eq_left hy.le
  have hg : CAt 1 g x := hr.congr_of_eventuallyEq he
  have hn : g x ≠ 0 := he.eq_of_nhds.trans_ne hp.ne'
  refine clock_of_speed h.good.temporal ?_ ?_
  · exact (contDiffAt_const.mul ((hg.log hn).sub contDiffAt_const)).sub (by fun_prop)
  · intro v hv hf
    have hd := (((((hg.differentiableAt (by simp)).hasFDerivAt.log hn).sub_const
      (Real.log 0.15)).const_smul (2*C)).sub (hasFDerivAt_apply 0 x)).fderiv
    change 0 < (fderiv ℝ ((2*C) • (fun y => Real.log (g y)-Real.log 0.15) - fun y => y 0) x) v
    rw [hd, he.fderiv_eq, he.eq_of_nhds]
    change 0 < 2*C * ((f x)⁻¹ * (fderiv ℝ f x) v) - v 0
    rw [hv, sub_pos]
    calc
      1 < 2 := by norm_num
      _ = 2*C * ((f x)⁻¹ * (C⁻¹*f x)) := by field_simp
      _ ≤ _ := by gcongr; exact hb v hv hf

def delay (C B : ℝ) := 2*C * (Real.log (B+1) - Real.log 0.15)

include mk hC in
theorem ramp (hc : Collar k .inner L) {B : ℝ}
    (hb : 0 ≤ B) (hs : ∀ x, startX .inner x ≤ B) :
    0 ≤ delay C B ∧ ∃ h, Ramp L h (delay C B) := by
  have hp : (0:ℝ) < 0.15 := by norm_num
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log hp (by price only [hb]))),
    (fun x => 2*C * (Real.log (max (startX .inner x) 0.15) - Real.log 0.15)),
    ?_, ?_, ?_, fun x hx => hc.hyper x (core_one hx), ?_⟩
  · exact continuous_const.mul ((((start_cont mk .inner).max continuous_const).log
      fun x => (hp.trans_le (le_max_right ..)).ne').sub continuous_const)
  · exact fun x _ => mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.log_le_log hp (le_max_right ..)))
  · intro x _
    unfold delay
    gcongr
    exact max_le (by price only [hs x]) (by price only [hb])
  · exact fun x hx => h_speed mk hC (hc.cone x (core_one hx)) (core_one hx)

end

theorem delay_bd (C A : ℝ) {B : ℋ ℝ} (hb : H.Bd 0 B) (hn : Ev (0 ≤ B)) :
    H.Bd 0 (Real.exp (A*(delay C B+2))) := by
  obtain ⟨n, h⟩ := exists_nat_gt (A * 2 * C)
  let D := A * (2 - 2*C * Real.log 0.15)
  have hh := (H.const_bd (Real.exp D)).mul ((hb.add (H.const_bd 1)).pow n)
  rw [zero_mul, add_zero] at hh
  refine hh.mono_left ?_
  evt [hn]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hp : 1 ≤ B+1 := le_add_of_nonneg_left hn
  calc
    _ ≤ Real.exp (D + n * Real.log (B+1)) := by
      rw [Real.exp_le_exp]
      unfold delay D
      price only [h, Real.log_nonneg hp]
    _ = Real.exp D * (B+1)^n := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one hp)]
    _ ≤ _ := le_abs_self _

/-! ### Annulus solver -/

/-- Exact solver by evolving from the past, within maturation budget. -/
theorem inner_exact {k m : ℕ} {L : ℋ (LinearEq ι)} {R : LinearEq ι}
    (mk : MarkersX) (hΔ : 0 < Δ) (hm : 10 ≤ m) (hmk : m+3 ≤ k)
    (hc : Ev (Collar k .inner L)) (hj : JetsCv k (tube 1) L R)
    (hr : ∀ x ∈ tube 1, (R x).p.Good) :
    Exact m .inner L := by
  obtain ⟨C, solve⟩ := solver hΔ hm hmk hc hj hr
  obtain ⟨A, hA, mp⟩ := mk.point
  obtain ⟨J, hJ, hn, hjet⟩ := global_of_low (mk.start .inner).low
  let d : ℋ ℝ := delay A J
  obtain ⟨p, pr⟩ := retract (r := 0.97) (R := 0.985)
    (by norm_num) (by norm_num) (by norm_num)
  intro a b T ha hb ht f hf hl
  obtain ⟨_, hl⟩ := hl
  obtain ⟨_, -, -, hfjets⟩ := global_of_low hl
  have e : Ev (∃ v : Field4 ι,
      (PerX T (v ∘ p) ∧ StartsX .inner a (v ∘ p) ∧
        ∀ x ∈ zoneX .inner 0.2 b, single L (v ∘ p) =ᶠ[𝓝 x] f) ∧
      ∀ j, j ≤ m → ∀ B, (∀ y, JetBound (j+3) f y B) →
        ∀ x, rad x < 0.985 → JetBound j v x (C * Real.exp (C*(d+2)) * B)) := by
    have bsmall : Ev (b < 0.01) := hb.eventually (gt_mem_nhds (by norm_num))
    evt [mp, hc, ha, bsmall, ht, hf, hfjets, solve, hn, hjet]
    -- Clock ramp of logarithmic duration; solve for any centered slab.
    obtain ⟨hd, h, rh⟩ : 0 ≤ d ∧ ∃ h, Ramp L h d :=
      ramp mp (zero_lt_one.trans_le hA) hc hn fun x =>
        (le_abs_self _).trans (hjet.bound [] (by simp) x trivial)
    have fs : COn (m+3) f univ :=
      hfjets.smooth.lower (by exact_mod_cast (show m+3 ≤ m+20 by omega))
    choose w eq z est using fun t : ℝ =>
      solve T f hf.1 fs (t-d-1) (t+1) (by price only [hd])
    -- Assemble and extend, importing all the estimates.
    obtain ⟨n, -, he⟩ := ht
    obtain ⟨v, hv⟩ := assemble mp rh hd ha
      (fun t => of_cauchy mp rh ha hf.2 (eq t) (z t))
      (by rw [he]; exact hc.periodic.nat_mul _) hf.1.time
      (by rw [he]; exact (mp.start _).time.nat_mul _)
    refine ⟨v, on_retract mp pr ha bsmall.le (fun x hx => (hv x hx).2), ?_⟩
    intro j jm B hfj x xr
    rw [show d+2 = (x 0 + 1) - (x 0 - d - 1) by ring]
    exact (est (x 0) j jm B hfj x ⟨by price +defeq only [hd], (lt_add_one _).le⟩).congr
      (hv x xr).1
  -- Return to power bounds; even the exponential time factor is subpower.
  have time : H.Bd 0 (Real.exp (C*(d+2))) := delay_bd A C hJ hn
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp e
  refine ⟨v ∘ p, hv.mono And.left, ?_⟩
  intro j _ jm z hz
  obtain ⟨B, hB, -, hj⟩ := global_of_low hz
  obtain ⟨D, comp⟩ := retract_compose pr (ι → ℝ) j
  have cost := (H.const_bd D).mul
    (((H.const_bd C).mul time).mul ((H.const_bd ((4:ℝ)^(j+20))).mul hB))
  simp only [zero_add] at cost
  apply low_of_global cost
  evt [hv, hj]
  have hu := comp v _ (hv.2 j jm _
    (fun y => (toJet hj (mem_univ y)).lower (show j+3 ≤ j+20 by omega)))
  refine ⟨fun x _ => (hu x).smooth, fun w hw x _ => ?_⟩
  exact ((hu x).pds w (m := 0) (by rw [zero_add]; exact_mod_cast hw)).norm_le

end

/-!
## Exact solver in the exterior

Use a fixed cap stabilization at the limiting cylinder. Solve the
periodic problem for a multiple of the block period, with bounds
independent of the multiple. The channels are inactive on the zones.
An inlet argument shows that the solution is supported, without
retreat in the start level.
-/

section Exterior

variable [Epoch]

lemma Collar.out [Cur] {k : ℕ} {L : LinearEq ι}
    (hc : Collar k .outer L) {C : ℝ} (mk : MarkerPointX C) (hC : 0 < C) :
    Boundary.supp.Barrier L.prin (ball 1) 0 Δ ∧
      ∀ x ∈ tube 1, startX .outer x ≤ 60 →
        ClockAt (L x).p.metric (startX .outer) x := by
  have pos (x) (hx : x ∈ tube 1) (hs : startX .outer x ≤ 60)
      (v : X 4) (hv : v 0 = 1) (hf : Future (L x).p.metric dtCov v) :
      0 < fderiv ℝ (startX .outer) x v :=
    (inv_pos.mpr hC).trans_le (((hc.cone x hx).speed mk hx v hv hf).exterior rfl hs)
  refine ⟨?_, fun x hx hs => clock_of_speed (hc.cone x hx).good.temporal
    ((mk.start_reg _ x trivial).of_le (by simp)) (pos x hx hs)⟩
  intro x hx
  have e : rad x = 1 := frontier_le_subset_eq continuous_len continuous_const hx.2
  have z : startX .outer x = 0 := by
    rw [mk.start_overlap x ⟨by rw [e]; norm_num, e.le⟩, e, sub_self, mul_zero]
  refine ⟨startX .outer, (mk.start_reg _ x trivial).differentiableAt (by simp), ?_, ?_⟩
  · simp only [reduceCtorEq, ↓reduceIte, z]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_rad.continuousAt.eventually_lt_const (e.trans_lt pi_gt))] with y hy hπ
    exact (mk.outside y ((norm_le_len _).trans hπ.le) (le_of_not_ge hy.2)).2
  · exact fun _ hv => future_speed_pos (hc.cone x e.le).good.temporal
      (pos x e.le (by rw [z]; norm_num)) hv.future hv.ne

/-! ### Same channels, changed medium -/

section PeriodicProblem
open StableAttractors.Extensions

variable {k : ℕ} {b : LinearBlock ι} {L : ℋ (LinearEq ι)}

abbrev medium (b : LinearBlock ι) (L : LinearEq ι) : LinearBlock ι :=
  ⟨L, b.channels⟩

lemma valid (hv : b.CylValid k .supp (ball 1) 0 Δ)
    (hg : Ev (Collar k .outer L)) {C : ℝ} (mk : Ev (MarkerPointX C)) (hC : 0 < C) :
    Ev ((medium b L).CylValid k .supp (ball 1) 0 Δ) := by
  evt [hg, mk]
  exact
    { eqnCD := fun x hx => hg.reg x hx.2
      good := fun x hx => (hg.hyper x hx.2).self_of_nhds.2
      channels := hv.channels
      domain := hv.domain
      lt := hv.lt
      barrier := (hg.out mk hC).1
      internal := hv.internal }

lemma seam {j : ℕ} (hj : j ≤ k) (hs : b.Seam k (ball 1) 0 Δ)
    (hg : Ev (Collar k .outer L)) :
    Ev ((medium b L).Seam j (ball 1) 0 Δ) := by
  evt [hg]
  refine ⟨?_, fun χ hχ w hw => hs.act χ hχ w (hw.trans (by exact_mod_cast hj))⟩
  intro w _ x _
  have hper : Periodic (pds w L) Δ := Function.Periodic.pds hg.periodic w
  simpa only [zero_add] using (hper.cons 0 x).symm

lemma converges (hv : b.CylValid k .supp (ball 1) 0 Δ)
    (hc : JetsCv k (tube 1) L b.eqn) :
    BlockCv k (cyl (ball 1) 0 Δ) (medium b L) b :=
  ⟨fun x hx y hy => hc x (hx.mono fun h => h.2) y hy.2,
    CvList.const b.channels fun χ hχ =>
      ⟨fun _ _ _ _ => .fixed (hv.channels χ hχ).sensorCD.contDiffAt,
       fun _ _ _ hy => .fixed ((hv.channels χ hχ).actCD _ hy)⟩⟩

/-- A solution in the repeated block with feedback. -/
structure Capped (p : LinearBlock ι) (T : ℝ) (f u : Field4 ι) : Prop where
  periodic : Periodic u T
  reg : COn 2 u (tube 1)
  support (x : X 4) : x ∉ tube 1 → u x = 0
  block (i : ℤ) : EqOn (p.resid (fun x => u (x + X.cons (i*Δ) 0)))
    (fun x => f (x + X.cons (i*Δ) 0)) (cyl (ball 1) 0 Δ)

lemma unique (hk : 200 ≤ k)
    (hv : b.CylValid k .supp (ball 1) 0 Δ) (hs : b.Stable 1 .supp (ball 1) 0 Δ)
    {T : ℝ} (ht : ∃ n : ℕ, n > 0 ∧ T = n * Δ) {f u v : Field4 ι}
    (hu : Capped b T f u) (hw : Capped b T f v) : u = v := by
  have out : EqOn u v {x | x ∉ tube 1} :=
    fun x hx => (hu.support x hx).trans (hw.support x hx).symm
  rcases ht with ⟨n, hn, rfl⟩
  have eq := hv.unique_periodic hk hs n hn u v hu.reg hw.reg (fun _ => out)
  rw [sub_zero] at eq
  have eq' := eq (fun x => congrArg₂ (· - ·) (hu.periodic x) (hw.periodic x))
    (fun i => (hu.block i).trans (hw.block i).symm)
  funext x
  by_cases hx : x ∈ tube 1
  · exact eq' hx
  · exact out hx

end PeriodicProblem

/-- Spatial truncation for the capped block. -/
def trim (f : Field4 ι) : Field4 ι :=
  (tube 1).indicator f

omit [Epoch] [Fintype ι] in
lemma trim_period {f : Field4 ι} {T : ℝ} (hf : Periodic f T) :
    Periodic (trim f) T := by
  classical
  intro x
  simp only [trim, indicator, tube_time, hf x]

lemma trim_jets [Cur] {C : ℝ} (mk : MarkerPointX C)
    {a : ℝ} (ha : 0 < a) {f : Field4 ι} (hf : StartsX .outer a f)
    {j : ℕ} {B : ℝ} (h : JetsBd j f univ B) :
    JetsBd j (trim f) (tube 1) B := by
  have e (x : X 4) (hx : x ∈ tube 1) : trim f =ᶠ[𝓝 x] f := by
    have hπ := (tail_mem hx).trans_lt pi_gt
    filter_upwards [show ∀ᶠ y in 𝓝 x, ‖X.tail y‖ < Real.pi from
      X.continuous_tail.norm.continuousAt.eventually (gt_mem_nhds hπ)] with y hy
    by_cases hs : y ∈ tube 1
    · exact indicator_of_mem hs _
    · have h0 := (mk.outside y hy.le
        (not_le.mp (mt tube_mem.mpr hs)).le).2
      exact (indicator_of_notMem hs f).trans (hf y (h0.trans_lt ha)).symm
  refine ⟨fun x hx => (h.smooth x trivial).congr_of_eventuallyEq (e x hx), ?_⟩
  intro w hw x hx
  rw [pds_congr _ (e x hx)]
  exact h.bound w hw x trivial

omit [Epoch] in
lemma fold_jets {j : ℕ} {u : Field4 ι} {B : ℝ} (hb : 0 ≤ B)
    (hu : JetsBd j u (tube 1) B) (hs : ∀ x, x ∉ tube 1 → u x = 0) :
    JetsBd j (u ∘ foldX) univ B := by
  have hz (x : X 4) (hx : x ∉ tube 1) : u =ᶠ[𝓝 x] fun _ => 0 :=
    mem_of_superset ((tube_closed _).isOpen_compl.mem_nhds hx) fun y hy => hs y hy
  have hc (y : X 4) (hy : ‖X.tail y‖ ∈ Icc (Real.pi - 0.1) (Real.pi + 0.1)) :
      u y = 0 :=
    hs y fun h => by price only [Real.two_le_pi, hy.1, tail_mem h]
  constructor
  · intro x _
    apply cat_comp_foldX hc
    by_cases hx : foldX x ∈ tube 1
    · exact hu.smooth _ hx
    · exact contDiffAt_const.congr_of_eventuallyEq (hz _ hx)
  · intro w hw x _
    rw [pds_comp_foldX hc]
    by_cases hx : foldX x ∈ tube 1
    · exact hu.bound w hw _ hx
    · rw [pds_congr _ (hz _ hx)]
      simpa using hb

/-! ### Off the artificial feedback -/

omit [Epoch] in
lemma resid_eq {p : LinearBlock ι} {x : X 4}
    (h : ∀ χ ∈ p.channels, χ.act x = 0) (u : Field4 ι) :
    p.resid u x = single p.eqn u x := by
  have hf : p.force u (pd 0 u) x = 0 := by
    unfold LinearBlock.force
    refine (map_list_sum (Pi.evalAddMonoidHom (fun _ => ι → ℝ) x) _).trans ?_
    rw [List.map_map]
    apply List.sum_eq_zero
    rintro y hy
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hy
    funext i
    change χ.force u (pd 0 u) x i = 0
    rw [LF.force, h χ hχ, Pi.zero_apply, zero_smul]
  rw [LinearBlock.resid, Pi.sub_apply, LinearBlock.acc, LinearBlock.vel, hf, add_zero]
  rfl

/-- The actuators are silent through the horizon. -/
def Muted [Cur] (p : LinearBlock ι) (r : ℝ) : Prop :=
  ∀ χ ∈ p.channels, ∀ x ∈ cyl (ball 1) 0 Δ, postX .outer x < r → χ.act x = 0

/-- Turn the block solution into a supported local solution. -/
lemma localized [Cur] {k : ℕ} {p : LinearBlock ι} {T C a b r : ℝ} {f u : Field4 ι}
    (hd : 0 < Δ) (hg : Collar k .outer p.eqn)
    (mk : MarkerPointX C) (hC : 0 < C)
    (ht : ∃ n : ℕ, n > 0 ∧ T = n * Δ) (ha : a ≤ 60)
    (hu : Capped p T f u) (hf : StartsX .outer a f)
    (hr : 0 < r) (off : Muted p r) (hl : b < r) (hs : b ≤ 0.01) :
    PerX T (u ∘ foldX) ∧ StartsX .outer a (u ∘ foldX) ∧
      ∀ x ∈ zoneX .outer 0.2 b, single p.eqn (u ∘ foldX) =ᶠ[𝓝 x] f := by
  have equation {x : X 4} (hx : x ∈ tube 1) (hb : postX .outer x < r) :
      single p.eqn u x = f x := by
    obtain ⟨y, hy, i, rfl⟩ := of_block hd hx
    rw [(mk.post _).time.int_mul i] at hb
    rw [← single_translate (hg.periodic.int_mul i),
      ← resid_eq (fun χ hχ => off χ hχ y hy hb)]
    exact hu.block i hy
  -- Expel support before the starting threshold.
  have vanishes : StartsX .outer a u := by
    have hs : tsupport u ⊆ tube 1 :=
      closure_minimal (fun x hx => by_contra fun hn => hx (hu.support x hn))
        (tube_closed _)
    obtain ⟨n, hn, ht⟩ := ht
    have per : Periodic (startX .outer) T := by
      rw [ht]
      exact (mk.start _).time.nat_mul _
    have ct := start_cont mk .outer
    have ht' : 0 < T := ht.symm ▸ mul_pos (Nat.cast_pos.mpr hn) hd
    intro x hx
    by_cases hx' : x ∈ tube 1
    case neg => exact hu.support x hx'
    refine silence ht' p.eqn hu.periodic ct per hx' ?_
    intro y hy _ le
    have hy' := le.trans_lt hx
    have hom : ∀ᶠ z in 𝓝 y, Hom p.eqn u z := by
      filter_upwards [hg.hyper y hy, ct.continuousAt.eventually (gt_mem_nhds hy')]
        with z hgh hz
      change startX .outer z < a at hz
      refine ⟨hgh, ?_⟩
      by_cases hzt : z ∈ tube 1
      · have zp := (mk.apart _ z (hz.le.trans ha)).trans_lt (lt_trans (by norm_num) hr)
        exact ⟨hu.reg z hzt, (equation hzt zp).trans (hf z hz)⟩
      · have uz := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hzt)
        exact ⟨contDiffAt_const.congr_of_eventuallyEq uz, single_eq_zero _ uz⟩
    exact ⟨hom, (hg.out mk hC).2 y hy (hy'.le.trans ha),
      mem_of_superset self_mem_nhdsWithin hs⟩
  -- Finally extend to the torus.
  refine ⟨perX_fold hu.periodic, fun x hx => ?_, fun x hx => ?_⟩
  · exact vanishes _ (by rw [(mk.start _).fold]; exact hx)
  · filter_upwards [zone_inside mk (by norm_num : (0.15:ℝ) ≤ 0.2) hs hx,
      (mk.post_reg _ x trivial).continuousAt.eventually
        (gt_mem_nhds (hx.2.2.trans_lt hl))] with y hy hyb
    have e : u ∘ foldX =ᶠ[𝓝 y] u := (fold_near hy).fun_comp u
    exact (single_congr _ e).trans (equation hy hyb)

/-! ### Exterior solver -/

/-- Solve with exact bounds at every required order. -/
theorem outer_exact [DecidableEq ι] {k m : ℕ}
    {b : LinearBlock ι} {L : ℋ (LinearEq ι)} {r : ℝ}
    (markers : MarkersX)
    (hk : 200 ≤ k) (hm : 2 ≤ m) (hmk : m+30 ≤ k)
    (hv : b.CylValid k .supp (ball 1) 0 Δ) (hs : b.Stable 1 .supp (ball 1) 0 Δ)
    (hseam : b.Seam k (ball 1) 0 Δ)
    (hd : ∀ j : ℝ, 1 ≤ j → j ≤ k → b.CylDecay 100 (ball 1) 0 Δ j)
    (hc : JetsCv k (tube 1) L b.eqn) (hg : Ev (Collar k .outer L))
    (hr : 0 < r) (off : Ev (Muted b r)) :
    Exact m .outer L := by
  obtain ⟨C, hC, mk⟩ := markers.point
  have hcpos := zero_lt_one.trans_le hC
  have val := valid hv hg mk hcpos
  have conv := converges hv hc
  intro a b' T ha hb' ht f hf hl
  -- At each order separately, solve using high-level decay of the limit.
  have at_order (j : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m)
      {d : ℝ} (low : (View.all H _).Low (j+20) d f) :
      ∃ u : ℋ (Field4 ι), Ev (Capped (medium b L) T f u) ∧
        (View.all H _).Low j d (u ∘ foldX) := by
    have dec := hd (j+10)
      (by exact_mod_cast (by omega : 1 ≤ j+10)) (by exact_mod_cast (by omega : j+10 ≤ k))
    obtain ⟨B, hbd, hb, hjts⟩ := global_of_low low
    obtain ⟨D, hD, hsol⟩ := hv.periodic_at hk hs val conv
      hj (by omega) dec (seam (by omega) hseam hg)
    have e : Ev (∃ u, Capped (medium b L) T f u ∧ JetsBd j (u ∘ foldX) univ (D*B)) := by
      evt [mk, ha, ht, hf, hb, hjts, hsol]
      obtain ⟨n, hn, he⟩ := ht
      rw [sub_zero] at hsol
      have fj := trim_jets mk (lt_of_lt_of_le (by norm_num) ha.1) hf.2 hjts
      rw [Nat.cast_add, Nat.cast_ofNat] at fj
      obtain ⟨u, up, uj, us, eq⟩ := hsol n hn (trim f) B hb
        (by rw [← he]; exact trim_period hf.1.time)
        fj (fun _ x hx => indicator_of_notMem (show x ∉ tube 1 from hx) _)
      refine ⟨u, ⟨?_, ?_, us rfl, ?_⟩, fold_jets (mul_nonneg hD.le hb) uj (us rfl)⟩
      · rw [he]; exact up
      · exact fun x hx => (uj.smooth x hx).of_le (by exact_mod_cast hj)
      · intro i x hx
        exact (eq i hx).trans (indicator_of_mem (tube_time.mpr hx.2) _)
    obtain ⟨u, hu⟩ := Ev.exists_iff.mp e
    have hbd' : H.Bd d (D*B) :=
      ((H.const_bd D).mul hbd).mono (zero_add d).le
    exact ⟨u, hu.mono And.left, low_of_global hbd' (hu.mono And.right)⟩
  obtain ⟨_, hl⟩ := hl
  obtain ⟨u, hu, -⟩ := at_order m hm le_rfl hl
  refine ⟨u ∘ foldX, ?_, ?_⟩
  · -- Actuators stay beyond b'.
    have small : Ev (b' < min r 0.01) := hb'.eventually (gt_mem_nhds (lt_min hr (by norm_num)))
    evt [ha, ht, hf, mk, hg, off, hu, small]
    rw [lt_min_iff] at small
    exact localized (p := medium b L) hv.lt hg mk hcpos ht ha.2
      hu hf.2 hr off small.1 small.2.le
  · -- Persistence at level one gives uniqueness; thus the estimates are simultaneous.
    have stab := hv.stable_at hk hs val conv (hd 1 le_rfl
      (by exact_mod_cast (by omega : 1 ≤ k)))
    intro j hj hjm d low
    obtain ⟨v, hv', est⟩ := at_order j hj hjm low
    intro x hx
    apply (est x hx).congr
    evt [val, stab, ht, hu, hv']
    rw [unique hk val stab ht hu hv']

end Exterior

/-!
## Anchoring

Convergent media around an optically decaying anchor have low solvers.
In the exterior we actuate strictly beyond the horizon of the fixed anchor;
consequently the actuators are separated from the post-marker horizon of
the actual station.
-/

section
variable [Epoch]

/-- Strict support inside the fixed tail stays beyond the marker horizon. -/
theorem tail_gap (r : Reference) (x : X 4)
    (hg : gap (flatStation.H .outer) x < 0) :
    ∃ d : ℝ, 0 < d ∧ Ev (gap (station.H .outer) x < -d) := by
  by_cases h : X.tail x = 0
  · have hx : rad x = 0 := by simp [rad, h]
    refine ⟨0.1, by norm_num, ?_⟩
    evt [r.moving] with hm
    have := ((hm.bg.geometry.geo.horizon .outer).range x trivial).1
    rw [gap, hx]
    price only [this]
  have := r.ready
  have cv := (r.cv.hor r.flat r.moving .outer (t := x 0) (t₀ := x 0)
    (θ := X.tail x) (by simp only [sub_zero]; exact tendsto_const_nhds)
    tendsto_const_nhds h).val
  have cvg : Cv (gap (station.H .outer) x) (gap (flatStation.H .outer) x) := by
    unfold gap
    apply tendsto_const_nhds.sub
    rw [X.cons_tail] at cv
    exact cv
  obtain ⟨a, ha, hb⟩ := exists_between hg
  refine ⟨-a, by simpa, ?_⟩
  simp only [neg_neg]
  exact cvg.eventually (gt_mem_nhds ha)

/-- A fixed compact piece of the tail at flatStation stays beyond a
fixed positive post level. Use a fixed gap margin at a single point
(the limit of the minimizers), the post-gap inequality and post Lipschitz bound. -/
public theorem tail_post (r : Reference) (mk : MarkersX) {S : Set (X 4)}
    (hc : IsCompact S) (ht : S ⊆ tube 1)
    (hs : ∀ x ∈ S, gap (flatStation.H .outer) x < 0) :
    ∃ d : ℝ, 0 < d ∧ Ev (∀ x ∈ S, d ≤ postX .outer x) := by
  obtain he | hne := S.eq_empty_or_nonempty
  · exact ⟨1, zero_lt_one, Ev.all (by simp only [he, mem_empty_iff_false, IsEmpty.forall_iff,
      implies_true])⟩
  obtain ⟨C, hC, mp⟩ := mk.point
  have hm : Ev (∃ x ∈ S, IsMinOn (postX .outer) S x) := by
    evt [mp]
    exact hc.exists_isMinOn hne ((mp.post_reg _).continuousOn.mono (subset_univ _))
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp hm
  rw [Ev.and_iff] at hx
  obtain ⟨y, hy, cv⟩ := exists_cv_mem hc hx.1
  obtain ⟨a, ha, h⟩ := tail_gap r y (hs y hy)
  have hcp := zero_lt_one.trans_le hC
  obtain ⟨d, hd, hd'⟩ := exists_between (div_pos ha hcp)
  have cv' : Cv (widthX^8 + C * (d + C * dist x y)) (C*d) := by
    have hd' := cv.dist tendsto_const_nhds (b := y)
    simpa using (width_cv.pow 8).add (((hd'.const_mul C).const_add d).const_mul C)
  have hd'' := cv'.eventually (gt_mem_nhds ((lt_div_iff₀' hcp).mp hd'))
  refine ⟨d, hd, ?_⟩
  evt [hx.2, h, mp, hd''] with hm h mp hh
  intro z hz
  refine le_trans ?_ (hm hz)
  by_contra! hl
  have hb := mp.post_gap y (ht hy)
  have hp : max (postX .outer y) 0 ≤ d + C * dist x y := by
    refine max_le ?_ (by positivity)
    have := mp.post_dist .outer x y
    rw [Real.dist_eq] at this
    price only [hl, (abs_le.mp this).1]
  price only [hb, hp, hcp, hh, h]

variable [DecidableEq ι]

/-- Jets converging to a stationary wave with decaying optics (exterior)
and lying in the actual cone collar. -/
public structure Anchored (k : ℕ) (s : Side) (L : ℋ (LinearEq ι)) (R : LinearEq ι) : Prop where
  per : Periodic R Δ
  princ : ∀ x ∈ tube 1, R.prin x = wpOf (flatStation.G s x)
  decay : s = .outer → ∀ j : ℝ, 1 ≤ j → j ≤ k → UpperRate R j 0
  cv : JetsCv k (tube 1) L R
  collar : Ev (Collar k s L)

namespace Anchored

variable {k m : ℕ} {s : Side} {L : ℋ (LinearEq ι)} {R : LinearEq ι}

public theorem low (h : Anchored k s L R) (r : Reference) :
    (View.of H (tube 1)).Low k 0 L := by
  obtain ⟨C, hC⟩ := jetsCv_bd r.pos h.cv (by evt [h.collar] with hc; exact hc.periodic)
  exact low_of_jets (H.const_bd C) hC

omit [DecidableEq ι] in
theorem cutoff (r : Reference) (mk : MarkersX) {b : LinearBlock ι}
    (hb : ∀ χ ∈ b.channels, tsupport χ.act ⊆ tailRoom 0 Δ (flatStation.H .outer)) :
    ∃ d : ℝ, 0 < d ∧ Ev (Muted b d) := by
  let S := Cyl.slab (Icc 0 Δ) ∩ (⋃ χ ∈ b.channels, tsupport χ.act)
  have hc : IsCompact S := (slab_compact isCompact_Icc).inter_right
    ((List.finite_toSet _).isClosed_biUnion fun _ _ => isClosed_tsupport _)
  obtain ⟨d, hd, h⟩ := tail_post r mk hc (fun _ hx => hx.1.1) (by
    intro x hx; obtain ⟨χ, hχ, hx⟩ := mem_iUnion₂.mp hx.2; exact (hb χ hχ hx).2)
  refine ⟨d, hd, ?_⟩
  evt [h]
  intro χ hχ x hx hp
  by_contra hne
  exact hp.not_ge (h x ⟨⟨hx.2, hx.1⟩, mem_iUnion₂.mpr ⟨χ, hχ, subset_tsupport _ hne⟩⟩)

/-- Exact solver at order m, with anchor order k at least m+30. -/
public theorem exact_solver (h : Anchored k s L R) (r : Reference) (mk : MarkersX)
    (hk : 200 ≤ k) (hkl : k ≤ Station.farLevel cfg)
    (hm : 10 ≤ m) (hmk : m+30 ≤ k) : Exact m s L := by
  have geo := r.flat.bg.geometry.geo
  cases s with
  | inner =>
    refine inner_exact mk r.pos hm (by omega) h.collar h.cv fun x hx => ?_
    change (R.prin x).Good
    rw [h.princ x hx]
    exact (geo.good.good _ x hx).temporal.wpOf_good
  | outer =>
    have hor := geo.horizon .outer
    have per := geo.horPeriodic .outer
    obtain ⟨f, c, hc, hp⟩ := geo.cert .outer
    rw [r.period] at per hp
    have := r.ready
    have := Source.Config.Ready.large (c := cfg)
    have hpos : (1:ℕ∞) ≤ ↑(cfg.M-10) := by exact_mod_cast (by omega : 1 ≤ cfg.M-10)
    have hr := jetsCv_reg h.cv
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    obtain ⟨b, he, hb, hv, hm', hs⟩ := stabilize_cap (k := k) (by exact_mod_cast hk) r.pos
      ((r.side .outer).of_le (by exact_mod_cast hkl))
      (hor.of_le (by exact_mod_cast Nat.sub_le cfg.M 10)) hc hpos per hp h.per hr
      h.princ (h.decay rfl 1 le_rfl hk1) 0
    obtain ⟨d, hd, off⟩ := cutoff r mk (b := b) fun χ hχ => (hb χ hχ).1
    have dec (j : ℝ) (hj : 1 ≤ j) (hle : j ≤ k) : b.CylDecay 100 (ball 1) 0 Δ j :=
      (h.decay rfl j hj hle).cylDecay r.pos
        (hr.lower (by exact_mod_cast (by omega : 100 ≤ k)))
        (by rw [sub_zero]; exact h.per)
        (by rw [he]; exact fun _ _ => rfl)
    rw [zero_add] at hv hm' hs
    exact outer_exact mk hk (by omega) hmk hv hs hm' dec
      (by rw [he]; exact h.cv) h.collar hd off

end Anchored

end

/-!
## Anchor verification at exterior station and host

We use base auxiliary field as-is and discard both cosmological and
stress settings. No requirement that the background solve the resulting
equation: the anchoring relies on optics.
-/

section Bare

open ER

@[expose] public section

def clip (s : Frozen) : Frozen := ⟨s.a, 0, 0⟩

/-- Frozen base auxiliary only, no cosmological setting or stress. -/
def bare (b : Background) (s : Side) := clip (b.par s).base

variable [Epoch]

abbrev moving [Cur] (s : Side) := bare station.toBackground s

abbrev fixed (s : Side) := bare flatStation.toBackground s

/-- A slow background relevant to one of our solvers:
here we keep only its anchoring properties. E.g., station itself. -/
structure Host (k : ℕ) (s : Side) (g : ℋ TenF) : Prop where
  cv : JetsCv (k+2) (tube 1) g (flatStation.g s)
  per : Ev (Periodic g Δ)
  close : Ev (∀ x ∈ tube 1, dist (tensor g x) (station.G s x) ≤ widthX^12)

end

theorem clip_blue {s : Frozen} {g : TenF} {P κ : ℝ} {r : ℕ}
    (h : s.Blue g P κ r) : (clip s).Blue g P κ r := by
  refine ⟨{ h.toOptic with
    lam := fun _ _ => contDiffAt_const
    f := fun _ _ => contDiffAt_const
    periodic_lam := fun _ => rfl
    periodic_f := fun _ => rfl
    damp := h.damp }, h.pos, h.small, h.window⟩

theorem bare_blue {c : Source.Config} [c.EReady] {b : Background}
    (h : b.Good c) : (bare b .outer).Blue (b.g .outer) b.L b.v.κ c.r := by
  have hb : bare b .outer = clip (b.frozen .outer) := by
    have : (b.frozen .outer).a = _ := h.setup.cap.freeze_a _
    rw [bare, clip, clip, this]
  rw [hb]
  exact clip_blue h.blue

public theorem par_periodic {c : Source.Config} {b : Background}
    (h : b.Good c) (s : Side) : (b.par s).Periodic b.L := by
  cases s
  · exact h.setup.inner.periodic
  · exact h.setup.cap.periodic

theorem bare_input {c : Source.Config} {b : Background}
    (h : b.Good c) (s : Side) {g : TenF} (hp : Periodic g b.L) :
    Periodic ((bare b s).input g) b.L := by
  have link : FrozenLink univ b.L (bare b s) (bare b s) :=
    ⟨Match.of_eq (par_periodic h s).base_a, Match.zero, Match.zero⟩
  exact congrFun (link.input (Match.of_eq (funext hp))).shift_eq

variable [Epoch] {k : ℕ} {s : Side} {g : ℋ TenF}

theorem fixed_input (r : Reference) (s : Side) :
    Periodic ((fixed s).input (flatStation.g s)) Δ :=
  r.period ▸ bare_input r.flat.bg _ (r.flat.bg.geometry.periodic _)

theorem moving_input (r : Reference) (s : Side) (hp : Ev (Periodic g Δ)) :
    Ev (Periodic ((moving s).input g) Δ) := by
  evt [r.moving, r.moving_period, hp] with h e hp
  rw [← e] at hp ⊢
  exact bare_input h.bg _ hp

public theorem aux_cv (r : Reference) (s : Side) (k : ℕ∞) :
    JetsCv k (tube 1) (moving s).a (fixed s).a := by
  intro x _ y hy cv
  have hf : CAt k (fixed s).a y := ((r.flat.smooth s).cOn_a y hy).lower le_top
  refine (CvJet.fixed hf cv).congr ?_ EventuallyEq.rfl
  evt [r.cv.par] with h
  rw [moving, fixed, bare, bare, h]

public theorem station_host (r : Reference) (s : Side) (hk : k+2 ≤ Station.farLevel cfg) :
    Host k s (station.g s) :=
  ⟨station_jets r s (by exact_mod_cast hk), station_per r s, Ev.all (by
    intro _ x _
    exact (dist_self (station.G s x)).trans_le (pow_nonneg width_pos.le _))⟩

namespace Host

variable (h : Host k s g) (r : Reference)
include h r

theorem good : Ev (∀ x ∈ tube 1, ∀ᶠ y in 𝓝 x, Temporal (tensor g y)) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨y, hy, hj⟩ := wrap_jet r.pos h.cv h.per hx
  have ht := ((r.side s).good y hy.1).temporal
  have he : Ev (Temporal (unpack (g x))) :=
    hj.val.eventually (temporal_eventually ht)
  evt [he, hj.uc 0 (by simp)] with ht hr
  exact hr.continuousAt.eventually (temporal_eventually ht)

theorem make [DecidableEq ι]
    (hk : 1 ≤ k)
    {p : ℋ Frozen}
    (hp' : Ev (Periodic (p.input g) Δ))
    (f : Inp ℝ → Coeff ι)
    (hp : ∀ (a : Frozen) (v : TenF) x, (f (a.input v x)).p = wpOf (tensor v x))
    (hc : JetsCv k (tube 1) (f ∘ p.input g)
      (f ∘ (fixed s).input (flatStation.g s)))
    (dec : s = .outer → ∀ j : ℝ, 1 ≤ j → j ≤ k →
      UpperRate (f ∘ (fixed s).input (flatStation.g s)) j 0) :
    Anchored k s (f ∘ p.input g) (f ∘ (fixed s).input (flatStation.g s)) := by
  refine ⟨fun x => congrArg f (fixed_input r s x), fun x _ => hp _ _ x, dec, hc, ?_⟩
  have per : Ev (Periodic (f ∘ p.input g) Δ) := by
    evt [hp'] with p
    exact fun x => congrArg f (p x)
  obtain ⟨_, hb⟩ := jetsCv_bd r.pos hc per
  evt [per, hb, h.good r, h.close] with per hb ht hd
  refine ⟨per, hb.smooth, fun x hx =>
    ⟨_, (ht x hx).self_of_nhds, hd x hx, hp _ _ x⟩, ?_⟩
  intro x hx
  filter_upwards [(hb.smooth x hx).ev_nat, ht x hx] with y hy ht
  exact ⟨hy.lower (by exact_mod_cast hk), (hp _ _ y).symm ▸ ht.wpOf_good⟩

omit h r in
theorem late (hk : k ≤ Station.farLevel cfg) {j : ℝ} (hj : j ≤ k) :
    j ≤ 2 * cfg.r := by
  apply hj.trans
  unfold Station.farLevel at hk
  exact_mod_cast (by omega : k ≤ 2 * cfg.r)

/-- Anchor for reduced linearization, via blue decay at the limiting station. -/
public theorem e_wave (hk : 1 ≤ k) (hl : k ≤ Station.farLevel cfg) :
    Anchored k s ((moving s).eWave g) ((fixed s).eWave (flatStation.g s)) := by
  refine h.make r hk (moving_input r s h.per) Inp.eCoeff (fun _ _ _ => rfl) ?_ ?_
  · intro x hx y hy cv
    exact Frozen.eWave_cvJet (h.cv _ hx _ hy cv) ((r.side s).good y hy).temporal
      (Frozen.data_cvJet (aux_cv r s _ _ hx _ hy cv) (CvJet.const cv_const)
        (CvJet.const cv_const))
  · rintro rfl j hj hle
    have := r.ready
    have hb := bare_blue r.flat.bg
    exact (hb.reduced hb.toOptic.e_like ((by norm_num : (1:ℝ)/2 < 1).trans_le hj)
      (late hl hle)).mono (by norm_num)

/-- Anchor for constraint wave, similarly, allowing the auxiliary to be extended. -/
public theorem c_wave (hk : 1 ≤ k) (hl : k ≤ Station.farLevel cfg)
    {p : ℋ Frozen}
    (per : Ev (Periodic (p.input g) Δ))
    (c : JetsCv (k+1) (tube 1) p.a (fixed s).a) :
    Anchored k s (p.cWave g) ((fixed s).cWave (flatStation.g s)) := by
  refine h.make r hk per Inp.cCoeff (fun _ _ _ => rfl) ?_ ?_
  · intro x hx y hy cv
    exact Frozen.cWave_cvJet ((h.cv _ hx _ hy cv).lower (by gcongr; norm_num))
      ((r.side s).good y hy).temporal (c _ hx _ hy cv)
  · rintro rfl j hj hle
    have := r.ready
    have hb := bare_blue r.flat.bg
    exact (hb.constraint hb.toOptic.c_like ((by norm_num : (1:ℝ)/2 < 1).trans_le hj)
      (late hl hle)).mono (by norm_num)

end Host

end Bare

/-!
## Slow solver by smoothing

For sources of sufficiently small bandwidth use the exact finite-order
solver, then smooth. Size cost corresponds to a fixed number of
derivatives on the source. The bandwidth increment need only suffice
for high accuracy at the desired order from the top derivative estimate.
-/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem starts_blur [Epoch] (mk : MarkersX)
    {s : Side} {a a' h : ℋ ℝ} {b : ℝ} {u : ℋ (X 4 → F)}
    (ha : Ev (a' ≤ a)) (hl : H.Lo 0 (a-a'))
    (hp : Ev (0 ≤ h)) (hb : H.Bd b h) (hneg : b < 0)
    (hu : Ev (StartsX s a u)) :
    Ev (StartsX s a' (H.blur .omni h u)) := by
  obtain ⟨C, hC, mp⟩ := mk.point
  have hs := (((H.const_bd C).div mk.delta.2).mul hb).ev_lt hl (by simpa)
  evt [ha, hp, hu, mp, hs]
  intro x hx
  rw [H.blur_congr (g := 0) BlurWindow.omni_valid, H.blur_zero]
  · rfl
  · rw [BlurWindow.omni_reads hp]
    intro y hy
    apply hu
    have hc : 0 ≤ C/rimDelta :=
      div_nonneg (zero_le_one.trans hC) mp.delta_pos.le
    have hy := (mp.start_dist s y x).trans (mul_le_mul_of_nonneg_left hy hc)
    rw [Real.norm_of_nonneg (mul_nonneg hc hp), Real.norm_of_nonneg (sub_nonneg.mpr ha)] at hs
    rw [Real.dist_eq] at hy
    price only [hx, ((le_abs_self _).trans hy).trans_lt hs]

end

variable [Epoch] {s : Side}
variable {a a' b T : ℋ ℝ} {d σ σ' : ℝ} {m j : ℕ}
variable {L : ℋ (LinearEq ι)} {f : ℋ (Field4 ι)}

/-- Smooth approximate solver with power estimates.
Insert small caps σ < σ'; support retreats by a margin
allowed arbitrarily small with subpower inverse. -/
public theorem Exact.smooth (ex : Exact m s L) (mk : MarkersX)
    (hl : (View.of H (tube 1)).Low j 0 L)
    (hjm : j+2 ≤ m) (hs : 0 ≤ σ) (hs' : 0 < σ')
    (ha : Ev (a ∈ Icc 0.25 60)) (ha' : Ev (a' ≤ a)) (hg : H.Lo 0 (a - a'))
    (hb : Cv b 0) (ht : Ev (∃ n : ℕ, n > 0 ∧ T = n * Δ))
    (hf : Ev (PerX T f ∧ StartsX s a f)) (hband : (View.all H _).Band 0 σ d f) :
    ∃ u : ℋ (Field4 ι), Ev (COn ⊤ u univ ∧ PerX T u ∧ StartsX s a' u) ∧
      (View.all H _).Band 0 σ' (d + 22*σ) u ∧
      (View.of H (zoneX s 0.2 b)).Low j
        (d + ((m:ℝ)+20)*σ - ((m:ℝ)-((j:ℝ)+2))*σ') (single L u - f) := by
  obtain ⟨v, hv, h⟩ := ex a b T ha hb ht f hf ⟨_, hband (m+20)⟩
  have hm2 : 2 ≤ m := le_trans (Nat.le_add_left ..) hjm
  have hv2 : (View.all H _).Low 2 (d + 22*σ) v := by
    apply h 2 le_rfl hm2
    simpa [max_eq_left hs] using hband 22
  have hvm : (View.all H _).Low m (d + ((m:ℝ)+20)*σ) v := by
    apply h m hm2 le_rfl
    simpa [max_eq_left hs] using hband (m+20)
  let w : ℋ ℝ := H.val ^ (-σ')
  have hp : Ev (0 < w) := Ev.all (Real.rpow_pos_of_pos H.pos _)
  have mag : H.Mag (-σ') w := H.pow_mag _
  let u : ℋ (Field4 ι) := H.blur .omni w v
  have reg : Ev (COn ⊤ u univ) := by
    evt [hv2.blur_smooth H.blurry_omni hp View.all_access] with h
    exact fun _ _ => h.contDiffAt
  have start : Ev (StartsX s a' u) := starts_blur mk ha' hg
    (by evt [hp]; exact hp.le) mag.1 (neg_neg_of_pos hs') (by evt [hv]; exact hv.2.1)
  refine ⟨u, ?_, (hv2.blur_band H.blurry_omni hp mag.2 View.all_access).lower (by decide), ?_⟩
  · evt [reg, start, hv]
    exact ⟨reg, perX_blur hv.1 .., start⟩
  · have he := hvm.blur_error H.blurry_omni hp hs'.le mag.1 View.all_access hjm
    have hh := (he.restrict View.of_sub_all).single hl
    rw [max_self, add_zero, Nat.cast_add, Nat.cast_ofNat] at hh
    refine (hh.restrict (View.of_sub (s := zoneX s 0.2 b)
      (Ev.all fun hx => hx.1))).germ ?_
    intro x hx
    change Ev (x ∈ _) at hx
    have hvreg : Ev (COn 2 v univ) := low_regular (hv2.restrict View.of_sub_all)
    evt [hx, hv, reg, hvreg]
    filter_upwards [hv.2.2 x hx] with y hy
    exact (single_sub L ((reg y trivial).lower le_top) (hvreg y trivial)).trans
      (congrArg (single L u y - ·) hy)

open ER

public theorem Host.lin_germ {k : ℕ} {g : ℋ TenF}
    (h : Host k s g) (r : Reference) (t : ℋ Frozen)
    (u : ℋ TenF) (hu : Ev (COn 2 u univ)) :
    Ev (∀ x ∈ tube 1, single (t.eWave g) u =ᶠ[𝓝 x] t.linF g u) := by
  evt [h.good r, hu] with ht hu
  intro x hx
  filter_upwards [ht x hx] with y hy
  exact (t.linF_eq_acc hy (hu y trivial)).symm

omit [Epoch] in
/-- Sufficient numerical condition for error gain. -/
public theorem blur_budget {m j : ℕ} {d σ σ' g e : ℝ}
    (hjm : j + 2 ≤ m)
    (hs : σ ≤ 1) (hg : g ≤ 1) (hs' : σ + g ≤ σ')
    (hb : e + 2*((j:ℝ)+22) ≤ (m:ℝ) * g) :
    d + ((m:ℝ)+20)*σ - ((m:ℝ)-((j:ℝ)+2))*σ' ≤ d - e := by
  have hp : 0 ≤ (m:ℝ)-((j:ℝ)+2) := sub_nonneg.mpr (by exact_mod_cast hjm)
  price only [hp, hs, hg, hs', hb]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX
