module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Harbor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Fountain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Tariff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetAlchemy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.ActorsPastel

/-!
# Cap voyage tests

Completing cap footprint obligations for the relay.
See ADS rgeo, rattach on pencil coverage, paths,
renewal and the usage of alternate simulations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section
open scoped KSolve

/-!
## Voyages along cap rays

Their end behavior, and reaching shore on both ends.
-/

section
open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

variable [Zoom] [Request] [Design] [Block]

open Jetty DSL ZoomCalc.BigZ

namespace Ground

variable (p : Ground)

@[expose] section

def dose (l : Launch K) : K := l 2 / p.L^2

def span : Set K := Set.Icc (-1.9 * p.L) (1.9 * p.L)

/-- Wider working interval. -/
def time (t : K) : Prop := |t| ≤ 3*p.L

end

theorem span_zero : 0 ∈ p.span := ⟨by ks p.park [],by ks p.park []⟩

theorem time_zero : p.time 0 := by unfold time; ks p.park []

theorem time_of {t} (ht : t ∈ p.span) : p.time t := by
  unfold time; ks p.park [ht.1,ht.2]

theorem span_of {t} (ht : |t| ≤ 1.5*p.L) : t ∈ p.span :=
  ⟨by ks p.park [ht],by ks p.park [ht]⟩

variable [Forecast]

@[expose] section

def course (b i v l t) := p.pos b i v (l,t)

/-- Unprojected path in pocket coordinates. -/
def track (b i v l t) := (p.ride b i v).f.pos (l,t)

end

variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]

/-- Label assumptions for a voyage. -/
structure Voyage (b : Brochure) (w : ℝ) (_ : Seat) (_ : K) (l : Launch K) : Prop where
  year : p.Tour b w
  base : 0.00029 ≤ p.dose l
  top : p.dose l ≤ 1.02

namespace Voyage
variable {p} {b w i v l} (r : p.Voyage b w i v l)
include r

local notation "f" => p.course b i v l
local notation "g" => p.track b i v l

theorem strip {t} (ht : p.time t) : p.park.Strip 40 4 (l,t) := by
  unfold time at ht
  exact ⟨show |p.dose l| < _ by ksolve [r.base,r.top],
         show |t/p.L| < _ by ks p.park [ht]⟩

theorem box {t} (ht : p.time t) : p.park.Box (l,t) :=
  ((r.strip ht).mono (by norm_num) (by norm_num)).box

theorem core {t} (ht : t ∈ p.span) : p.park.Strip 2 2 (l,t) :=
  ⟨show |p.dose l| < _ by ksolve [r.base,r.top],
   show |t/p.L| < _ by ks p.park [ht.1,ht.2]⟩

theorem sea {t} (ht : p.time t) : p.park.Sea (g t) :=
  (r.year.safe i v).sea_at (r.box ht)

theorem pos {t} (ht : p.time t) : p.J i (g t) = f t :=
  r.year.x_pos _ _ (r.strip ht)

theorem depth {t} (ht : p.time t) : p.level (f t) = g t 2 :=
  r.year.x_level _ _ (r.strip ht)

variable [Observatory]

theorem inlet {t} (ht : p.time t) (k : 0 ≤ p.level (f t)) :
    p.Inlet b i v (f t) (g t) :=
  r.year.launch _ _ (r.strip ht) r.top k

theorem m {t} (ht : p.time t) : p.m b i v (f t) = p.dose l :=
  r.year.spool _ _ (r.strip ht)

theorem location {t} (ht : p.time t) (k : 0 ≤ p.level (f t)) :
    p.Location (f t) :=
  r.year.route.placed (r.inlet ht k).grid

theorem clean {t} (ht : t ∈ p.span) (k) :
    p.value b i k v (f t) = p.cleanValue b i (p.dose l) (p.ratio b k (f t)) :=
  r.year.clean (r.core ht) _ _ _

/-- Value away from the taper. -/
@[expose] def fareAt (p : Ground) (b : Brochure) (i : Seat) (M : K) :=
  clip (min ((p.height i - M) / b.slip.dial.Δ - 50) (1e6*(M-0.003)))

theorem fare {t} (ht : t ∈ p.span)
    (k : 0.47 * b.slip.dial.Hdiam ≤ p.level (f t)) :
    p.value b i .full v (f t) = fareAt p b i (p.dose l) := by
  rw [r.clean ht,cleanValue, ← min_assoc]
  have e := (ratio_ge (r.year.tide_pos .full)).mpr k
  exact clip_min (by ksolve [e])

/-! ## Secants in regular time -/

variable {s t : K}

theorem drift (ht : p.time t) (hs : p.time s) :
    size (g t - g s - (t-s) • p.park.vec i) ≤ 2*p.ε 604 * |t-s| :=
  (r.year.safe i v).secant (r.box ht).label (r.box ht).time (r.box hs).time

theorem secant (ht : p.time t) (hs : p.time s) :
    |p.level (f t) - p.level (f s) + p.park.accel i / 2 * (t+s) * (t-s)| ≤
    20*p.ε 602 * p.L * |t-s| := by
  rw [r.depth ht,r.depth hs,mul_assoc _ (t+s), ← sq_sub_sq]
  exact (r.year.safe i v).secant_x (r.box ht).label (r.box ht).time (r.box hs).time

theorem lat (ht : p.time t) (hs : p.time s) :
    |(g t 3 - g s 3) - (t-s)| ≤ 0.02 * |t-s| := by
  have h : |(g t 3 - g s 3) - (t-s)*p.park.vy i| ≤ _ :=
    size_vector_le_iff.mp (r.drift ht hs) 3
  ks p.park [h,(r.year.safe i v).pilot.vy i]

theorem accel : |p.park.accel i - 1| ≤ 0.023 :=
  (r.year.safe i v).pilot.accel i

theorem travel (ht : p.time t) (hs : p.time s) :
    size (g t - g s) ≤ 2*|t-s| := by
  kv p.park [r.drift ht hs,((r.year.safe i v).pilot.target i).speed]

theorem drop_pos (ht : p.time t) (hs : p.time s) (hs' : 0.01*p.L ≤ s) (h : s ≤ t) :
    p.level (f t) + p.ε 611 * |t-s| ≤ p.level (f s) := by
  have e : 30*p.ε 602*p.L + p.ε 611 ≤ p.park.accel i / 2 * (t+s) := by
    ks p.park [hs',h,r.accel]
  ks p.park [e,h,r.secant ht hs]

theorem drop_neg (ht : p.time t) (hs : p.time s) (hs' : s ≤ -(0.01*p.L)) (h : t ≤ s) :
    p.level (f t) + p.ε 611 * |t-s| ≤ p.level (f s) := by
  have e : 30*p.ε 602*p.L + p.ε 611 ≤ -(p.park.accel i / 2 * (t+s)) := by
    ks p.park [hs',h,r.accel]
  ks p.park [e,h,r.secant ht hs]

theorem parabola (ht : p.time t) :
    |p.level (f t) / p.L^2 - p.dose l + p.park.accel i / 2 * (t/p.L)^2| ≤ p.ε 601 := by
  rw [r.depth ht]
  exact (r.year.safe i v).deep (r.box ht)

theorem deep (ht : p.time t) (e : |t| ≤ 0.01*p.L) : p.ε 611 ≤ p.level (f t) := by
  ks p.park [r.parabola ht,r.base,r.accel,e]

theorem early (ht : p.time t) (e : 0 ≤ p.level (f t)) : t ∈ p.span := by
  apply p.span_of
  ks p.park [r.parabola ht,r.top,r.accel,e]

/-! ## Cruise and crossing -/

theorem lip (ht : p.time t) (hs : p.time s) :
    size (f t - f s) ≤ p.M 603 * |t-s| := by
  rw [← r.pos ht, ← r.pos hs]
  exact (r.year.coast.lip _ (r.sea ht) (r.sea hs)).trans (by ks p.park [r.travel ht hs])

theorem lifts : Lifts f :=
  (r.year.ready i).pose.lifts.comp
    ((LiftsOn.const v).pair ((LiftsOn.const l).pair .id)) (fun _ _ => trivial)

theorem level_lifts : Lifts (fun t => p.level (f t)) :=
  r.year.route.level_lifts.comp r.lifts (fun _ _ => trivial)

theorem cruise {a z} (sub : Set.Icc a z ⊆ p.span) (le : a ≤ z) :
    Cruise p.hall.h f a z := by
  have y := (sub (Set.left_mem_Icc.mpr le)).1
  have x := (sub (Set.right_mem_Icc.mpr le)).2
  refine ⟨r.lifts.mono (Set.subset_univ _), p.M 603, inv_pos.mpr (p.park.pos _),
    by ks p.park [x,y], fun t ht s hs => r.lip (p.time_of (sub ht)) (p.time_of (sub hs)),
    0,?_⟩
  have small {x} (h : p.ε 603 ≤ x) : p.ε 603 ≤ K.sqrt x := by
    ks p.park [h,K.sqrt_nonneg x,K.sq_sqrt ((p.park.pos _).le.trans h)]
  intro t ht s hs _ _ _ _
  ks p.park [x,y,ht.1,hs.2,small (small r.year.route.h)]

theorem shores {y} (hy : 0 ≤ y) (k : y < p.ε 611) :
    ∃ a ∈ p.span, ∃ z ∈ p.span, a ≤ 0 ∧ 0 ≤ z ∧
      p.level (f a) = y ∧ p.level (f z) = y ∧
      ∀ t, p.time t → (y ≤ p.level (f t) ↔ t ∈ Set.Icc a z) := by
  have base : y ≤ p.level (f 0) :=
    k.le.trans (r.deep p.time_zero (by ks p.park []))
  have iv (t) (e : |t| = 3*p.L) :
      ∃ u ∈ Set.uIcc 0 t, u ∈ p.span ∧ p.level (f u) = y := by
    have low : p.level (f t) ≤ y := by
      by_contra! j
      have b := r.early e.le (hy.trans j.le)
      ks p.park [e,b.1,b.2]
    obtain ⟨u,h,m⟩ := intermediate_valueZ (r.level_lifts.mono (Set.subset_univ _))
      (Set.mem_uIcc.mpr (.inr ⟨low,base⟩))
    exact ⟨_,h,r.early (by unfold time; ksolve [e,h.1,h.2]) (hy.trans_eq m.symm),m⟩
  obtain ⟨a,n,h,e⟩ := iv (-(3*p.L)) (by ks p.park [])
  obtain ⟨z,m,g',d⟩ := iv (3*p.L) (by ks p.park [])
  have an : a ≤ 0 := by ks p.park [n.2]
  have zn : 0 ≤ z := by ks p.park [m.1]
  have ta := p.time_of h
  have tz := p.time_of g'
  have a' : a ≤ -(0.01*p.L) := by
    by_contra! j
    exact k.not_ge ((r.deep ta (by ksolve [an,j])).trans_eq e)
  have z' : 0.01*p.L ≤ z := by
    by_contra! j
    exact k.not_ge ((r.deep tz (by ksolve [zn,j])).trans_eq d)
  refine ⟨_,h,_,g',an,zn,e,d,fun t ht => ⟨fun high => ⟨?_,?_⟩, fun hu => ?_⟩⟩
  · by_contra! j
    ks p.park [r.drop_neg ht ta a' j.le,j,e,high]
  · by_contra! j
    ks p.park [r.drop_pos ht tz z' j.le,j,d,high]
  · rcases le_total t (-(0.01*p.L)) with l|l
    · ks p.park [e,r.drop_neg ta ht l hu.1]
    rcases le_total (0.01*p.L) t with h|h
    · ks p.park [d,r.drop_pos tz ht h hu.2]
    exact k.le.trans (r.deep ht (abs_le.mpr ⟨l,h⟩))

open D.Geo

omit [Observatory] in
theorem sight (ht : p.time t) :
    Sight p.hall.ann (f t) (if i.south then -g t 3 else g t 3) := by
  rw [← r.pos ht, J, Stone.chart]
  have a := r.year.route.regular
  have band : ∀ u, p.hall.ann.pocket u ∈ p.hall.ann.band → u ∈ p.hall.ann.pocketBand :=
    fun _ hu => hu
  have h := Sight.of_pocket a (band (g t) (r.year.coast.sea i.south (r.sea ht)).band)
  cases i.south
  · exact h
  · obtain ⟨q,hq,e,n⟩ := h
    refine ⟨T.Glide.flip q,hq,?_,?_⟩
    · rw [a.chart_flip hq,e]
      funext j; fin_cases j <;> rfl
    · change _ * -q 3 = -g t 3
      rw [mul_neg,n]

theorem pull {y : Brochure} (e : y.hall = p.hall)
    (hs : p.time s) (ht : p.time t)
    (dir : (s ≤ t ∧ -(0.001*p.L) ≤ s) ∨ (t ≤ s ∧ s ≤ 0.001*p.L)) :
    Gulf.Pull y (f s) (f t) := by
  unfold Gulf.Pull Gulf.collar; rw [e]
  intro k
  change p.level (f s) ≤ 2*p.ε 630 at k
  have far : 0.01*p.L < |s| := by
    by_contra! m
    ks p.park [k,r.deep hs m]
  refine ⟨_,_,r.sight hs,r.sight ht,?_⟩
  have lat := r.lat ht hs
  have drop : p.level (f t) + p.ε 611 * |t-s| ≤ p.level (f s) := by
    rcases dir with ⟨h,j⟩|⟨h,j⟩
    · exact r.drop_pos ht hs (by ks p.park [far,j]) h
    · exact r.drop_neg ht hs (by ks p.park [far,j]) h
  refine le_trans (add_le_add le_rfl ?_) drop
  change p.ε 630 * _ ≤ _
  split <;> ks p.park [lat]

/-! ## Comparison along an orbit -/

/-- Direction toward a slot with higher z. -/
private theorem ahead {j} (ht : p.time t) (hs : p.time s)
    (T : p.Grid i (f t) (g t)) (S : p.Grid i (f s) (g s)) (e : i.Same j)
    (sep : i ≠ j)
    (dir : if i.c ≤ j.c then s ≤ t else t ≤ s) :
    p.m b j v (f t) ≤ p.m b j v (f s) := by
  have a := r.year.secant T S v
  have c := r.year.secant (T.same e) (S.same e) v
  rw [r.m ht,r.m hs,sub_self] at a
  have dz : p.z j (g t) - p.z j (g s) = p.z i (g t) - p.z i (g s) := by
    rw [p.same_z e,p.same_z e,add_sub_add_right_eq_sub]
  rw [dz] at c
  let C k := p.park.bend k * (p.z k (g t) + p.z k (g s))
  have coeff : |(C i - C j) - (j.c - i.c)| ≤ 0.03 := by
    have near k (h : i.Same k) :
        |C k - 0.5*(p.z k (g t) + p.z k (g s))| ≤ 0.01 := by
      unfold C; rw [← sub_mul]; ksolve [r.year.bend k,(T.same h).z,(S.same h).z]
    have n := near j e
    rw [p.same_z e,p.same_z e] at n
    ksolve [n,near i (.refl _)]
  have ci : |C i| ≤ 4 := by unfold C; ksolve [r.year.bend i,T.z,S.z]
  set z := p.z i (g t) - p.z i (g s)
  have zh : |p.L*z - (t-s)| ≤ 0.02*|t-s| := by
    unfold z Ground.z Park.z
    rw [← sub_div,sub_sub_sub_cancel_right,mul_div_cancel₀ _ p.L_pos.ne']
    exact r.lat ht hs
  have lead : 0.4 * |z| ≤ C i * z - C j * z := by
    rw [← sub_mul]
    split at dir
    · have k : 0 ≤ z := by ksolve [zh,p.L_pos,dir]
      rw [abs_of_nonneg k]
      exact mul_le_mul_of_nonneg_right (by ksolve [coeff,e.sep sep,‹i.c ≤ j.c›]) k
    · have k : z ≤ 0 := by ksolve [zh,p.L_pos,dir]
      rw [abs_of_nonpos k,mul_neg,← neg_mul]
      exact mul_le_mul_of_nonpos_right (by ksolve [coeff,e.sep sep,‹¬i.c ≤ j.c›]) k
  have small : size (g t - g s) ≤ 4 * |z| := by ks p.park [zh,r.travel ht hs]
  set D := p.d (g t) - p.d (g s)
  change |0 - (D+C i*z)| ≤ _ at a
  change |_ - (D+C j*z)| ≤ _ at c
  have low : |D| ≤ 8*|z| := by ks p.park [ci,small,a]
  have fee : p.ε 600 * (|D|+|z|) + p.ε 641 * size (g t - g s) ≤ 0.1 * |z| := by
    ks p.park [low,small]
  have L := (abs_le.mp (a.trans fee)).1
  have R := (abs_le.mp (c.trans fee)).2
  ksolve [L,R,lead]

/-- Where this slot isn't completely full, an overlapping slot
cannot have very low launch depth. -/
theorem enough {j x u} (S : p.Grid i x u) (e : i.Same j) (sep : i ≠ j)
    (k : 0.47 * b.slip.dial.Hdiam ≤ p.level x)
    (t : p.value b i .full v x < 30) :
    0.0031 ≤ p.m b j v x := by
  by_contra! low
  have fx := (show 0 ≤ 0.47 * b.slip.dial.Hdiam by ksolve [r.year.Hdiam.1]).trans k
  have m := r.year.other (S.same e) fx e.symm sep.symm
    (low.le.trans (by norm_num))
  apply t.ne
  exact r.year.ingress S ((ratio_ge (r.year.tide_pos .full)).mpr k)
    (le_trans (by norm_num) m.1) (by unfold Ground.D; ks p.park [r.year.high i,r.year.Δ,m.2])

/-- While both points keep adequate depth and the first slot
is not too high, moving toward another slot doesn't decrease
its value. -/
theorem stronger {j} (sep : i ≠ j) (hs : s ∈ p.span) (ht : t ∈ p.span)
    (ks' : 0.47 * b.slip.dial.Hdiam ≤ p.level (f s))
    (kt : 0.47 * b.slip.dial.Hdiam ≤ p.level (f t))
    (low : p.value b i .full v (f s) < 30)
    (dir : if i.c ≤ j.c then s ≤ t else t ≤ s) :
    p.value b j .full v (f s) ≤ p.value b j .full v (f t) := by
  rcases le_or_gt (p.value b j .full v (f s)) (-70) with z|z
  · exact z.trans (p.range ..).1
  have base : 0 ≤ 0.47*b.slip.dial.Hdiam := by ksolve [r.year.Hdiam.1]
  have S := (r.inlet (p.time_of hs) (base.trans ks')).grid
  have T := (r.inlet (p.time_of ht) (base.trans kt)).grid
  obtain ⟨_,u⟩ := (r.year.access z).tight r.year.toLive
  have n := u.inlet r.year.toLive
  have e := (S.both r.year.coast n.grid).1
  have m := r.ahead (p.time_of ht) (p.time_of hs) T S e sep dir
  have j' : p.Inlet b j v (f t) (g t) :=
    ⟨T.same e, le_trans (by norm_num) (T.nonneg r.year.coast (base.trans kt)),m.trans n.top⟩
  have low' : p.value b i .full v (f t) < 30 := by
    rwa [r.fare ht kt, ← r.fare hs ks']
  rw [r.year.upper n (r.enough S e sep ks' low) ((ratio_ge (r.year.tide_pos .full)).mpr ks'),
      r.year.upper j' (r.enough T e sep kt low') ((ratio_ge (r.year.tide_pos .full)).mpr kt)]
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub
    (div_le_div_of_nonneg_right (sub_le_sub le_rfl m) r.year.Δ.1.le) le_rfl))

end Voyage

/-- One point of a voyage. -/
structure Stops (b : Brochure) (w : ℝ) (i : Seat) (v : K) (l : Launch K)
    (s : K) (x : K4) : Prop extends p.Voyage b w i v l where
  span : s ∈ p.span
  place : p.course b i v l s = x

variable [Observatory]
variable {p} {b w i v x}

namespace Stops
variable {l s} (r : p.Stops b w i v l s x)
include r

theorem launch_dose : p.dose l = p.m b i v x :=
  r.place ▸ (r.toVoyage.m (p.time_of r.span)).symm

theorem same {t} (k : 0.47 * b.slip.dial.Hdiam ≤ p.level x)
    (ht : t ∈ p.span)
    (kt : 0.47 * b.slip.dial.Hdiam ≤ p.level (p.course b i v l t)) :
    p.value b i .full v (p.course b i v l t) = p.value b i .full v x := by
  rw [← r.place] at k ⊢
  rw [r.fare ht kt,r.fare r.span k]

/-- Return to the cap end (on both sides), at 0.6 outer diameter. -/
theorem endpoints (k : 0.6 * b.slip.dial.Hdiam ≤ p.level x) :
    let f := p.course b i v l
    let y := 0.6 * b.slip.dial.Hdiam
    ∃ a z, s ∈ Set.Icc a z ∧ Set.Icc a z ⊆ p.span ∧ Cruise p.hall.h f a z ∧
      p.level (f a) = y ∧ p.level (f z) = y ∧ ∀ t ∈ Set.Icc a z, y ≤ p.level (f t) := by
  obtain ⟨a,ha,z,hz,i,j,n,m,g⟩ := r.shores
    (show 0 ≤ 0.6 * b.slip.dial.Hdiam from mul_nonneg (by norm_num) r.year.Hdiam.1.le)
    (by ks p.park [r.year.Hdiam.2])
  have sub : Set.Icc a z ⊆ p.span := Set.Icc_subset_Icc ha.1 hz.2
  rw [← r.place] at k
  exact ⟨_,_,(g s (p.time_of r.span)).mp k,sub,r.cruise sub (i.trans j),n,m,
    fun t ht => (g t (p.time_of (sub ht))).mpr ht⟩

end Stops

theorem Tour.stops (h : p.Tour b w) {k} (a : p.Access b i k v x) :
    ∃ l s, p.Stops b w i v l s x := by
  obtain ⟨u,n⟩ := a.inlet h.toLive
  let q := p.coord b i v u
  have t : |q.2 / p.L| ≤ 1.46 := n.time h.toLive
  have m : p.dose q.1 = p.m b i v x := n.depth h.toLive
  exact ⟨q.1,q.2,⟨h,by rw [m]; exact le_trans (by norm_num) a.low,
    by rw [m]; exact n.top⟩,p.span_of (by ks p.park [t]), n.reach h.toLive⟩

end Ground
end

/-!
## Returning through a cap

Dawn and renewal routes. We can go along a cap voyage to
the shallow dock; a point demanding the journey either is
already in dock or is good for an entire voyage.
-/

section
open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

variable [Request] [Design] [Forecast] [Block]

namespace Ground

open Zinc Jetty AxK

variable [Zoom]

omit [Request] [Design] [Forecast] [Block] in
private theorem cyl (x) : srad x ^ 2 = cylrad x ^ 2 + x 3 ^ 2 := by
  have h : 0 ≤ ksp x ⬝ᵥ ksp x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [cylrad,srad,K.sq_sqrt h,K.sq_sqrt (by positivity)]
  rw [dotProduct,Fin.sum_univ_three]
  change x 1 * x 1 + x 2 * x 2 + x 3 * x 3 = _
  simp only [sq]

variable [Grain] [Peaks] [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]

variable {p : Ground} {x : K4}

theorem Tour.bounds {b w} (h : p.Tour b w) (l : p.Location x) :
    0.639 * Zinc.p * srad x ≤ cylrad x ∧
    p.hall.R x ≤ Peaks.peakK (sdir x 2) - p.ε 260 := by
  have r : 3 ≤ srad x := h.radius l
  constructor
  · have f : 0 ≤ cylrad x := K.sqrt_nonneg _
    have g : 0.5 * srad x ≤ cylrad x := by ksolve [r,f,cyl x,l.axial]
    ksolve [g,r,Boundary.p_le]
  · have e : sdir x 2 = Zinc.lat x := by
      change (srad x)⁻¹ * x 3 = _ / max _ (srad x)
      rw [max_eq_right (by ksolve [r]),div_eq_mul_inv,mul_comm]
    rw [e]
    change _ ≤ peak x - _
    ks p.park [Boundary.peak_le x,l.radius.2]

variable [PiecerAll] [Iron] [Observatory]

namespace Crew
variable {c w} (C : p.Crew c w)
include C

omit [Observatory] in
theorem first : p.Tour c.y (w false) := C.tour false

variable {i : Seat} {v : K}

theorem jewel (age : c.y.slip.age = 0) (k : 0.6*c.y.slip.dial.Hdiam ≤ p.level x)
    (z : p.value c.y i .full v x = 30) :
    jewelZone c v i.token x := by
  obtain ⟨_,g⟩ := (C.first.access (lt_of_lt_of_eq (by norm_num) z.symm)).tight C.first.toLive
  obtain ⟨a,b⟩ := C.first.bounds (C.first.route.placed g.grid)
  unfold jewelZone
  rw [C.venue]
  refine ⟨le_trans (by ksolve [C.first.Hdiam.1]) k,a,b,?_⟩
  intro y hy
  have t := C.first.tiny_blur i (x := (v,x)) (y := (v,y))
    (price_prod_iff.mpr ⟨by rw [Prod.fst_sub,sub_self]; exact .zero,
      (mem_disc.mp hy).price.mono (Budget.dawn C.first.capital.patterns age)⟩)
  have f := t.abs_lt ExactPrice.one.low
  rw [C.value]
  change |_ - p.value c.y i .full v x| < _ at f
  change 19 ≤ p.value c.y i .full v y
  ksolve [f,z]

omit [Observatory] in
theorem dawn_dock (v) (l : p.Location x) (q : 0 ≤ p.level x)
    (k : p.level x ≤ 0.6*c.y.slip.dial.Hdiam) :
    x ∈ (dawnCourse c v).dock := by
  dsimp only [dawnCourse,Set.mem_ofPred]
  rw [C.venue]
  exact ⟨⟨le_trans (by ksolve [c.y.slip.L_pos]) q,
    k.trans (by ksolve [C.first.Hdiam.1])⟩, C.first.admit l (by norm_num)⟩

private theorem path (d : Course) (brief : d.h = p.hall.h)
    (k : 0.6*c.y.slip.dial.Hdiam ≤ p.level x)
    (j : -70 < p.value c.y i .full v x)
    (dock : ∀ y, p.Location y → p.level y = 0.6*c.y.slip.dial.Hdiam → y ∈ d.dock)
    (zone : ∀ y, 0.6*c.y.slip.dial.Hdiam ≤ p.level y →
      p.D c.y i v y = p.D c.y i v x →
      p.value c.y i .full v y = p.value c.y i .full v x → y ∈ d.zone 3) :
    x ∈ d.reach 3 := by
  obtain ⟨_,s,r⟩ := C.first.stops (C.first.access j)
  obtain ⟨a,z,n,g,h,-,e,m⟩ := r.endpoints k
  have less : 0.47*c.y.slip.dial.Hdiam ≤ 0.6*c.y.slip.dial.Hdiam := by
    ksolve [C.first.Hdiam.1]
  have nz := Set.right_mem_Icc.mpr (n.1.trans n.2)
  apply d.via
  rw [brief]
  refine .inr ⟨_,_,_,_,_,h,n,nz,r.place,.inl (dock _ ?_ e),?_⟩
  · exact r.location (p.time_of (g nz)) (le_trans (by ksolve [C.first.Hdiam.1]) (m _ nz))
  · rw [Set.uIcc_of_le n.2]
    intro t ht
    have l := Set.Icc_subset_Icc n.1 (le_refl z) ht
    exact .inl (zone _ (m _ l)
      (by rw [D,r.m (p.time_of (g l)),r.launch_dose]; rfl)
      (r.same (less.trans k) (g l) (less.trans (m _ l))))

theorem dawn (age : c.y.slip.age = 0) (v) (a : Wet p.hall x) :
    x ∈ (dawnCourse c v).reach 3 := by
  obtain ⟨i,_,g⟩ := C.first.penetration a v
  rcases le_total (p.level x) (0.6*c.y.slip.dial.Hdiam) with k|k
  · exact Course.promote _ (.inl (C.dawn_dock v (C.first.route.placed g.grid) g.level k))
  have h := C.first.toLive
  have f := g.solid h h v
  have t := (ratio_ge (h.tide_pos .full)).mpr k
  have z := f.value h h (le_trans (by norm_num) t) v
  refine C.path _ (congrArg Hall.h C.venue) k (lt_of_lt_of_eq (by norm_num) z.symm) ?_ ?_
  · exact fun _ l e => C.dawn_dock v l (by rw [e]; ksolve [h.Hdiam.1]) e.le
  · exact fun _ y _ e => ⟨_,C.valid i,rfl,C.jewel age y (e.trans z)⟩

section Renewal

variable {A δ} (budget : A ∈ Set.Icc (10 : K) 12.5)
variable (price' : δ ∈ Set.Ioc (0 : K) (p.ε 700))

theorem Z (i q v A x) :
    (reply c i.token q).Z false (50+A) (v,x) =
      p.D c.y i v x - (50+A)*c.y.slip.dial.Δ := by
  rw [Reply.Z,C.toBoard.D,C.toBoard.E]
  rfl

omit [Observatory] in
theorem return_dock (v) (k : p.level x ≤ 0.6*c.y.slip.dial.Hdiam) :
    x ∈ (returnCourse c v A δ).dock := by
  dsimp only [returnCourse,Set.mem_ofPred]
  rw [C.venue]
  change p.level x ≤ 1.1*p.ε 630
  ks p.park [k,C.first.Hdiam]

include budget

private theorem route
    (k : 0.6*c.y.slip.dial.Hdiam ≤ p.level x)
    (d : A ≤ p.value c.y i .full v x)
    (z : δ ≤ p.D c.y i v x - (50+A)*c.y.slip.dial.Δ) :
    x ∈ (returnCourse c v A δ).reach 3 := by
  refine C.path _ (congrArg Hall.h C.venue) k
    (lt_of_lt_of_le (by ksolve [budget.1]) d)
    (fun _ _ e => C.return_dock v e.le) ?_
  intro y _ n m
  refine ⟨_,C.valid i,rfl,?_,?_⟩
  · rw [C.value]; exact d.trans_eq m.symm
  · intro _ _
    rw [C.Z,n]
    exact z

include price'

theorem land (g : p.Solid c.y i v x) : x ∈ (returnCourse c v A δ).reach 3 := by
  rcases le_total (p.level x) (0.6*c.y.slip.dial.Hdiam) with k|k
  · exact Course.promote _ (.inl (C.return_dock v k))
  have h := C.first.toLive
  have t := (ratio_ge (h.tide_pos .full)).mpr k
  refine C.route budget (i := i) k ?_ ?_
  · rw [g.value h h (le_trans (by norm_num) t)]
    exact budget.2.trans (by norm_num)
  · ks p.park [g.depth h,budget.2,h.Δ,price'.2]

theorem renewal (v) (a : Wet p.hall x) :
    x ∈ (returnCourse c v A δ).reach 3 :=
  let ⟨_,_,g⟩ := C.first.penetration a v
  C.land budget price' (g.solid C.first.toLive C.first.toLive v)

theorem coated {y} (g : Jetty.coat c v i.token y x)
    (z : δ ≤ (reply c i.token (probe v y)).Z false (50+A) (v,x)) :
    x ∈ (returnCourse c v A δ).reach 3 := by
  rcases le_total (p.level x) (0.6*c.y.slip.dial.Hdiam) with k|k
  · exact Course.promote _ (.inl (C.return_dock v k))
  rw [C.Z] at z
  refine C.route budget k ?_ z
  have s : size (x-y) ≤ p.ε 650 := by
    have f := g.2.2; rw [C.venue] at f; exact f
  have t := C.toBoard.formula g.2.1 (d := false) (y := (v,x)) (s.trans (by ks p.park []))
    .full (le_trans (show 0.47*c.y.slip.dial.Hdiam ≤ _ by ksolve [C.first.Hdiam.1]) k)
  change p.value c.y i .full v x = clip (p.U c.y i v x) at t
  rw [t]
  exact clip_lower (C.first.U_ge.mpr (by ksolve [z,price'.1])) (budget.2.trans (by norm_num))

theorem colony [Show] [Cast] [Fit] (v) : Colony c v A δ .rim where
  landed r h _ _ t := by
    obtain ⟨_,rfl⟩ := exists_seat r h
    exact C.land budget price' ((C.solid ..).mp t)
  coated r g z := by
    obtain ⟨_,rfl⟩ := exists_seat r g.2.1.valid
    exact C.coated budget price' g z
  radial e := by contradiction

end Renewal

theorem flows : Flows c where
  dawn age _ v _ := by rw [C.venue]; exact C.dawn age v
  renewal := by
    intro v A δ
    rw [C.venue]
    exact fun g z _ => C.renewal g z v

end Crew
end Ground

open Zinc
variable [Aperture] [Vista] [Bell] [Rider] [Grain] [Peaks] [PiecerAll] [Iron]

theorem fountain [Show] [Cast] [Fit] [Environment] [Navigation] [Cash] [Policy] [Observatory] :
    Fountain where
  flows hp h := (Ground.crew (p := ground hp) hp h.solo).flows

/-! ## Passing through overlaps -/

end

section
open Jetty ZoomCalc Silo Wallet Gulf

variable [Zoom] [Request] [Design] [Forecast] [Block]

namespace Ground

/-- Canvas propagation input: a scored stop away from
the very end of the voyage ensures passage of the paint.
Any return via the canvas is again on the voyage. -/
structure Banner [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]
    (p : Ground) (b : Brochure) (w : ℝ) : Prop where
  full {i v x l s} : p.Stops b w i v l s x →
    0 ≤ p.value b i .full v x → 0.6*b.slip.dial.Hdiam ≤ p.level x →
    (p.piece b i .full v).shine l = 1 ∧ (p.piece b i .full v).canvas (l,s) = 1
  returnTrip {i v l t} : 0 < (p.piece b i .full v).canvas (l,t) →
    t ∈ p.span ∧ 0 ≤ p.level (p.course b i v l t)

variable [Loom]

abbrev retire (b : Brochure) (v : K) : Set K4 := {x | Salvage b 2 10 v x}

variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar] [Observatory]
variable {p : Ground} {b w i v x}

namespace Stops
variable {l s} (r : p.Stops b w i v l s x)
include r

theorem retires (q : 0 ≤ p.level x) (e : p.level x ≤ 0.9*b.slip.dial.Hdiam) :
    x ∈ retire b v := by
  rw [← r.place] at q e ⊢
  right
  rw [r.year.venue]
  exact ⟨q,e,r.year.admit (r.location (p.time_of r.span) q) (by norm_num)⟩

theorem persists (q : 0 ≤ p.level x) (e : x ∉ retire b v) :
    0.6*b.slip.dial.Hdiam ≤ p.level x :=
  le_trans (by ksolve [r.year.Hdiam.1]) (lt_of_not_ge (mt (r.retires q) e)).le

theorem tide (e : x ∉ retire b v) (d : 0 ≤ p.value b i .full v x) :
    0.6*b.slip.dial.Hdiam ≤ p.level x :=
  r.persists ((r.year.access (lt_of_lt_of_le (by norm_num) d)).positive r.year.toLive) e

theorem escort (g : p.Banner b w) (e : x ∉ retire b v) (d : 0 ≤ p.value b i .full v x) :
    Span (p.half b i .full v).wing
      {y | y ∉ retire b v → min 2 (p.value b i .full v x) ≤ p.value b i .full v y} x := by
  have k := r.tide e d
  obtain ⟨f,n⟩ := g.full r d k
  refine ⟨(l,s), r.place, le_trans (by norm_num) f.ge,le_trans (by norm_num) n.ge,?_⟩
  intro t ht a
  obtain ⟨u,q⟩ := g.returnTrip (i := i) (v := v) (l := l) (t := t)
    (lt_of_lt_of_le (by norm_num) ht)
  exact (min_le_right ..).trans_eq
    (r.same (le_trans (by ksolve [r.year.Hdiam.1]) k) u (le_trans
      (by ksolve [r.year.Hdiam.1])
      ((Stops.mk r.toVoyage u rfl).persists q a))).symm

end Stops

variable [PiecerAll] [Show] [Cast] [Fit]

namespace Tour
section
omit [Zoom] [Loom] [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar] [Observatory]

theorem uses_self (i : Seat) : uses .rim i.slot (i.color,i.south) :=
  by
    unfold uses adm
    rw [cast_piece]
    exact ⟨i.color_mem, congrArg Seat.slot i.ofColor_color⟩

theorem of_uses {n a} (u : uses .rim n a) :
    ∃ i : Seat, n = i.slot ∧ a = (i.color,i.south) := by
  unfold uses adm at u
  rw [cast_piece] at u
  exact ⟨_,u.2.symm,Prod.ext (Seat.color_ofColor u.1 _).symm (Seat.south_ofColor ..).symm⟩

theorem of_slot {n} (u : n ∈ (Piecer.piece .rim).slots) :
    ∃ i : Seat, n = i.slot := by
  rw [cast_piece] at u
  exact ⟨_,(Seat.slot_ofSlot u).symm⟩

end

variable (h : p.Tour b w)
include h

section
omit [Loom] [Observatory]

theorem deck (i k v) :
    ((Piecer.piece .rim).deckK b.print (b.ledger v) i.color).half k i.south =
      p.half b i k v := by
  obtain ⟨_,e⟩ := h.event
  rw [cast_piece]
  dsimp only [recipe,Annual.deck]
  rw [annual_ground e,Seat.ofColor_color]
  rfl

theorem pen (i v) :
    Jetty.pen b .rim (i.color,i.south) v = (p.half b i .full v).wing :=
  congrArg _ (h.deck ..)

theorem apron (i v) : (silk .rim b i.slot v).apron = p.value b i .full v := by rw [h.silk_eq];rfl

end

theorem visa (g : p.Banner b w) (v) :
    Visa b.hall.h (Piecer.piece .rim).slots (uses .rim) (retire b v)
      (fun i => (silk .rim b i v).val false)
      (fun i => (silk .rim b i v).apron)
      (fun _ _ => 1) (fun a => Span (Jetty.pen b .rim a v)) where
  cover k _ _ := by
    obtain ⟨i,rfl⟩ := of_slot k
    refine ⟨_,k,?_⟩
    rw [h.val,h.apron]
    exact min_le_right ..
  gate_cover k _ _ := by
    obtain ⟨i,rfl⟩ := of_slot k
    exact ⟨_,uses_self i,le_rfl⟩
  span _ u e d _ := by
    obtain ⟨i,rfl,rfl⟩ := of_uses u
    rw [h.apron] at d
    rw [h.pen,h.apron,h.val]
    obtain ⟨_,_,r⟩ := h.stops (h.access (lt_of_lt_of_le (by norm_num) d))
    exact r.escort g e d
  orbit := by
    intro _ x k
    obtain ⟨i,rfl⟩ := of_slot k
    rw [h.apron,h.venue]
    intro nx d
    obtain ⟨l,s,r⟩ := h.stops (h.access (lt_of_lt_of_le (by norm_num) d))
    have n := r.tide nx d
    have u := le_trans (show 0.47*b.slip.dial.Hdiam ≤ _ by ksolve [h.Hdiam.1]) n
    obtain ⟨a,z,c,sub,hc,ea,ez,high⟩ := r.endpoints n
    let f := p.course b i v l
    have up t ht : 0.47*b.slip.dial.Hdiam ≤ p.level (f t) :=
      le_trans (by ksolve [h.Hdiam.1]) (high t ht)
    have endpoint {t} (ht : t ∈ Set.Icc a z) (e : p.level (f t) = 0.6*b.slip.dial.Hdiam) :
        f t ∈ retire b v :=
      (Stops.mk r.toVoyage (sub ht) rfl).retires
        (show 0 ≤ p.level (f t) by ksolve [h.Hdiam.1,e])
        (e.le.trans (by ksolve [h.Hdiam.1]))
    refine ⟨_,_,_,_,c,r.place,hc,
      endpoint (Set.left_mem_Icc.mpr (c.1.trans c.2)) ea,
      endpoint (Set.right_mem_Icc.mpr (c.1.trans c.2)) ez,
      fun t ht _ => ⟨(min_le_right ..).trans_eq (r.same u (sub ht) (up t ht)).symm,
        fun _ _ _ => min_le_left ..⟩,?_⟩
    intro low _ _ jk
    obtain ⟨j,rfl⟩ := of_slot jk
    rw [h.apron]
    intro lt d
    have sep : i ≠ j := fun e => lt.ne (congrArg _ e)
    have step {t} (ht : t ∈ Set.Icc a z) (dir : if i.c ≤ j.c then s ≤ t else t ≤ s) :
        p.value b i .full v x < p.value b j .full v (f t) := by
      refine d.trans_le ?_
      rw [← r.place] at u low ⊢
      exact r.stronger sep r.span (sub ht) u (up t ht) (low.trans_lt (by norm_num)) dir
    by_cases e : i.c ≤ j.c
    · right
      intro t ht _ eq
      rw [Set.uIcc_of_le c.2] at ht
      exact ((step ⟨c.1.trans ht.1, ht.2⟩ (by rw [ite_eq_left e]; exact ht.1)).ne eq.symm).elim
    · left
      intro t ht _ eq
      rw [Set.uIcc_of_ge c.1] at ht
      exact ((step ⟨ht.1, ht.2.trans c.2⟩ (by rw [ite_eq_right e]; exact ht.2)).ne eq.symm).elim

theorem pass (g : p.Banner b w) : pass b .rim := by
  refine ⟨?_, fun _ _ => 1, fun _ _ => ⟨⟨.const _,fun _ => rfl⟩,fun _ _ => id⟩, h.visa g⟩
  intro n k
  obtain ⟨i,rfl⟩ := of_slot k
  have f (v) : ((Piecer.piece .rim).sleeveK b.print (b.ledger v) i.slot).apron =
      p.value b i .full v := h.apron ..
  simp_rw [f]
  refine ⟨⟨h.lifts ..,?_⟩,?_⟩
  · rintro _ _ ⟨_,e,t⟩
    rw [← e,← h.val _ _ false,← h.val _ _ false]
    exact (h.well i).echo t ..
  · intro _ _ _ _ r
    apply at_least_of_high
    apply h.tiny_blur
    exact (mem_disc.mp r).price.mono (h.wideW.trans (by price [b.slip.pos]))

end Tour
end Ground
end

/-!
## Coated voyages

Coat tapers in (launch-depth, shoulder-score) occur
strictly before the launch shine can be on. Thus an
active canvas taper in a voyage only needs the simplest
return or burial, directly at the shallow end.

At the other end: a viable full-crop score guarantees
a full canvas and shine throughout the good-depth part
of the voyage.

We also check coverage by the footprint walk tests,
including their flag assumptions; and the recovery of
voyages up to tips in the matched masks.
-/

section
open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

variable [Request] [Design] [Forecast] [Block]
open DSL Zinc

namespace Ground

section
variable [Zoom] [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]
variable [Observatory]

/-- A voyage in the launch range needed for footprint walks. -/
structure Open (p : Ground) (b : Brochure) (w : ℝ) (i : Seat) (v : K)
    (l : Launch K) : Prop extends p.Voyage b w i v l where
  low : 0.0003 ≤ p.dose l
  upper : 38*b.slip.dial.Δ ≤ p.height i - p.dose l

/-- Registration for a pose in the paint. -/
structure Pose (p : Ground) (b : Brochure) (w : ℝ) (i : Seat) (v : K)
    (l : Launch K) (s : K) : Prop extends p.Open b w i v l where
  span : s ∈ p.span
  flag : (p.piece b i .full v).Flag (p.course b i v l s)

variable {p : Ground} {b : Brochure} {w : ℝ} {i : Seat} {v : K} {l : Launch K} {s : K}

theorem Pose.positive (a : p.Pose b w i v l s) :
    0 ≤ p.level (p.course b i v l s) :=
  (a.year.flag a.flag).positive a.year.toLive

namespace Tour
variable (h : p.Tour b w)
include h

theorem pose {k} (low : 0.0003 ≤ p.dose l)
    (upp : 42*b.slip.dial.Δ ≤ p.height i - p.dose l)
    (time : |s/p.L| ≤ 3)
    (tide : 0.37 ≤ p.ratio b k (p.course b i v l s)) :
    p.Pose b w i v l s := by
  have r : p.Voyage b w i v l :=
    ⟨h,le_trans (by norm_num) low,by ksolve [h.high i,upp,h.Δ]⟩
  have hs : p.time s := by unfold Ground.time; ks p.park [time]
  have t := (Ground.ratio_ge (h.tide_pos k)).mp tide
  have j : p.tide b .full ≤ p.tide b k := by
    cases k <;> first | exact h.tide_le .full | exact le_rfl
  have q : 0 ≤ p.level (p.course b i v l s) := le_trans (by ksolve [h.tide_pos k]) t
  refine ⟨⟨r,low,by ksolve [upp,h.Δ]⟩, r.early hs q,
    (r.inlet hs q).halo h.toLive, low.trans_eq (r.m hs).symm, ?_,
    (Ground.ratio_ge (h.tide_pos .full)).mpr (le_trans (by ksolve [j]) t)⟩
  rw [h.depth,D,r.m hs]
  exact upp

variable {k : Crop}

private theorem palette (i k v) : (p.piece b i k v).Pastel :=
  ⟨⟨rfl,p.L_pos⟩,by rw [h.height]; ksolve [h.high i],h.Δ.1⟩

theorem pose_hit (e : (p.piece b i k v).Hit (l,s)) :
    p.Pose b w i v l s := by
  have u := ((h.palette ..).upper e.toLower).le
  rw [h.height] at u
  exact h.pose e.M.le (le_sub_comm.mp u) e.time.le e.ratio.le

theorem pose_lit (nz : 0 < (p.half b i k v).light (l,s)) :
    p.Pose b w i v l s :=
  h.pose_hit ((h.palette i k v).light_hit nz.ne')

theorem pose_haze {d} (nz : 0 < (p.half b i k v).haze d (l,s)) :
    p.Pose b w i v l s :=
  h.pose_hit ((h.palette i k v).haze_hit nz.ne')

theorem pose_canvas (nz : 0 < (p.half b i k v).canvas (l,s)) :
    p.Pose b w i v l s :=
  h.pose_hit ((h.palette i k v).canvas_hit nz.ne')

theorem taper (z : 0 < (p.half b i k v).shine l)
    (d : 0 < (p.half b i k v).canvas (l,s)) (e : (p.half b i k v).canvas (l,s) ≤ 0.94) :
    p.level (p.course b i v l s) ≤ 0.415 * p.tide b k := by
  have c := h.palette i k v
  have r := (h.pose_canvas d).span
  have m := c.shine_support z.ne'
  by_contra! g
  have q : (p.half b i k v).canvas (l,s) = 1 :=
    c.canvas_one (le_trans (by norm_num) m.M.le) (le_trans (by norm_num) m.U.le)
      (show |s/p.L| ≤ 2 by ks p.park [r.1,r.2])
      ((Ground.ratio_ge (h.tide_pos k)).mpr g.le)
  ksolve [q,e]

section
omit [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar] [Observatory] h

theorem minus (nz : 0 < (p.half b i k v).minus (l,s)) :
    -(0.001*p.L) ≤ s := by
  have e : -(s/p.L/p.L) < 2 := fall_support (a := 1) (by norm_num) nz.ne'
  ks p.park [e]

theorem plus (nz : 0 < (p.half b i k v).plus (l,s)) :
    s ≤ 0.001*p.L := by
  have e : s/p.L/p.L < 2 := fall_support (a := 1) (by norm_num) nz.ne'
  ks p.park [e]

end

private theorem banner_full {x} (r : p.Stops b w i v l s x)
    (d : 0 ≤ p.value b i .full v x)
    (t : 0.6*b.slip.dial.Hdiam ≤ p.level x) :
    (p.piece b i .full v).shine l = 1 ∧ (p.piece b i .full v).canvas (l,s) = 1 := by
  rw [← r.place] at d t
  rw [r.fare r.span (by ksolve [t,h.Hdiam.1]),Voyage.fareAt] at d
  obtain ⟨u,m⟩ := le_min_iff.mp (d.trans (clip_le ((by norm_num : (-70:K)<0).trans_le d)))
  have M : 0.002 ≤ p.dose l := by ksolve [m]
  have U : -1 ≤ (p.piece b i .full v).U (p.dose l) := by
    rw [Piece.U,h.height]
    exact (show (-1:K) ≤ 0 by norm_num).trans u
  have c := h.palette i .full v
  exact ⟨c.shine_one M U,
    c.canvas_one ((show (0.0009:K) ≤ 0.002 by norm_num).trans M)
      (le_trans (by norm_num) U)
      (show |s/p.L| ≤ 2 by ks p.park [r.span.1,r.span.2])
      ((Ground.ratio_ge (h.tide_pos .full)).mpr
        (le_trans (show 0.415*b.slip.dial.Hdiam ≤ _ by ksolve [h.Hdiam.1]) t))⟩

theorem far_coat {m n r t y z : K} (hz : y < z) (le : z ≤ 1)
    (f : far p.hall (p.course b i v l s)) :
    let g := p.piece b i k v
    g.coat m n r t y z (l,s) = g.base m n r t l * g.k.band 2 3 (s/p.L) := by
  have g : 1 ≤ p.ratio b k (p.course b i v l s) :=
    (Ground.ratio_ge (h.tide_pos k)).mpr (by rw [one_mul]; exact (h.tide_le k).trans f)
  simp only [Piece.coat]
  exact (congrArg _ ((h.palette i k v).kit.up_one hz (le.trans g))).trans (mul_one _)

theorem banner : p.Banner b w where
  full := h.banner_full
  returnTrip nz := ⟨(h.pose_canvas nz).span,(h.pose_canvas nz).positive⟩

theorem not_far (z : 0 < (p.half b i k v).shine l)
    (d : 0 < (p.half b i k v).canvas (l,s)) (e : (p.half b i k v).canvas (l,s) ≤ 0.94) :
    ¬ far p.hall (p.course b i v l s) :=
  not_le.mpr ((h.taper z d e).trans_lt
    (show 0.415*p.tide b k < p.ε 630 by ks p.park [h.tide_le k]))

open Gulf

theorem burial (hk : k ≠ .lower) (z : 0 < (p.half b i k v).shine l)
    (d : 0 < (p.half b i k v).canvas (l,s)) (e : (p.half b i k v).canvas (l,s) ≤ 0.94) :
    buried b (p.course b i v l s) := by
  obtain a := h.pose_canvas d
  have eq : p.tide b k = b.slip.dial.Hdiam := by cases k <;> first | rfl | contradiction
  rw [buried,h.venue]
  exact ⟨a.positive, (h.taper z d e).trans (by rw [eq]; ksolve [h.Hdiam.1]),
    h.admit (a.location (p.time_of a.span) a.positive) (by norm_num)⟩

end Tour

/-! ## Walk tests -/

@[expose] def walk (p : Ground) (b : Brochure) (i : Seat) (d z : Bool)
    (v : K) (l : Launch K) (s t : K) : Walk :=
  { marching d v (p.pos b i v) l s t with swing := z }

namespace Open

theorem walk_ok (o : p.Open b w i v l) {d z t}
    (hs : s ∈ p.span) (ht : t ∈ p.span)
    (dir : if s < t then -(0.001*p.L) ≤ s else s ≤ 0.001*p.L)
    (paint : z = true → ∀ r ∈ Set.uIcc s t, p.Pose b w i v l r) :
    (p.piece b i .full v).Foot (p.walk b i d z v l s t) := by
  set k : K := if s < t then 1 else -1
  have path (u) : (p.walk b i d z v l s t).run u = p.course b i v l (s+k*u) :=
    congrArg (p.course b i v l) (show (if s < t then s+u else s-u) = _ by
      unfold k; split <;> simp [sub_eq_add_neg])
  refine ⟨l,s,k,by unfold k; split <;> norm_num,o.low,
    by rw [o.year.height]; exact o.upper,
    path, fun u hu => ?_⟩
  rw [path]
  change u ∈ Set.Icc 0 |t-s| at hu
  have m : s+k*u ∈ Set.uIcc s t := by
    apply Set.mem_uIcc.mpr
    unfold k
    split
    · exact .inl ⟨by ksolve [hu.1],by ksolve [‹s<t›,hu.2]⟩
    · exact .inr ⟨by ksolve [‹¬s<t›,hu.2],by ksolve [hu.1]⟩

  have n : s+k*u ∈ p.span := Set.uIcc_subset_Icc hs ht m
  have g : -(0.001*p.L) ≤ k*(s+k*u) := by
    unfold k
    split
    · rw [ite_eq_left ‹s<t›] at dir; ksolve [dir,hu.1]
    · rw [ite_eq_right ‹¬s<t›] at dir; ksolve [dir,hu.1]
  change k * ((s+k*u)/p.L) ∈ Set.Icc _ _ ∧ _
  rw [← mul_div_assoc]
  refine ⟨⟨(le_div_iff₀ p.L_pos).mpr (by rwa [neg_mul]),
    (div_le_iff₀ p.L_pos).mpr ?_⟩,fun f => (paint f _ m).flag⟩
  have : |k| ≤ 1 := by unfold k; split <;> norm_num
  ksolve [this,n.1,n.2]

end Open

/-- Two of the standard film properties. -/
structure Roll (f : Half K) : Prop where
  between {l s t r} : 0 < f.light (l,s) → 0 < f.light (l,t) →
    r ∈ Set.uIcc s t → 0 < f.light (l,r)
  plus {a} : 0 < f.light a → f.wing.warp.plus (f.wing.warp.bend a) = f.plus a
  minus {a} : 0 < f.light a → f.wing.warp.minus (f.wing.warp.bend a) = f.minus a

variable [PiecerAll] [Show] [Cast] [Fit]

namespace Tour
variable (h : p.Tour b w)
include h

omit [Observatory] in
theorem frame {a : Take} (u : Slot a i) (eq : a.b = b) :
    a.half i.south = p.half b i a.crop := by
  subst b
  obtain ⟨_,e⟩ := h.event
  exact u.half e

omit [Observatory] in
theorem frames {a : Take} (r : a.role = .rim) (j : a.plays) (eq : a.b = b) (south) :
    ∃ i, a.half south = p.half b i a.crop := by
  have e := h.frame (.of_plays r j south) eq
  rw [Seat.south_ofColor] at e
  exact ⟨_, e⟩

variable [Film]

omit [Observatory] in
theorem roll (i k v) : Roll (p.half b i k v) := by
  let a : Take := ⟨.rim,i.color,k,false,b⟩
  have u : Slot a i := ⟨rfl,rfl⟩
  obtain ⟨_,e⟩ := h.event
  have c := Film.clean h.province (a := a) ⟨u.plays,_,_,e⟩
  change Roll (p.half b i a.crop v)
  rw [← h.frame u rfl]
  refine ⟨fun s t g => ?_,c.plus,c.minus⟩
  rcases Set.mem_uIcc.mp g with f|f
  · exact (lt_min s t).trans_le (c.between _ _ _ f.1 f.2)
  · exact (lt_min t s).trans_le (c.between _ _ _ f.1 f.2)

theorem swinging {k t} (d) (x : 0 < (p.half b i k v).light (l,s))
    (y : 0 < (p.half b i k v).light (l,t))
    (dir : (s < t ∧ 0 < (p.half b i k v).minus (l,s)) ∨
           (t < s ∧ 0 < (p.half b i k v).plus (l,s))) :
    (p.piece b i .full v).Foot (p.walk b i d true v l s t) := by
  have a := h.pose_lit x
  refine a.walk_ok a.span (h.pose_lit y).span ?_
    (fun _ _ g => h.pose_lit ((h.roll ..).between x y g))
  rcases dir with ⟨e,m⟩|⟨e,m⟩
  · rw [ite_eq_left e]; exact minus m
  · rw [ite_eq_right e.not_gt]; exact plus m

open Gulf D.Geo

theorem pull {k x y}
    (r : Swoop (p.half b i k v).wing x y)
    {b'} (eq : b'.hall = p.hall) :
    Pull b' x y := by
  obtain ⟨l,s,t,x,y,rfl,rfl,f⟩ := r
  change 0 < (p.half b i k v).light _ at x y
  have a := h.pose_lit x
  refine a.pull eq (p.time_of a.span) (p.time_of (h.pose_lit y).span) ?_

  rw [(h.roll ..).minus x,(h.roll ..).plus x] at f
  rcases f with ⟨e,m⟩|⟨e,m⟩
  · exact .inl ⟨e,minus m⟩
  · exact .inr ⟨e,plus m⟩

end Tour

end

/-! ## Putting the tests to use -/

namespace Crew
open Jetty Gulf

variable [Aperture] [Vista] [Bell] [Rider] [Grain] [Peaks] [PiecerAll] [Iron] [Show] [Cast] [Fit]

omit [Aperture] [Vista] [Bell] [Rider] [Grain] [Peaks] [Iron] in
private theorem selection {color}
    (h : color ∈ (Piecer.piece .rim).colors) (south : Bool) :
    ∃ i : Seat, color = i.color ∧ south = i.south ∧ token .rim color south = i.token := by
  rw [token,cast_piece]
  rw [cast_piece] at h
  exact ⟨_, (Seat.color_ofColor h south).symm, (Seat.south_ofColor ..).symm, rfl⟩

variable [Zoom] [AlmanacTables] [Desk] [Calendar] [Observatory]
variable {p : Ground} {c : Coupon} {w : Bool → ℝ}
variable (C : p.Crew c w)
include C

theorem sparks (v) : Sparks c v .rim where
  taper := by
    intro ⟨color,south⟩ e ⟨l,s⟩
    obtain ⟨i,rfl,rfl,_⟩ := selection e south
    rw [C.first.pen]
    intro _ _ z d t
    have a := C.first.pose_canvas (i := i) (k := .full) (v := v) (l := l) (s := s) d
    left
    exact C.dawn_dock v (a.location (p.time_of a.span) a.positive) a.positive
      ((C.first.taper z d t).trans
        (by change _ * c.y.slip.dial.Hdiam ≤ _; ksolve [C.first.Hdiam.1]))
  exit e := by contradiction

theorem unloads [Loom] : Unloads c .rim :=
  ⟨C.first.pass C.first.banner, fun _ => ⟨by
    rw [C.venue]
    exact fun _ _ _ h k => C.colony h k _, fun _ _ => C.sparks⟩⟩

theorem clinker : Clinker c .rim := by
  intro a r j e k v south
  obtain ⟨i,n⟩ := C.first.frames r j e south
  have wing : (a.stave v).wing south = (p.half c.y i a.crop v).wing :=
    congrArg Half.wing (congrFun n v)
  rw [wing]
  intro _ ⟨l,s⟩ _ z d t _ _ _
  left
  exact C.first.burial k z d t

variable [Film]

theorem banket : Banket c where
  clinker := C.clinker
  edge h r _ _ e f t _ _ _ := by
    obtain ⟨i,rfl⟩ := exists_seat r h
    exact C.edge i e f t
  pull := by
    intro a v south x y _ ⟨r,j,h⟩ g
    obtain ⟨d,e⟩ : ∃ d, a.b = c.day d :=
      h.elim (fun u => ⟨false,u.1⟩) (fun u => ⟨true,u.1⟩)
    obtain ⟨i,n⟩ := (C.tour d).frames r j e south
    change D.Geo.Swoop (a.half south v).wing _ _ at g
    rw [n] at g
    exact (C.tour d).pull g C.venue

theorem hop (i d k v) : Hop c i.token d v (p.half (c.day d) i k v) where
  valid := C.valid i
  flag := by
    intro ⟨l,s⟩ g
    rw [C.flag]
    rcases g with x|x|⟨_,x⟩
    · exact ((C.tour d).pose_lit x).flag
    · exact (lt_irrefl _ x).elim
    · exact ((C.tour d).pose_haze x).flag
  walk x y g := (C.post.foot ..).mpr ((C.tour d).swinging d x y g)
  snag := by
    intro ⟨l,s⟩ _ z d' t f
    rw [C.venue] at f
    exact ((C.tour d).not_far z d' t f).elim

theorem hops : Hops c .rim := by
  intro color h d v k south
  obtain ⟨i,rfl,rfl,n⟩ := selection h south
  rw [n,(C.tour d).deck]
  exact C.hop ..

theorem fund : Funded c .rim := C.funded C.hops

end Crew
end Ground

section
variable [Aperture] [Vista] [Bell] [Rider] [Grain] [Peaks] [PiecerAll] [Iron] [Show] [Cast] [Fit]
variable [Environment] [Navigation] [Cash] [Policy] [Observatory]

theorem pay [Loom] : Jetty.RimPaid where
  paid := fun hp h => (Ground.crew (p := ground hp) hp h.solo).unloads

variable [Film]

theorem pay_funds : RimFunds where
  funds := fun hp h => (Ground.crew (p := ground hp) hp h).fund

theorem mouth : Gulf.Rimmouth where
  banket hp h := (Ground.crew (p := ground hp) hp h).banket

end

/-! ## Tip matching -/

namespace Ground
open Rotate Wallet

section
variable [Zoom]

@[expose] def Meet (p : Ground) (b b' : Brochure) (i : Seat)
    (v v' : K) (l : Launch K) (s : K) : Prop :=
  ∀ t ∈ Set.uIcc 0 s, b.nom v =ᶠ[nhdsZ ((p.ride b i v).f.Z (l,t))] b'.nom v'

variable {p : Ground} {b b' : Brochure} {i : Seat} {v v' : K} {l : Launch K} {s : K}

theorem Meet.localMatch (m : p.Meet b b' i v v' l s) :
    p.LocalMatch i .ident b b' v v' (l,s) :=
  fun t ht => (m t ht).mono fun _ e => by
    rw [Iso.pos_ident,Iso.m_ident,Matrix.transpose_one,one_mul,mul_one,e]

variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar] [Observatory]
variable {w w' : ℝ}

omit [Observatory] in
theorem Voyage.pad (r : p.Voyage b w i v l) (hs : s ∈ p.span) :
    p.park.Pad (l,s) := (r.core hs).mono (by norm_num) (by norm_num)

namespace Pose
variable (a : p.Pose b w i v l s)
variable (h' : p.Tour b' w') (m : p.Meet b b' i v v' l s)
variable (ticket : b.toTicket = b'.toTicket)
include a h' m ticket

theorem position : p.course b i v l s = p.course b' i v' l s := by
  have u := (Mirror.ident p i).pos a.year.toLive h'.toLive
    (congrArg Ticket.slip ticket) (a.pad a.span) m.localMatch
  rwa [Iso.pos_ident,show ((0,0) : Coord K) = 0 from rfl,add_zero,eq_comm] at u

theorem tip (f : far p.hall (p.course b i v l s)) (k k') :
    (p.half b i k v).Tip (p.half b' i k' v') (l,s) := by
  have f' : far p.hall (p.course b' i v' l s) := a.position h' m ticket ▸ f
  obtain ⟨t,x⟩ := b
  obtain ⟨t',x'⟩ := b'
  change t = t' at ticket
  subst t'
  have coat {c d r u y z : K} (hz : y < z) (le : z ≤ 1) :
      (p.piece ⟨t,x⟩ i k v).coat c d r u y z (l,s) =
      (p.piece ⟨t,x'⟩ i k' v').coat c d r u y z (l,s) := by
    rw [a.year.far_coat hz le f,h'.far_coat hz le f']
    rfl
  exact {
    light := coat (by norm_num) (by norm_num)
    flag := rfl
    shine := rfl
    canvas := coat (by norm_num) (by norm_num)
    hinge := rfl
    twin := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    metric := fun ht => m _ ht }

end Pose

/-- A mask slot with relevant score has an open voyage to launch. -/
theorem Tour.return_open (h : p.Tour b w) {x}
    (d : -12 ≤ p.value b i .full v x) :
    ∃ l, p.Open b w i v l ∧ ∃ s ∈ p.span, p.course b i v l s = x := by
  have f := lt_of_lt_of_le (show (-70:K) < _ by norm_num) d
  have a := h.access f
  obtain ⟨_,_,r⟩ := h.stops a
  refine ⟨_,⟨r.toVoyage,a.low.trans_eq r.launch_dose.symm,?_⟩,_,r.span,r.place⟩
  rw [r.launch_dose, show (38:K) = -12+50 by norm_num]
  exact h.score_depth f d

variable [Grain] [Peaks] [PiecerAll] [Iron] [Loom]
variable {c c' : Coupon} {P : Panel} {a : ℝ} {W W' : Bool → ℝ}

namespace Crew

variable (C : p.Crew c W) (C' : p.Crew c' W')
variable (g : Glaze c v P a) (si : Silvering c c' v v' P a)
variable {d : Bool}
include C g

theorem retreat (o : p.Open (c.day d) (W d) i v l)
    (hs : s ∈ p.span) (f : p.course (c.day d) i v l s ∈ mask c.y v P a) :
    ∀ t ∈ Set.uIcc 0 s, p.course (c.day d) i v l t ∈ mask c.y v P a := by
  rcases eq_or_ne 0 s with e|e
  · subst s
    simpa using f

  let k := p.walk (c.day d) i d false v l 0 s
  have step : Step c i.token k :=
    ⟨C.valid i, abs_pos.mpr (sub_ne_zero.mpr e.symm), (C.post.foot ..).mpr
      (o.walk_ok p.span_zero hs (by split <;> ks p.park []) (by simp))⟩
  have len : k.length = |s| := congrArg abs (sub_zero s)
  have path t (ht : t ∈ Set.uIcc 0 s) :
      k.run |t| = p.course (c.day d) i v l t :=
    congrArg (p.course _ _ _ _) (show (if 0 < s then 0 + |t| else 0 - |t|) = t by
      split <;> rename_i ne <;> ksolve [ne,ht.1,ht.2])
  intro t ht
  rw [← path t ht]
  exact g.back step rfl
    (by rw [len,path _ Set.right_mem_uIcc]; exact f)
    _ ⟨abs_nonneg _,by rw [len]; ksolve [ht.1,ht.2]⟩

include si

theorem meet (o : p.Open (c.day d) (W d) i v l)
    (hs : s ∈ p.span) (f : p.course (c.day d) i v l s ∈ mask c.y v P a) :
    p.Meet (c.day d) (c'.day d) i v v' l s := by
  intro t ht
  rw [← Live.pos _ _ _ _ (o.pad (Set.uIcc_subset_Icc p.span_zero hs ht))]
  exact g.nom si d (C.retreat g o hs f _ ht)

include C'

theorem recognize {x}
    (m : x ∈ mask c.y v P a) (h : -12 ≤ p.value (c.day d) i .full v x) :
    p.value (c'.day d) i .full v' x = p.value (c.day d) i .full v x := by
  obtain ⟨l,o,s,hs,rfl⟩ := (C.tour d).return_open h
  have u := (Mirror.ident p i).impression (C.day d) (C'.day d)
    (congrArg Ticket.slip (si.ticket d)) (o.core hs) (C.meet g si o hs m).localMatch
  rw [Iso.pos_ident] at u
  exact u

theorem tip {k} (lit : (p.half (c.day d) i k v).Shows (l,s))
    (m : p.course (c.day d) i v l s ∈ mask c.y v P a) (k') :
    (p.half (c.day d) i k v).Tip (p.half (c'.day d) i k' v') (l,s) := by
  have a := (C.tour d).pose_lit (lit.resolve_right (lt_irrefl _))
  have f := ((g.mem _).mp m).1
  rw [C.venue] at f
  exact a.tip (C'.tour d) (C.meet g si a.toOpen a.span m) (si.ticket d) f k k'

variable [Show] [Cast] [Fit]

omit C' g si [Observatory] [Loom] in
theorem band {A} (u : Slot A i) (e : A.b = c.day d) (v x) :
    A.band v x = p.park.ε 630 :=
  let ⟨_,h⟩ := (C.tour d).event
  u.band (e.symm ▸ h) v x

theorem test : Test c c' v v' P a .rim where
  slot _ r h m low := by
    obtain ⟨_,rfl⟩ := exists_seat r h
    rw [C.value] at low ⊢
    rw [C'.value]
    exact (congrArg prune (C.recognize C' g si m low)).ge
  tip := by
    intro d A B r same h h' plays x m south ⟨l,s⟩
    let i := Seat.ofColor A.color south
    have u : Slot A i := .of_plays r plays south
    have u' : Slot B i := ⟨same.role.symm.trans r,same.color.symm.trans u.color⟩
    have e : i.south = south := Seat.south_ofColor ..
    rw [← e,(C.tour d).frame u h,(C'.tour d).frame u' h',
      C.band u h,C'.band u' h']
    rintro lit rfl
    exact ⟨C.tip C' g si lit m _,rfl⟩

end Crew
end
end Ground

variable [Aperture] [Vista] [Bell] [Rider] [Grain] [Peaks] [PiecerAll] [Iron] [Show] [Cast] [Fit]
variable [Environment] [Navigation] [Cash] [Policy] [Observatory] [Loom] [Bank] [Facia] [Lock]

theorem silver : RimSilver where
  refines := fun hp h h' si =>
    (Ground.crew (p := ground hp) hp h).test (Ground.crew hp h')
      ((Bank.gold hp h).silverGlaze (Lock.frame hp h.y) si) si

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Rim.fountain
  SmoothBranching.ADS.Ext.Relay.Rim.pay
  SmoothBranching.ADS.Ext.Relay.Rim.pay_funds
  SmoothBranching.ADS.Ext.Relay.Rim.mouth
  SmoothBranching.ADS.Ext.Relay.Rim.silver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
