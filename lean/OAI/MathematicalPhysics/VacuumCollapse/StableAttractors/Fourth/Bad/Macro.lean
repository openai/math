module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Punch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Register
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.KitSpacing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Zone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitHalo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpacious
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

/-!
# Macroscopic phase (EBad.5)

Gale: blow the forcing off the rulings.

For each active point on a ruling halo, follow that ruling a little past
the zone of interest. The tube of inverse-subpower radius around that
ruling arc can be chosen to miss all other ruling haloes. Thus Release
on the arc already solves the whole erasure task for the input restricted
to this one patch. It is important that here we can assume a separation
from the axis, which will imply the ruling being followed is live.

* `Gale.contact`, `align_stop`: contacts with rulings are also contacts
  at equal time and before exit.
* `Gale.onward`: from any live point through exit, a ruling stays live
  and in the wedge (by the flight geometry).
* `Gale.Leg`: active point hitting the ruling; associated arc.
* `Gale.Leg.shelter`: by separation (Kit), choose a tube around
  this arc with room, excluding other haze and permitting support
  as needed.
* `Gale.Leg.route`: clearance for sweeping the arc.
* `Gale.Leg.zone`: hence this tube (after time cutoff) is a zone.
* `Gale.macro_pass`: `Zone.cover` handles the rest.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

open scoped Accelerate FastAdditive

set_option autoImplicit false

noncomputable section

open Set Kit I
open Ep (K H levels wedge design OffAxis levN)

section

variable {p y : ℋ (X 4)}

/-! ## Power-close moves -/

public lemma tiny_iff_dist : Tiny (p-y) ↔ ¬ K.Lo 0 (dist p y) := by
  rw [← Tiny.iff]
  have eq : Ev (‖p-y‖ = ‖dist p y‖) := by
    evt []
    rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm_sub]
  exact ⟨fun h => h.mono (eq.mono Eq.ge), fun h => h.mono (eq.mono Eq.le)⟩

variable [Epoch]

public lemma tiny_move (geo : Ep.Wedges)
    {a b : ℝ} (la : a ∈ levels) (lb : b ∈ levels) (lt : a < b)
    (hw : Ev (p ∈ wedge a)) (off : OffAxis p) (h : Tiny (p-y)) :
    Ev (y ∈ Ep.Wpunct b) ∧ Ev (y ∈ wedge b) := by
  suffices Ev (y ∈ Ep.Wpunct b) from ⟨this, this.mono fun h => Ep.Wpunct_subset _ h⟩
  obtain ⟨δ, m, sub⟩ := geo.margin la lb lt hw off
  have r : Room δ := ⟨m.1.mono And.left, m.2⟩
  evt [sub, h.symm.dist r] with sub d
  exact sub d.le

namespace Gale
open scoped Price

/-! ## Ruling geometry

Take exit at level 46 throughout.
-/

public abbrev R := Region.interior
def line [Cur] (l : Lens) := l.ruling R
def stop [Cur] (l : Lens) := (Cast.rule l).stop 46

variable {t u : ℋ ℝ} {l : ℋ Lens}

/-- Inputs to this stage on a generic epoch.
In particular, we will invoke the release mechanism in the interior region. -/
public class Air : Prop where
  geo : Ep.Wedges
  sp : Spacing
  τ : 0 < design.τ
  chron : Ev (Chron R.actual)
  rel (l : ℋ Ruling) (Z : ℋ (Set (X 4))) (a b δ : ℋ ℝ) :
    Ev (l ∈ R.rulings) → Route R l haze Z a b δ → Release R l haze Z a b δ

omit [Epoch] in
lemma drift_one (h : Tiny (t-u)) : Ev (t ≤ u + 1) := by
  evt [h.lt (Room.const one_pos)] with d
  price! only [d]

lemma cyl_dt (h : Tiny (p - (line l).pt t)) : Tiny (p 0 - t) :=
  h.mono (Ev.all (norm_le_pi_norm (p - (line l).pt t) 0))

lemma mem (h : Ev l.Ok) : Ev (line l ∈ R.rulings) := by
  evt [h]
  exact Region.mem_rulings.mpr ⟨l, h, rfl⟩

variable [Air]

lemma lip (hl : Ev l.Ok) (h : Tiny (t-u)) :
    Tiny ((line l).pt t - (line l).pt u) := by
  obtain ⟨C, atlas⟩ := Air.sp.atlas
  apply h.pt (line l) C
  evt [atlas, hl]
  exact (le_max_left _ _).trans (((atlas.lens hl).trace .inner).lip u t)

/-- Move contact to equal clock. -/
lemma align (hl : Ev l.Ok) (hp : Tiny (p - (line l).pt t)) :
    Tiny (p - (line l).pt (p 0)) :=
  hp.trans (lip hl (cyl_dt hp).symm)

/-- In the outer erasure wedge, contact can only occur through the stop. -/
lemma align_stop (hl : Ev l.Ok) (hw : Ev (p ∈ wedge 43)) (off : OffAxis p)
    (hp : Tiny (p - (line l).pt (p 0))) : Ev (p 0 ≤ stop l) := by
  obtain ⟨_, _, f⟩ := Air.sp.cast_flight (c := .rule l) hl
  obtain ⟨_, g⟩ := Air.geo.geom
  have w := (tiny_move Air.geo (levN 43) (levN 46) (by norm_num) hw off hp).2
  evt [f, g, w]
  exact ((f.exit (levN 46)).work_iff _).mp
    ((g.level _ (levN 46)).subset w)

lemma finish (hl : Ev l.Ok) : Ev (stop l ≤ l.finish) := by
  obtain ⟨_, pos, f⟩ := Air.sp.cast_flight (c := .rule l) hl
  evt [f]
  exact (le_add_of_nonneg_right (inv_pos.mpr pos).le).trans (f.exit (levN 46)).finish

lemma through (hl : Ev l.Ok) (h : Ev (t ≤ stop l)) : Ev (t ∈ (line l).times) := by
  evt [h, finish hl] with h f
  exact h.trans f

/-- Active contact with a ruling. -/
lemma contact (hp : haze p) (off : OffAxis p) :
    ∃ l : ℋ Lens, Ev l.Ok ∧ Tiny (p - (line l).pt (p 0)) := by
  by_contra n
  refine hp.2 (Ep.clear_of_avoid ((Air.geo.axis_clear_iff p).mpr off) ?_)
  intro l t hl c
  exact n ⟨l, hl.ok, align hl.ok (t := t) (tiny_iff_dist.mpr c)⟩

lemma axis_live (hl : Ev l.Ok) (st : Ev (t ≤ stop l)) :
    Cast.Live (.rule l) t ↔ OffAxis ((line l).pt t) :=
  Air.sp.live_rule_iff (rule_here hl (through hl st))

lemma exp_live (h : Cast.Here (.rule l) t) :
    Cast.Live (.rule l) t ↔ K.Mag 0 (Real.exp (t - l.t)) :=
  Air.sp.depth.live_iff h

/-- After launch: ordinary clearance beats even the cavity. -/
lemma late (hl : Ev l.Ok) (ht : Ev (l.t ≤ t)) (st : Ev (t ≤ stop l)) :
    OffAxis ((line l).pt t) ∧ Ev ((line l).pt t ∈ wedge 46) := by
  have here := rule_here hl (through hl st)
  have far : Spacious ((line l).pt t) :=
    Spacious.future Air.sp (c := .rule l) (t := t) here rule_not_printing
      (ht.mono fun i => (sub_le_self _ Air.τ.le).trans i)
  have work : Ev ((line l).pt t ∈ Ep.work 46) := by
    obtain ⟨_, _, f⟩ := Air.sp.cast_flight (c := .rule l) hl
    evt [f, st]
    exact ((f.exit (levN 46)).work_iff _).mpr st
  refine ⟨far.off, (Air.geo.away_cavity (Ep.levEv 46) work ?_).mono fun h => Ep.Wpunct_subset _ h⟩
  rw [cv_zero_iff, not_not]
  exact Gauge.Dom.trans far .self_norm

/-- From any live point through exit, the whole ruling is live in the wedge. -/
lemma onward (hl : Ev l.Ok) (live : Cast.Live (.rule l) u)
    (le : Ev (u ≤ t)) (st : Ev (t ≤ stop l)) :
    OffAxis ((line l).pt t) ∧ Ev ((line l).pt t ∈ wedge 46) := by
  by_cases h : Ev (l.t ≤ t)
  · exact late hl h st
  have lt := (Ev.not_iff.mpr h).mono fun i => le_of_not_ge i
  have b := rule_here hl (through hl st)
  have off : OffAxis ((line l).pt t) := by
    rw [← axis_live hl st, exp_live b]
    refine ⟨(K.const_bd (1 : ℝ)).mono_left ?_, ((exp_live live.toHere).mp live).lo.mono_left ?_⟩
    · evt [lt]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one]
      exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr lt)
    · evt [le]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (sub_le_sub_right le _)
  obtain ⟨_, _, f⟩ := Air.sp.cast_flight (c := .rule l) hl
  obtain ⟨δ, r, w⟩ := Air.geo.inside (levN 46) (by norm_num) (by
    evt [f, lt]
    exact f.past t lt) off
  refine ⟨off, ?_⟩
  evt [w, r.1] with w z
  exact Ep.Wpunct_subset _ (w (Metric.mem_closedBall_self z.1.le))

lemma duration (lo : Cast.Live (.rule l) t) (hi : Cast.Live (.rule l) u) :
    Ev (u ≤ t + Real.log K.val) := by
  have h1 := ((exp_live lo.toHere).mp lo).lo
  have h2 := ((exp_live hi.toHere).mp hi).bd
  have h := h2.ev_lt (h1.mul (K.pow_mag 1).lo) (by norm_num)
  evt [h]
  rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le K.pos.le)] at h
  have j : Real.exp (u - l.t) ≤ Real.exp (t - l.t + Real.log K.val) := by
    rw [Real.exp_add, Real.exp_log K.pos]
    exact h.le
  price only [Real.exp_le_exp.mp j]

/-! ## Following a ruling -/

omit [Air] in
lemma small : Tiny (2 * K.val ^ (-radius)) :=
  .of_bd ((K.const_bd (2 : ℝ)).mul (K.pow_mag _).bd) (by
    rw [zero_add]
    exact neg_neg_of_pos (mul_pos Ep.a_pos (Epoch.big_pos _)))

variable {j : Job}

/-- Active halo at p. The arc begins at a, ends at stop. -/
structure Leg (s : Session j) (S : ℋ (Set (X 4))) (p : ℋ (X 4)) (l : ℋ Lens) (a : ℋ ℝ) : Prop where
  ok : Ev l.Ok
  off : OffAxis p
  hw : Ev (p ∈ S ∩ wedge 43)
  touch : Tiny (p - (line l).pt (p 0))
  adm : Admits S s.G
  clk : Ev (p ∈ s.clock 0.27)
  start : Ev (a = max (p 0 - 2 * K.val ^ (-radius)) (s.lo 0.27))

namespace Leg

variable {s : Session j} {S : ℋ (Set (X 4))} {a : ℋ ℝ} (h : Leg s S p l a)
include h

lemma anchor : Ev (p 0 ∈ Icc a (stop l)) := by
  evt [h.start, h.clk, align_stop h.ok (h.hw.mono And.right) h.off h.touch] with e c b
  refine ⟨e.trans_le (max_le (sub_le_self _ ?_) c.1), b⟩
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg K.pos.le _)

lemma times : Ev (Icc a (stop l) ⊆ (line l).times) := by
  evt [finish h.ok] with f
  exact fun _ ht => ht.2.trans f

omit [Air] in
lemma early (hy : Ev (t ∈ Icc a (p 0))) : Tiny (p 0 - t) := by
  apply small.mono
  evt [hy, h.start] with hy e
  rw [e] at hy
  price! only [hy]

lemma delta : Tiny (p 0 - a) :=
  h.early (h.anchor.mono fun t => left_mem_Icc.mpr t.1)

lemma le : Ev (a ≤ stop l) := h.anchor.mono fun t => t.1.trans t.2

lemma live : Cast.Live (.rule l) a :=
  (axis_live h.ok h.le).mpr
    (Air.geo.move_off h.off (tiny_iff_dist.mp (h.touch.trans (lip h.ok h.delta))))

lemma walk (ht : Ev (t ∈ Icc a (stop l))) :
    OffAxis ((line l).pt t) ∧ Ev ((line l).pt t ∈ wedge 46) :=
  onward h.ok h.live (ht.mono And.left) (ht.mono And.right)

lemma live' (ht : Ev (t ∈ Icc a (stop l))) : Cast.Live (.rule l) t :=
  (axis_live h.ok (ht.mono And.right)).mpr (h.walk ht).1

lemma time : Ev (stop l + 1 ≤ s.hi 0.3) := by
  have gap := duration h.live (h.live' (h.le.mono right_mem_Icc.mpr))
  evt [gap, h.anchor, h.clk, s.hi_log 0.27 0.3 1] with gap ta clk buf
  price only [gap, ta.1.trans clk.2, buf]

/-- Follow the ruling at residue contact, retaining permission to support the output in
wedge 43. This uses `Admits`, and includes contacting it power-slightly *before* p. -/
lemma follow (hw : Ev (y ∈ wedge 43)) (off : OffAxis y)
    (at_y : Ev (a ≤ y 0)) (hy : Tiny (y - (line l).pt (y 0))) :
    Ev (y ∈ s.G) := by
  have t := at_y.and (align_stop h.ok hw off hy)
  refine h.adm.follow p y _ h.hw hw (mem h.ok) h.touch hy ?_ ?_
  · by_cases before : Ev (p 0 ≤ y 0)
    · exact .inl before
    · have lt := (Ev.not_iff.mpr before).mono le_of_not_ge
      have near := lip h.ok (h.early (at_y.and lt))
      exact .inr (h.touch.trans (near.trans hy.symm))
  · refine Ev.forall_imp.mpr fun u hu => ?_
    have i : Ev (u ∈ Icc a (stop l)) := by
      evt [hu, h.anchor, t] with hu ap tq
      exact ⟨(le_min ap.1 tq.1).trans hu.1, hu.2.trans (max_le ap.2 tq.2)⟩
    exact (through h.ok (i.mono And.right)).and (h.walk i).2

end Leg

/-! ## Isolation -/

/-- Shelter conditions for y in a tube around this ruling arc. Test contact
in a negative role (`iso`) here to get saturation. -/
structure Sheltered (s : Session j) (l : ℋ Lens) (a : ℋ ℝ) (y : ℋ (X 4)) : Prop where
  safe : Ev (y ∈ R.safe)
  inside : Ev (y ∈ wedge 47)
  time : Ev (y 0 ≤ s.hi 0.3)
  goal : Ev (a ≤ y 0 → y ∈ wedge 43 → y ∈ s.G)
  off : OffAxis y
  iso (i : ℋ Lens) (u : ℋ ℝ) : Cast.Here (.rule i) u → Close y ((line i).pt u) → Ev (l = i)

/-- Thus the only haze targets are contacts with this ruling, through our stop. -/
lemma Sheltered.only {s : Session j} {a : ℋ ℝ} (h : Sheltered s l a y) (hy : haze y) :
    Ev (y 0 ≤ stop l) ∧ Touch y ((line l).pt (y 0)) := by
  obtain ⟨i, hi, ty⟩ := contact hy h.off
  have le := align_stop hi hy.1 h.off ty
  have e := h.iso i _ (rule_here hi (through hi le)) (tiny_iff_dist.mp ty)
  refine ⟨?_, ty.congr ?_⟩
  · evt [le, e]
    rwa [e]
  · evt [e]
    rw [e]

def Shelter (s : Session j) (l : ℋ Lens) (a δ : ℋ ℝ) : Prop :=
  ∀ y : ℋ (X 4), Ev (y ∈ tube (line l) a (stop l) δ) → Sheltered s l a y

namespace Leg
open scoped Sat.Tactic

variable {s : Session j} {S : ℋ (Set (X 4))} {a : ℋ ℝ} (h : Leg s S p l a)
include h

lemma shelter : ∃ δ : ℋ ℝ, Room δ ∧ Shelter s l a δ := by
  refine Room.spill (Shelter s l a) (by sati) ?_
  intro δ _ td y hy
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp hy
  have ty : Tiny (y - (line l).pt t) := td.mono (ht.mono fun i => i.2.trans (le_abs_self _))
  have rt := ht.mono And.left
  obtain ⟨off, w⟩ := h.walk rt
  have oy := Air.geo.move_off off (tiny_iff_dist.mp ty.symm)
  exact {
    safe := (tiny_move Air.geo (levN 46) (levN 58) (by norm_num) w off ty.symm).1
    inside := (tiny_move Air.geo (levN 46) (levN 47) (by norm_num) w off ty.symm).2
    time := by
      evt [drift_one (cyl_dt ty), rt, h.time] with d rt tm
      exact d.trans ((add_le_add_left rt.2 1).trans tm)
    goal := Ev.imp_iff.mpr fun ay => Ev.imp_iff.mpr fun wy =>
      h.follow wy oy ay (align h.ok ty)
    off := oy
    iso := fun _ _ hi c => Air.sp.silence.inner (h.live' rt) hi
      (tiny_iff_dist.mp (ty.symm.trans (tiny_iff_dist.mpr c)))
  }

/-! ## Application of Release -/

variable {δ : ℋ ℝ} (r : Room δ) (sh : Shelter s l a δ)

include r sh in
lemma route : Route R (line l) haze (after a) a (stop l) δ := by
  have sweep (e : ℋ ℝ) : CanSweep R (line l) haze (after a) a e δ := by
    refine ⟨cyl, e+1+H.val⁻¹, .mk (.inl (Ev.all rfl)) ?_ ?_ (.inl (Ev.all rfl))
      (fun h => (h rfl).elim)⟩
    · rintro y ⟨t, ht, ty⟩ _
      evt [ht, drift_one (cyl_dt ty)] with ht d
      rw [add_sub_cancel_right]
      exact d.trans (add_le_add_left ht.2 1)
    · evt [Air.chron] with g
      exact g.after_stable _
  refine ⟨r, h.times, ?_, Ev.all (closed_after _),
    a, h.le.mono left_mem_Icc.mpr, sweep _, sweep _⟩
  exact Ev.forall_imp.mpr fun y hy => (sh y hy).safe

/-- The zone for a single patch. -/
def region [Cur] (l : Lens) (a δ : ℝ) :=
  after a ∩ tube (line l) a (stop l) δ

include sh in
lemma sub : Ev (region l a δ ⊆ wedge 47 ∩ s.gate 0.3 ∩ {y | p 0 - 1 ≤ y 0}) := by
  refine Ev.forall_imp.mpr fun y my => ?_
  have hy := sh y (my.mono And.right)
  have ya : Ev (a ≤ y 0) := my.mono And.left
  evt [hy.inside, hy.time, hy.goal, ya, h.start, drift_one h.delta]
    with inside time goal ya e d
  refine ⟨⟨inside, ⟨?_, time⟩, goal ya⟩, ?_⟩
  · exact (s.lo_mono (by norm_num : (0.27 : ℝ) ≤ 0.3)).trans
      (max_le_iff.mp (e.ge.trans ya)).2
  · exact (sub_le_iff_le_add.mpr d).trans ya

include r in
lemma seed : Ev (Metric.closedBall p (2 * K.val ^ (-radius)) ∩ s.clock 0.27 ⊆ region l a δ) := by
  refine Ev.forall_imp.mpr fun y my => ?_
  have ty : Tiny (y-p) := small.mono (my.mono fun i => (Metric.mem_closedBall.mp i.1).trans
    (le_abs_self _))
  evt [my, (ty.trans h.touch).dist r, h.anchor, h.start] with my d anchor start
  refine ⟨start.trans_le (max_le ?_ my.2.1), p 0, anchor, d.le⟩
  price! only [my.1, dist_le_pi_dist y p 0]

lemma zone [Ladder] : ∃ D, Zone s 47 0.27 0.3 haze p D := by
  obtain ⟨δ, r, sh⟩ := h.shelter
  have release := Air.rel _ _ _ _ _ (mem h.ok) (h.route r sh)
  refine ⟨_, h.sub sh, h.seed r, ?_⟩
  intro x b hx f bd
  obtain ⟨u, bu, _, eqn⟩ := release j.shape j.order x b (by price only [hx]) f
    (bd.enlarge (Ev.all (fun h => h.1)))
  refine ⟨u, bu.weaken ?_ ?_, ?_⟩
  · unfold rate
    price only
  · unfold rate
    have le : (j.order : ℝ) ≤ Ep.root := by exact_mod_cast order_le j
    have pos := mul_pos (Epoch.big_pos 1_550_000) Ep.a_pos
    price only [hx, mul_le_mul_of_nonneg_left le pos.le]
  · intro y hy my
    obtain ⟨le, touch⟩ := (sh y (my.mono And.right)).only hy
    exact eqn y ((my.mono And.left).and le) touch hy

end Leg

public theorem macro_pass [Ladder] (s : Session j) (valid : s.Valid) : Final s := by
  intro x b hx v hv blank adm
  apply Zone.cover hx Air.geo
    (wedge_sub Air.geo (levN 47) fitsDeep.level (by norm_num)) valid hv (by norm_num) fitsHaze
  intro p hp nz
  have off : OffAxis p := by
    rw [← Air.geo.axis_clear_iff]
    by_contra h
    exact Ev.not_iff.mp nz (blank p ⟨hp.1, h⟩)
  obtain ⟨l, hl, t⟩ := contact hp off
  have supp : Ev (p ∈ tsupport v) := nz.mono fun n => subset_tsupport _ n
  have clk : Ev (p ∈ s.clock 0.27) := by
    evt [hv.supp, supp] with s h
    exact (s h).1
  exact (Leg.mk (s := s) (a := max (p 0 - 2 * K.val ^ (-radius)) (s.lo 0.27))
    hl off (supp.and hp.1) t adm clk (Ev.all rfl)).zone

end Gale
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
