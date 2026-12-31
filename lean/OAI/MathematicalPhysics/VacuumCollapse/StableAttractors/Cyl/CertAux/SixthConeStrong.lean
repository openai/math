module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeTrialBody
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact

/-!
# Strong transfer of radial estimates

* `View`: C¹ trial comparison, C⁰ metric comparison with a frozen model.
  Gives signed comparability with the gap, and strict velocity estimates
  off the graph. Reused for weak transfer.
* `Strong`: with one more derivative we have the strict velocity estimate
  even next to the graph. If we can freeze around any time, this gives a
  certificate (`Scene.passes`).
* `Scene.position`: perturbation estimate using the escape comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter Topology

/-- Standardize an infinitesimal margin. -/
structure Tiny (d : ℋ ℝ) : Prop where
  cv : Cv d 0
  pos : Ev (0 < d)

lemma standardize (p : ℋ (ℝ → Prop))
    (h : ∀ d : ℋ ℝ, Tiny d → Ev (p d)) : ∃ d : ℝ, 0 < d ∧ Ev (p d) :=
  Spillover.right fun d hc he => h d ⟨hc, he⟩

lemma Tiny.small {d : ℋ ℝ} (h : Tiny d) {a : ℝ} (ha : 0 < a) :
    Ev (d < a) := cvLt h.cv (cvK a) ha

lemma Tiny.le_inv {x d : ℋ ℝ} {a : ℝ} (hd : Tiny d) (cx : Cv x a) : Ev (x ≤ d⁻¹) := by
  have c : Cv (d*x) 0 := zero_mul a ▸ hd.cv.mul cx
  evt [c.ev (ge_mem_nhds zero_lt_one), hd.pos] with h p
  rw [← one_div]
  exact (le_div_iff₀' p).mpr h

lemma Tiny.abs_le {x y d : ℋ ℝ} (hd : Tiny d) (h : Gauge.ordinary.Dom x y) :
    Ev (|x| ≤ d⁻¹*|y|) := by
  obtain ⟨C, b⟩ := h
  evt [hd.le_inv (cvK C), b] with j b
  exact b.trans (mul_le_mul_of_nonneg_right j (abs_nonneg _))

/-- Commensurate with signs. -/
def Tracks (x y : ℋ ℝ) : Prop :=
  ∃ r : ℋ ℝ, ∃ a > (0 : ℝ), Cv r a ∧ Ev (x = r*y)

namespace Tracks
variable {x y z d : ℋ ℝ} {a b : ℝ}

lemma of_div (cx : Cv x a) (cy : Cv y b) (p : 0 < a / b) : Tracks x y := by
  have ne : b ≠ 0 := by rintro rfl; simp at p
  refine ⟨x/y, _, p, cx.div cy ne, ?_⟩
  evt [cv_ne cy (cvK 0) ne] with n
  rw [div_mul_cancel₀ _ n]

lemma symm (h : Tracks x y) : Tracks y x := by
  obtain ⟨r, a, p, c, e⟩ := h
  refine ⟨_, _, inv_pos.mpr p, c.inv₀ p.ne', ?_⟩
  evt [e, cv_ne c (cvK 0) p.ne'] with e n
  rw [e, inv_mul_cancel_left₀ n]

lemma trans (h : Tracks x y) (j : Tracks y z) : Tracks x z := by
  obtain ⟨r, a, p, c, e⟩ := h
  obtain ⟨s, b, q, v, f⟩ := j
  refine ⟨r*s, _, mul_pos p q, c.mul v, ?_⟩
  evt [e, f]
  rw [e, f, mul_assoc]

lemma signs (h : Tracks x y) : Ev ((x = 0 ↔ y = 0) ∧ (x < 0 ↔ y < 0)) := by
  obtain ⟨r, a, p, c, e⟩ := h
  evt [e, cvLt (cvK _) c p] with e p
  rw [e]
  exact ⟨by simp [p.ne'], by simpa using (mul_lt_mul_iff_right₀ p (b := y) (c := 0))⟩

lemma lower (h : Tracks x y) (hd : Tiny d) : Ev (0 ≤ y → d*y ≤ x) := by
  obtain ⟨r, a, p, c, e⟩ := h
  evt [e, cvLt hd.cv c p] with e p
  rw [e]
  exact mul_le_mul_of_nonneg_right p.le

lemma upper_neg (h : Tracks x y) (hd : Tiny d) : Ev (y ≤ 0 → d⁻¹*y ≤ x) := by
  obtain ⟨r, a, p, c, e⟩ := h
  evt [e, hd.le_inv c] with e j
  rw [e]
  exact mul_le_mul_of_nonpos_right j

lemma cost (h : Tracks x y) : Gauge.ordinary.Dom x y := by
  obtain ⟨r, a, p, c, e⟩ := h
  have j := c.dom.mul_right y
  simp only [one_mul] at j
  exact j.congr (e.mono fun i => i.symm)

end Tracks

variable {k : ℕ∞} {s : Side}

/-! ## Frozen windows -/

/-- Geometry and pinned trial. -/
structure Cast (s : Side) where
  g : GField
  h : Horizon
  f : X 4 → ℝ

namespace Cast

variable (A : Cast s)

abbrev gap (x : X 4) := Cyl.gap A.h x
abbrev slope (x : X 4) := out A.f x
abbrev depth (x : X 4) := A.f x - 0.25
abbrev Speed (c : ℝ) (x : X 4) :=
  ∀ v, UnitVel (A.g x) v → c*A.depth x ≤ -s.sign * fderiv ℝ A.f x v

end Cast

/-- Window comparison with a certified model: C⁰ metrics,
C¹ horizons and trials. -/
structure View (I : ℋ (Set ℝ)) (A : ℋ (Cast s)) (B : ℋ ℝ) (A₀ : Cast s) : Prop where
  pin : Ev (Pin 1 I A.h A.f)
  hor : Ev (IsHorizon 1 s A.g I A.h)
  temp : Ev (∀ x ∈ tube 1, x 0 ∈ I → Temporal (A.g x))
  hor₀ : IsHorizon 1 s A₀.g univ A₀.h
  temp₀ (x) : x ∈ tube 1 → Temporal (A₀.g x)
  cert₀ : ∃ c, Cert 1 s A₀.g univ A₀.h A₀.f c
  horCmp : Hor 1 I B A.h A₀.h
  metCmp {x : ℋ (X 4)} {x₀} : Fits I B x x₀ → Cv (A.g x) (A₀.g x₀)
  cmp : Maps 1 I B A.f A₀.f

structure Strong (I : ℋ (Set ℝ)) (A : ℋ (Cast s)) (B : ℋ ℝ) (A₀ : Cast s) : Prop
    extends View I A B A₀ where
  higher : Maps 2 I B A.f A₀.f
  met : Maps 1 I B A.g A₀.g

variable {I : ℋ (Set ℝ)} {B : ℋ ℝ}
  {x : ℋ (X 4)} {x₀ : X 4}
  {A : ℋ (Cast s)} {A₀ : Cast s}
variable {d : ℋ ℝ}

namespace View
variable (w : View I A B A₀) (p : Fits I B x x₀)
include w p

lemma value : Cv (A.depth x) (A₀.depth x₀) := (w.cmp p).val.sub (cvK _)

lemma gap_cv (hp : 0 < rad x₀) : Cv (A.gap x) (A₀.gap x₀) :=
  p.radius.sub (w.horCmp p hp).val

lemma out_cv (hp : 0 < rad x₀) : Cv (A.slope x) (A₀.slope x₀) :=
  cv_eval ((w.cmp p).fderiv_cv le_rfl) (p.radialJet 0 hp).val

lemma out_pos₀ (hz : 0 ≤ A₀.gap x₀) : 0 < A₀.slope x₀ := by
  obtain ⟨_, c⟩ := w.cert₀
  exact c.pos.trans_le (c.slope _ trivial p.ref hz)

-- Even on the axis, negativity is definite.

lemma gap_negative (hn : A₀.gap x₀ < 0) : ∃ z < 0, Cv (A.gap x) z := by
  by_cases hp : 0 < rad x₀
  · exact ⟨_, hn, w.gap_cv p hp⟩
  obtain ⟨t, ht, ct⟩ := exists_cv_mem isCompact_Icc (show Ev (A.h x ∈ Icc 0.24 0.26) by
    evt [w.hor, p.slab] with h s
    exact Ioo_subset_Icc_self (h.range _ s))
  exact ⟨_, by linarith [ht.1], p.radius.sub ct⟩

lemma pre (hz : Ev (0 ≤ A.gap x)) : 0 ≤ A₀.gap x₀ := by
  by_contra! hn
  obtain ⟨_, neg, c⟩ := w.gap_negative p hn
  exact neg.not_ge (cvLe (cvK _) c hz)

lemma graph (hz : Cv (A.gap x) 0) : A₀.gap x₀ = 0 := by
  rcases le_or_gt 0 (A₀.gap x₀) with h|h
  · exact tendsto_nhds_unique (w.gap_cv p (w.hor₀.high_pos trivial h)) hz
  obtain ⟨_, neg, c⟩ := w.gap_negative p h
  exact (neg.ne (tendsto_nhds_unique c hz)).elim

lemma graph_ray (he : A₀.gap x₀ = 0) {r : ℋ ℝ} (hr : Ev (r ∈ uIcc (A.h x) (rad x))) :
    Fits I B (ray x r) x₀ := by
  obtain ⟨hp, hx⟩ := w.hor₀.gap_span trivial he
  obtain ⟨a, ha, c⟩ := exists_cv_uIcc (w.horCmp p hp).val p.radius hr
  rw [← sub_eq_zero.mp he, uIcc_self, mem_singleton_iff] at ha
  subst a
  have angle := p.tail.post (continuousAt_ang (rad_pos.mp hp))
  refine ⟨?_, by simp only [ray_time]; exact p.slab, ?_⟩
  · rw [← ray_self x₀]
    exact at_cons p.time (c.smul angle)
  · evt [p.pos hp, c.ev (Ioo_mem_nhds hp hx)] with n b
    exact (ray_rad n b.1).le.trans b.2.le

/-- Freezing at a point on the graph. Functions constant along the graph
with strictly positive radial derivative at that point: shift that
constant to zero, and they're comparable to the gap, by radial MVT. -/
lemma track_near (he : A₀.gap x₀ = 0)
    {u : ℋ Horizon} {u₀ : Horizon}
    (cmp : ∀ y : ℋ (X 4), Fits I B y x₀ → CvJet 1 u y u₀ x₀)
    (co : 0 < out u₀ x₀) {b : ℝ} (trace : Ev (u (foot A.h x) = b)) :
    Tracks (u x - b) (A.gap x) := by
  have hp := (w.hor₀.gap_span trivial he).1
  have diff : Ev (∀ r ∈ uIcc (A.h x) (rad x), DifferentiableAt ℝ u (ray x r)) :=
    Ev.forall_imp.mpr fun _ hr =>
      ((cmp _ (w.graph_ray p he hr)).uc 1 (by simp)).mono fun t => t.diff (by simp)
  obtain ⟨r, hr, eq⟩ := Ev.exists_and.mp (show Ev (∃ r ∈ uIcc (A.h x) (rad x),
      u x - b = out u (ray x r) * A.gap x) by
    evt [w.hor, p.slab, p.pos hp, diff, trace] with a t p d e
    rw [← e]
    simpa only [ray_self, foot, Cast.gap, gap] using ray_mvt (a.span t).1 p d)
  have n := w.graph_ray p he hr
  exact ⟨_, _, co, cv_eval ((cmp _ n).fderiv_cv le_rfl) (n.radialJet 0 hp).val, eq⟩

lemma track : Tracks (A.depth x) (A.gap x) := by
  obtain ⟨_, c⟩ := w.cert₀
  rcases lt_trichotomy (A₀.gap x₀) 0 with neg | e | pos
  · have n := sub_neg.mpr ((c.lt _ trivial p.ref).mpr neg)
    obtain ⟨_, neg, c⟩ := w.gap_negative p neg
    exact .of_div (w.value p) c (div_pos_of_neg_of_neg n neg)
  · refine w.track_near p e (fun _ => w.cmp) (w.out_pos₀ p e.ge) ?_
    evt [p.pos (w.hor₀.gap_span trivial e).1, p.slab, w.pin] with r t pin
    exact pin.value t r
  · have n := sub_pos.mpr ((c.gt trivial p.ref).mpr pos)
    exact .of_div (w.value p) (w.gap_cv p (w.hor₀.high_pos trivial pos.le)) (div_pos n pos)

lemma signs : Ev ((A.f x = 0.25 ↔ A.gap x = 0) ∧ (A.f x < 0.25 ↔ A.gap x < 0)) := by
  simpa only [Cast.depth, sub_eq_zero, sub_neg] using (w.track p).signs

lemma slope (hd : Tiny d) (hz : Ev (0 ≤ A.gap x)) :
    Ev (d ≤ A.slope x) :=
  have j := w.pre p hz
  (cvLt hd.cv (w.out_cv p (w.hor₀.high_pos trivial j)) (w.out_pos₀ p j)).mono fun i => i.le

lemma temporal : Ev (Temporal (A.g x)) := by
  evt [w.temp, p.inside, p.slab] with t i j
  exact t x i j

lemma speed (hd : Tiny d) (hp : 0 < A₀.gap x₀) :
    Ev (A.Speed d x) := by
  obtain ⟨_, c⟩ := w.cert₀
  refine Ev.forall_imp.mpr fun v hv => ?_
  obtain ⟨v₀, cv, unit⟩ := vel_cv (w.metCmp p) (w.temp₀ _ p.ref) hv
  have a := c.speed _ trivial p.ref hp.le _ unit.1 unit.2
  apply (cvLt (hd.cv.mul (w.value p)) ((cvK (-s.sign)).mul
    (cv_eval ((w.cmp p).fderiv_cv le_rfl) cv)) ?_).mono (fun i => i.le)
  rw [zero_mul]
  exact (mul_pos c.pos (sub_pos.mpr ((c.gt trivial p.ref).mpr hp))).trans_le a

lemma post (hd : Tiny d) (hp : A₀.gap x₀ < 0) :
    Ev (A.Speed d⁻¹ x) := by
  obtain ⟨_, c⟩ := w.cert₀
  refine Ev.forall_imp.mpr fun v hv => ?_
  obtain ⟨v₀, cv, _⟩ := vel_cv (w.metCmp p) (w.temp₀ _ p.ref) hv
  have cy := hd.cv.mul ((cvK (-s.sign)).mul (cv_eval ((w.cmp p).fderiv_cv le_rfl) cv))
  rw [zero_mul] at cy
  have j := cvLt (w.value p) cy (sub_neg.mpr ((c.lt _ trivial p.ref).mpr hp))
  evt [j, hd.pos] with i pos
  exact (inv_mul_le_iff₀ pos).mpr i.le

end View

namespace Strong
variable (w : Strong I A B A₀) (p : Fits I B x x₀)
include w p

lemma escape_cmp (he : A₀.gap x₀ = 0) :
    CvJet 1 (escape s A.g A.f) x (escape s A₀.g A₀.f) x₀ :=
  escape_jet (k := 1) s (w.higher p) (w.met p) (w.temp₀ _ p.ref) (w.out_pos₀ p he.ge)

lemma escape_track (he : A₀.gap x₀ = 0) :
    Tracks (escape s A.g A.f x) (A.depth x) := by
  refine Tracks.trans ?_ (w.track p).symm
  obtain ⟨_, c⟩ := w.cert₀
  have op := out_escape c w.hor₀ w.temp₀ he ((w.escape_cmp p he).reg.diff le_rfl)
  have hp := (w.hor₀.gap_span trivial he).1
  have q : Fits I B (foot A.h x) x₀ := w.graph_ray p he (.all left_mem_uIcc)
  have pos := cvLt (cvK 0) (w.out_cv q hp) (w.out_pos₀ q he.ge)
  have e : Ev (escape s A.g A.f (foot A.h x) = 0) := by
    evt [w.hor, p.slab, p.pos hp, q.slab, pos, w.temporal q, w.pin] with a t r t' d m pin
    have eq := a.foot_gap t r
    exact escape_zero a t' eq m d (pin.normal a le_rfl t' eq)
  simpa using w.track_near p he (fun _ r => w.escape_cmp r he) op e

lemma pre_speed (hd : Tiny d) (hz : Ev (0 ≤ A.gap x)) : Ev (A.Speed d x) := by
  rcases (w.pre p hz).lt_or_eq with lt|eq
  · exact w.speed p hd lt
  evt [(w.escape_track p eq.symm).lower hd, (w.track p).signs, hz, w.temporal p]
    with j signs z t
  exact fun v hv => (j (le_of_not_gt (signs.2.not.mpr z.not_gt))).trans (escape_le s A.f t v hv)

lemma post_speed (hd : Tiny d) (hz : Ev (A.gap x ≤ 0)) : Ev (A.Speed d⁻¹ x) := by
  rcases lt_trichotomy (A₀.gap x₀) 0 with lt|eq|gt
  · exact w.post p hd lt
  · evt [(w.escape_track p eq).upper_neg hd, (w.track p).signs, hz, w.temporal p]
      with j signs z t
    rw [le_iff_lt_or_eq, ← signs.1, ← signs.2, ← le_iff_lt_or_eq] at z
    exact fun v hv => (j z).trans (escape_le s A.f t v hv)
  · exact (gt.not_ge (cvLe (w.gap_cv p (w.hor₀.high_pos trivial gt.le)) (cvK _) hz)).elim

end Strong

/-! ## Uniform estimates -/

/-- Around any time, we can freeze at some model (with some time offset),
achieving comparison P. -/
def CanFreeze (P : ℋ ℝ → Cast s → Prop) : Prop :=
  ∀ t : ℋ ℝ, ∃ (B : ℋ ℝ), ∃ A₀, (∃ a : ℝ, Cv (t-B) a) ∧ P B A₀

namespace CanFreeze
variable {P : ℋ ℝ → Cast s → Prop} (e : CanFreeze P)
include e

lemma fit (ht : Ev (x 0 ∈ I)) (hx : Ev (x ∈ tube 1)) :
    ∃ (B : ℋ ℝ), ∃ A₀ x₀, P B A₀ ∧ Fits I B x x₀ := by
  obtain ⟨_, _, ⟨_, ct⟩, j⟩ := e (x 0)
  obtain ⟨y, _, c⟩ := exists_cv_mem (x := X.tail x) (ball_compact 1) hx
  exact ⟨_, _, _, j, by simpa only [X.cons_tail] using at_cons ct c, ht, hx⟩

lemma point (hx : Ev (x ∈ tube 1)) :
    ∃ (B : ℋ ℝ), ∃ A₀ x₀, P B A₀ ∧ Fits univ B x x₀ :=
  e.fit (.all trivial) hx

end CanFreeze

abbrev Scene (I : ℋ (Set ℝ)) (A : ℋ (Cast s)) := CanFreeze (Strong I A)

def Post (A : Cast s) (C : ℝ) : Prop :=
  ∀ x ∈ tube 1,
    |A.gap x| ≤ C * |A.depth x| ∧ |A.depth x| ≤ C * |A.gap x| ∧
    (A.gap x ≤ 0 → ∀ v : X 4, v 0 = 1 → Future (A.g x) dtCov v →
      C * A.depth x ≤ -s.sign * fderiv ℝ A.f x v)

lemma Scene.passes (e : Scene I A) (hd : Tiny d) (pin : Ev (Pin k I A.h A.f)) :
    Ev (Cert k s A.g I A.h A.f d) := by
  have all : Ev (∀ x : X 4, x 0 ∈ I → x ∈ tube 1 →
      ((A.f x = 0.25 ↔ A.gap x = 0) ∧ (A.f x < 0.25 ↔ A.gap x < 0)) ∧
      (0 ≤ A.gap x → d ≤ A.slope x ∧ A.Speed d x)) := by
    refine Ev.forall_imp.mpr fun x ht => Ev.imp_iff.mpr fun hx => ?_
    obtain ⟨_, _, _, j, p⟩ := e.fit ht hx
    exact (j.signs p).and (Ev.imp_iff.mpr fun z => (j.slope p hd z).and (j.pre_speed p hd z))
  evt [all, pin, hd.pos] with a j p
  exact ⟨p, j.reg, j.rim, fun _ t i => (a _ t i).1.1, fun _ t i => (a _ t i).1.2,
    fun _ t i z => ((a _ t i).2 z).1,
    fun _ t i z v hv m => ((a _ t i).2 z).2 v ⟨hv, m⟩⟩

lemma Scene.post (e : Scene univ A) :
    ∃ C > (0 : ℝ), Ev (Post A C) := by
  obtain ⟨c, p, j⟩ := standardize (fun d => Post A d⁻¹) fun d hd => by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨_, _, _, w, p⟩ := e.point hx
    have t := w.track p
    refine (hd.abs_le t.symm.cost).and ((hd.abs_le t.cost).and (Ev.imp_iff.mpr fun z => ?_))
    exact (w.post_speed p hd z).mono fun i v hv m => i v ⟨hv, m⟩
  exact ⟨_, inv_pos.mpr p, j⟩

/-! ## Position perturbation

Use the old trial on the perturbed geometry. At a point on
the perturbed graph where its depth error is maximal in absolute
value, the perturbed escape is still exactly zero. -/

structure Peak (h f : Horizon) (x : X 4) : Prop where
  eq : gap h x = 0
  max (y : X 4) : gap h y = 0 → |f y - 0.25| ≤ |f x - 0.25|

lemma peak_exists {g : GField} {h f : Horizon} {L : ℝ}
    (hh : IsHorizon 1 s g univ h) (hp : 0 < L) (ph : Periodic h L) (pf : Periodic f L)
    (r : ∀ x ∈ tube 1, ContinuousAt f x) :
    ∃ x, Peak h f x := by
  let K := {x | gap h x = 0}
  have sub : K ⊆ tube 1 := fun _ => hh.graph_mem trivial
  have compact : PeriodCompact L K := by
    refine (PeriodCompact.tube hp 1).subset sub ?_
      (fun x => congrArg (· = 0) (gap_periodic ph x))
    unfold K
    rw [← isOpen_compl_iff, compl_ofPred]
    simp_rw [← ne_eq, ne_iff_lt_or_gt]
    exact hh.open_gap_neg.union hh.open_gap_pos
  have ne : K.Nonempty :=
    ⟨_, hh.foot_gap (x := X.cons 0 (1 : X 3)) trivial (by
      rw [rad_cons]; exact len_pos.mpr one_ne_zero)⟩
  have c : ContinuousOn (fun x => |f x - 0.25|) K := fun x i =>
    ((r x (sub i)).sub continuousAt_const).abs.continuousWithinAt
  obtain ⟨x, i, top⟩ := compact.exists_isMaxOn ne (fun x => by rw [pf x]) c
  exact ⟨x, i, fun _ m => top m⟩

lemma Peak.critical {g : GField} {h f : Horizon} {x : X 4}
    (p : Peak h f x) (hh : IsHorizon 1 s g univ h) :
    fderiv ℝ (f ∘ foot h) x = 0 := by
  have hp := (hh.gap_span trivial p.eq).1
  have b : ∀ᶠ y in 𝓝 x, |(f ∘ foot h) y - 0.25| ≤ |(f ∘ foot h) x - 0.25| := by
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hp)] with y hr
    rw [Function.comp_apply, Function.comp_apply, foot_self p.eq]
    exact p.max _ (hh.foot_gap trivial hr)
  rcases le_total 0 ((f ∘ foot h) x - 0.25) with h|h
  · apply IsLocalMax.fderiv_eq_zero
    filter_upwards [b] with y hy
    rw [abs_of_nonneg h, abs_le] at hy
    exact (sub_le_sub_iff_right _).mp hy.2
  · apply IsLocalMin.fderiv_eq_zero
    filter_upwards [b] with y hy
    rw [abs_of_nonpos h, abs_le, neg_neg] at hy
    exact (sub_le_sub_iff_right _).mp hy.1

structure Perturb (A : Cast s) (g' : GField) (h' : Horizon) (L ε δ : ℝ) : Prop where
  temp (x : X 4) : x ∈ tube 1 → Temporal (g' x)
  hor : IsHorizon 1 s g' univ h'
  pos : 0 < L
  pf : Periodic A.f L
  ph : Periodic h' L
  close (x : X 4) : |h' x - A.h x| ≤ δ
  le : ε ≤ δ
  metric (x : X 4) : gap h' x = 0 → ‖g' x - A.g x‖ ≤ ε

namespace Scene

variable {g' : ℋ GField} {h' : ℋ Horizon} {L ε : ℋ ℝ}
variable (e : Scene univ A) (hd : Tiny d)
  (p : Ev (Perturb A g' h' L ε d))

include e hd p

lemma peak_cost (a : Ev (Peak h' A.f x)) :
    Gauge.ordinary.Dom (A.depth x) ε := by
  have hx : Ev (x ∈ tube 1) := by evt [p, a]; exact p.hor.graph_mem trivial a.eq
  obtain ⟨_, _, _, w, i⟩ := e.point hx
  -- Coarse closeness puts us on the graph in this window.
  have he := w.graph i (squeeze_zero_norm' (by
    evt [p, a]
    rw [Real.norm_eq_abs, Cast.gap, gap, sub_eq_zero.mp a.eq]
    exact p.close x) hd.cv)
  have op := w.out_pos₀ i he.ge
  have tm := w.temp₀ _ i.ref
  have high := cvLt (cvK _) (w.out_cv i (w.hor₀.gap_span trivial he).1) op
  have zero : Ev (escape s g' A.f x = 0) := by
    evt [p, a, hx, high, w.pin] with p a hx op pin
    exact escape_zero p.hor trivial a.eq (p.temp x hx) op
      (p.hor.critical trivial le_rfl a.eq ((pin.reg _ trivial hx).diff le_rfl) (a.critical p.hor))
  -- So original escape tracks the error. Compare it with zero:
  -- it changes by at most the cost of the metric perturbation.
  have cg := w.metCmp i
  have cg' := cv_close (y := g' x) hd.cv cg (by evt [p, a]; exact (p.metric x a.eq).trans p.le)
  have cf := (current_jet (k := 0) s (w.cmp i)).val
  have cost := dom_post_cv ((push_reg tm (tail_ne s op)).lower le_top)
    (cg.prodMk_nhds cf) (cg'.prodMk_nhds cf)
  refine (w.escape_track i he).symm.cost.trans ((cost.congr ?_).mono ?_)
  · evt [zero]
    exact sub_eq_self.mpr zero
  · evt [p, a]
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      abs_norm, norm_sub_rev (A.g x)]
    exact (p.metric x a.eq).trans (le_abs_self _)

lemma position :
    Ev (∀ x, |h' x - A.h x| ≤ d⁻¹ * ε) := by
  obtain ⟨_, _, _, v⟩ := e 0
  obtain ⟨x, a⟩ := Ev.exists_iff.mp (show Ev (∃ x, Peak h' A.f x) by
    evt [p, v.pin] with p pin
    exact peak_exists p.hor p.pos p.ph p.pf (fun _ i => (pin.reg _ trivial i).continuousAt))
  have low : Ev (0 ≤ ε) := by evt [p, a]; exact (norm_nonneg _).trans (p.metric _ a.eq)
  -- Control gap everywhere on perturbed horizon by maximal error.
  have all : Ev (∀ y, gap h' y = 0 → |A.gap y| ≤ d⁻¹ * ε) := by
    refine Ev.forall_imp.mpr fun y hy => ?_
    have ty : Ev (y ∈ tube 1) := by evt [p, hy]; exact p.hor.graph_mem trivial hy
    obtain ⟨_, _, _, w, i⟩ := e.point ty
    have depth := (e.peak_cost hd p a).mono_left (x := A.depth y)
      (by evt [a, hy]; exact a.max _ hy)
    have b := hd.abs_le ((w.track i).symm.cost.trans depth)
    evt [b, low]
    rwa [abs_of_nonneg low] at b
  evt [v.hor, p, hd.pos, low, all] with H p pos low all
  intro y
  by_cases n : X.tail y = 0
  · rw [← X.cons_tail y, n, p.hor.axis, H.axis, sub_self, abs_zero]
    exact mul_nonneg (inv_pos.mpr pos).le low
  -- Evaluate at the footpoint on the perturbed horizon.
  have j := all _ (p.hor.foot_gap trivial (rad_pos.mpr n))
  have m := (p.hor.span (x := y) trivial).1
  rwa [Cast.gap, gap, foot, H.ray_height _ m, ray_rad (rad_pos.mpr n) m] at j

omit hd p in
lemma position_bound :
    ∃ δ : ℝ, 0 < δ ∧
      Ev (∀ g' h' (ε L : ℝ), Perturb A g' h' L ε δ →
        ∀ x, |h' x - A.h x| ≤ δ⁻¹ * ε) := by
  refine standardize _ fun d hd => ?_
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro g' h' ε L p
  exact Ev.forall_iff.mp (e.position hd p)

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux
