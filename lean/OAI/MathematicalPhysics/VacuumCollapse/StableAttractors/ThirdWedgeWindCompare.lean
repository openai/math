module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Decode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindDecode -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSoftAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBootstrap -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

-- internal

/-!
# Uniform stability of zoom under soft station convergence

The comparison step for [V] F1. First compare finite-time observations
at reference time r, launching at t and reading at u. For a query
escaping to the past, track the comoving phase together with its
derivative in the launch variables (reference time frozen). Start
at a later time receding slowly, chosen by diagonalizing finite-time
comparison. Under soft convergence we have only L¹-in-time control of
the small variational field. Integrate the exponential weight to
bound movement all the way down the tail.
Restore reference-time derivatives by exact dilation. Wide extension
is local with launch in the open tube; applies even at u=t.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

open Wedge Ray Cyl Set Filter Topology

@[expose] public section
namespace Wedge.Zoom

/-- Launch variables modulo a moving time shift. -/
def offset (B : ℝ) (a : Launch) : Launch := (a.1-B, a.2.1-B, a.2.2)

/-- Comparison even through infinite past. Actual times are compared
to the limit after subtracting `B`. The observation at query times
tending to the infinite past is differentiated in launch variables
(including launch time), not in query time itself. -/
structure FollowsZoom (Z : ℋ Zoom) (B : ℋ ℝ) (Z₀ : Zoom) : Prop where
  read {a : ℋ Launch} {a₀} (ha : Cv (offset B a) a₀) :
    CvJet 1 (fun x : Launch => Z.read x.1 x.2.1 x.2.2) a
      (fun x => Z₀.read x.1 x.2.1 x.2.2) a₀
  emit {a : ℋ Launch} {a₀} (ha : Cv (offset B a) a₀) :
    CvJet 1 (fun x : Launch => Z.emit x.1 x.2.1 x.2.2) a
      (fun x => Z₀.emit x.1 x.2.1 x.2.2) a₀
  basin {t : ℋ ℝ} {p : ℋ (Phase 3)} {t₀ p₀}
      (ht : Cv (t-B) t₀) (hp : Cv p p₀)
      (hx : len p₀.1 < 1) (hb : Z₀.Basin t₀ p₀) :
    Ev (Z.Basin t p)
  label {a : ℋ Launch} {r t p}
      (ha : Cv (offset B a) (r, t, p)) (hx : len p.1 < 1) (hb : Z₀.Basin t p) :
    CvJet 1 Z.aim a Z₀.aim (r, t, p)
  tail {a : ℋ Launch} {r t p} {u : ℋ ℝ}
      (ha : Cv (offset B a) (r, t, p)) (hu : Follows (u-B) atBot)
      (hx : len p.1 < 1) (hb : Z₀.Basin t p) :
    CvJet 1 (Z.view u) a Z₀.aim (r, t, p)
  finite {a : ℋ Launch} {r t p} {u : ℋ ℝ} {v}
      (ha : Cv (offset B a) (r, t, p)) (hu : Cv (u-B) v)
      (hx : len p.1 < 1) (hp : p.2 ≠ 0) (hv : v ≤ t) (hle : Ev (u ≤ a.2.1)) :
    CvJet 1 (Function.uncurry Z.view) (u, a)
      (Function.uncurry Z₀.view) (v, r, t, p)
  tail_dist {a : ℋ Launch} {r t p} {u : ℋ ℝ}
      (ha : Cv (offset B a) (r, t, p)) (hu : Follows (u-B) atBot)
      (hx : len p.1 < 1) (hb : Z₀.Basin t p) :
    ∃ c : ℝ, 0 < c ∧ ordinary.Dom (Z.view u a - Z.aim a) (Real.exp (c * (u-a.1)))

end Wedge.Zoom

end

-- begin internal

namespace WindCompare
open Wedge.Zoom Station
open scoped Accelerate

/-! ### Shifting times of jets

To compose along a map into data of launch type, compare the map
to its reference after offsetting each time. Similar for the
flight type (launch data without reference time). At restored
launches, `jet_one` assembles jet convergence directly. -/

abbrev Flight := ℝ × Phase 3

lemma offset_eq (B : ℝ) (x : Launch) : offset B x = x - (B, B, 0) :=
  Prod.ext rfl (Prod.ext rfl (sub_zero _).symm)

lemma offset_jet {a : ℋ Launch} {B : ℋ ℝ} {a₀ : Launch}
    (ha : Cv (offset B a) a₀) : CvJet 1 (offset B) a (fun x => x) a₀ := by
  simp only [funext (offset_eq _)] at ha ⊢
  exact .sub_id ha

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type} [Axes E ι] {x : ℋ E} {x₀ : E}

lemma zero_shift {f : ℋ (E → F)} {f₀ : E → F} (h : CvJet 1 f x f₀ x₀) :
    CvJet 1 (fun y => f y - 0) x f₀ x₀ := by simpa only [sub_zero]

lemma jet_one {f : ℋ (E → F)} {f₀ : E → F}
    (h : Ev (CAt 1 f x)) (h₀ : CAt 1 f₀ x₀)
    (v : Cv (f x) (f₀ x₀)) (d : Cv (fderiv ℝ f x) (fderiv ℝ f₀ x₀)) :
    CvJet 1 f x f₀ x₀ where
  uc _ hn := h.mono fun g => g.lower hn
  reg := h₀
  cv := by
    rintro (_ | ⟨i, _ | w⟩) hw
    · exact v
    · exact d.clm_apply cv_const
    · simp only [List.length_cons] at hw; norm_cast at hw

end

/-! ### Finite-time observations -/

variable {c : Source.Config}

/-- Soft convergence; `B` is an integer multiple of the limiting period. -/
structure FollowsWind (S : Station c) (T : ℋ (Station c)) (B : ℋ ℝ) : Prop where
  limiting : S.Winds
  wind : Ev T.Winds
  soft : ∀ ε > 0, Ev (soft ε S T)
  shift : ∃ n : ℋ ℤ, @B = (fun [Cur] => (n : ℤ) * S.L)

variable {S : Station c} {T : ℋ (Station c)} {B : ℋ ℝ}

open ContinuousLinearMap in
theorem cv_cot {t : ℋ ℝ} {p : ℋ (Phase 3)} {t₀ p₀}
    (hp : Cv p p₀)
    {f : ℋ (X 4 → X 4)} {f₀ : X 4 → X 4}
    (h : CvJet 3 (fun x => f x - X.cons B 0) (event t p) f₀ (event t₀ p₀))
    (hf₀ : ChartAt 2 f₀ (event t₀ p₀)) :
    CvJet 1 (fun a => sliceLift f a.1 a.2) (t, p)
      (fun a => sliceLift f₀ a.1 a.2) (t₀, p₀) := by
  have tail : CvJet 3 (fun x => X.tail (f x)) (event t p)
      (fun x => X.tail (f₀ x)) (event t₀ p₀) := by
    simpa only [X.tailL_apply, X.tail_sub, X.tail_cons, sub_zero] using h.clm (X.tailL _)
  have s : CvJet 3 (Function.uncurry (Ray.slice f)) (t, p.1)
      (Function.uncurry (Ray.slice f₀)) (t₀, p₀.1) :=
    tail.preClm (x := (t, p.1)) (x₀ := (t₀, p₀.1))
      (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  have j : CvJet 1 (fun x => jac (Ray.slice f x.1) x.2) (t, p.1)
      (fun x => jac (Ray.slice f₀ x.1) x.2) (t₀, p₀.1) :=
    (s.fderivR (by decide)).clm Mat.clmEquiv.symm.toContinuousLinearMap
  let point : Flight →L[ℝ] ℝ × X 3 := (fst ..).prod ((fst ..).comp (snd ..))
  have m : CvJet 1 Prod.snd (t, p) Prod.snd (t₀, p₀) :=
    (CvJet.id (k := 1) hp).preClm (x := (t, p)) (x₀ := (t₀, p₀)) (snd ..)
  refine ((s.lower (by decide)).preClm point).prodMk (((j.preClm point).prodMk m.snd).smooth
    (g₀ := fun y => y.1.inv.tp.mv y.2) ?_)
  exact CAt.mv (CAt.tp (CAt.matInv contDiffAt_fst hf₀.slice_ne)) contDiffAt_snd

variable {a : ℋ Launch} {a₀ : Launch}

namespace FollowsWind
variable (h : FollowsWind S T B)
include h

theorem v : Ev (T.zoom.b = S.zoom.b) := by
  evt [h.soft 1 zero_lt_one] with hs
  exact hs.v.symm

theorem cv_dil {d : ℋ (Launch → ℝ)} {d₀ : Launch → ℝ}
    (hd : CvJet 1 d a d₀ a₀) (hd₀ : 0 < d₀ a₀)
    {f : ℋ (Launch → Phase 3)} {f₀ : Launch → Phase 3}
    (hf : CvJet 1 f a f₀ a₀) :
    CvJet 1 (fun x => dilPhase T.zoom.b (d x) (f x)) a
      (fun x => dilPhase S.zoom.b (d₀ x) (f₀ x)) a₀ := by
  refine ((hd.prodMk hf).smooth
    ((dilPhase_reg S.zoom.b _ hd₀).lower le_top)).congr ?_ EventuallyEq.rfl
  evt [h.v] with e
  rw [e]
  exact EventuallyEq.rfl

theorem cv_depth {s t : ℋ (Launch → ℝ)} {s₀ t₀ : Launch → ℝ}
    (hs : CvJet 1 (fun x => s x - B) a s₀ a₀)
    (ht : CvJet 1 (fun x => t x - B) a t₀ a₀) :
    CvJet 1 (fun x => depth T.zoom.b (s x) (t x)) a
      (fun x => depth S.zoom.b (s₀ x) (t₀ x)) a₀ := by
  have hκ : Cv T.zoom.b.κ S.zoom.b.κ := cv_const.congr_ev
    (h.v.mono fun e => congrArg Rates.κ e.symm)
  have hd := ht.sub hs
  simp only [sub_sub_sub_cancel_right] at hd
  exact ((CvJet.const hκ).mul hd).smooth Real.contDiff_exp.contDiffAt

variable {t : ℋ ℝ} {p : ℋ (Phase 3)} {t₀ : ℝ} {p₀ : Phase 3}

theorem cot (ht : Cv (t-B) t₀) (hp : Cv p p₀) :
    CvJet 1 (fun a => sliceLift T.zoom.chart a.1 a.2) (t, p)
      (fun a => sliceLift S.zoom.chart a.1 a.2) (t₀, p₀) ∧
    CvJet 1 (fun a => sliceLift T.zoom.unchart a.1 a.2) (t, p)
      (fun a => sliceLift S.zoom.unchart a.1 a.2) (t₀, p₀) := by
  obtain ⟨n, e⟩ := h.shift
  change @B = _ at e
  subst B
  have cv : Cv (event t p - X.cons (n * S.L) 0) (event t₀ p₀) := by
    simp only [event, ← X.cons_sub, sub_zero]
    exact Cv.post (ht.prodMk_nhds hp.fst_nhds) (X.consEquiv 3).continuous.continuousAt
  obtain ⟨g, gi⟩ := h.limiting.chart_soft h.wind h.soft n cv
  exact ⟨cv_cot hp g (h.limiting.charted.chart _), cv_cot hp gi (h.limiting.charted.unchart _)⟩

theorem read (ha : Cv (offset B a) a₀) :
    CvJet 1 (fun x => T.zoom.read x.1 x.2.1 x.2.2) a
      (fun x => S.zoom.read x.1 x.2.1 x.2.2) a₀ := by
  have d := offset_jet ha
  have t := ha.snd_nhds.fst_nhds
  have dp := h.cv_depth (s := Prod.fst) (t := fun x => x.2.1) d.fst d.snd.fst
  have j := (h.cot t ha.snd_nhds.snd_nhds).2.preClm
    (x := a) (x₀ := a₀) (ContinuousLinearMap.snd ..)
  exact h.cv_dil (dp.smooth (contDiffAt_id.inv (depth_pos ..).ne'))
    (inv_pos.mpr (depth_pos ..)) (j.sub (CvJet.const cv_const))

theorem emit (ha : Cv (offset B a) a₀) :
    CvJet 1 (fun x => T.zoom.emit x.1 x.2.1 x.2.2) a
      (fun x => S.zoom.emit x.1 x.2.1 x.2.2) a₀ := by
  have d := offset_jet ha
  have t := ha.snd_nhds.fst_nhds
  have dp := h.cv_depth (s := Prod.fst) (t := fun x => x.2.1) d.fst d.snd.fst
  have q := (CvJet.const (cv_const (a := ((focus, 0) : Phase 3)))).add
    (h.cv_dil dp (depth_pos ..) d.snd.snd)
  let f : ℋ (Launch → Flight) := fun x =>
    (x.2.1, (focus, 0) + dilPhase T.zoom.b (depth T.zoom.b x.1 x.2.1) x.2.2)
  exact (h.cot t q.val).1.comp_shift (f := f) (b := (B, 0)) (d.snd.fst.prodMk (zero_shift q))

end FollowsWind

theorem side (hw : S.Winds) : GoodSide 3 .inner S.zoom.g := by
  have := hw.many
  exact (hw.opt.good.side .inner).of_le (by norm_cast; omega)

def Ready (a : Launch) := len a.2.2.1 < 1 ∧ a.2.2.2 ≠ 0

theorem ready_nhds (h : Ready a₀) : ∀ᶠ a in 𝓝 a₀, Ready a :=
  ((continuous_len.comp continuous_snd.snd.fst).continuousAt.eventually
    (gt_mem_nhds h.1)).and (continuous_snd.snd.snd.continuousAt.eventually_ne h.2)

theorem ready_ev (ha : Cv (offset B a) a₀) (h : Ready a₀) : Ev (Ready a) :=
  ha.ev (ready_nhds h)

theorem ready_segment {u : ℝ} (h : S.Winds) (hr : Ready a₀) (hu : u ≤ a₀.2.1) :
    Segment S.zoom.g a₀.2.1 u a₀.2.2 (tube 1) :=
  (side h).segment (by decide) hr.2 hr.1.le (by
    change 0 ≤ -1 * _
    simpa using (sub_nonpos.mpr hu))

namespace FollowsWind
variable (h : FollowsWind S T B)
include h

theorem finite {u : ℋ ℝ} {v : ℝ}
    (ha : Cv (offset B a) a₀) (hu : Cv (u-B) v)
    (hr : Ready a₀) (hle : Ev (u ≤ a.2.1)) :
    CvJet 1 (Function.uncurry T.zoom.view) (u, a)
      (Function.uncurry S.zoom.view) (v, a₀) := by
  obtain ⟨n, e⟩ := h.shift
  change @B = _ at e
  subst B
  have hf := flow_of_hessian .inner T.zoom.g S.zoom.g S.L
    (h.limiting.opt.periodic _) (side h.limiting) (h.wind.mono fun hw => side hw)
    h.limiting.opt.pos (by
      intro ε hε
      evt [h.soft ε hε] with hs
      obtain ⟨w, hc, hw, hi, hh⟩ := hs.symm.hess
      exact ⟨hs.symm.metric _, w, hc, hw, hi, hh.hess _⟩) n
    ha.snd_nhds.fst_nhds hu ha.snd_nhds.snd_nhds hr.2 (by
      evt [h.wind, ready_ev ha hr, hle] with hw hr he
      exact ready_segment hw hr he)
  let B : ℋ ℝ := (n : ℤ) * S.L
  have d : CvJet 1 (fun x => x - (B, B, B, 0)) (u, a) (fun x => x) (v, a₀) :=
    .sub_id (hu.prodMk_nhds (by simpa only [offset_eq] using ha))
  -- Precompose flow comparison, then zoom readout along the two flows.
  have q := hf.comp_shift (b := (B, B, 0))
    (f := fun x : ℝ × Launch => (x.2.2.1, x.1, x.2.2.2))
    (d.snd.snd.fst.prodMk (d.fst.prodMk d.snd.snd.snd))
  let f : ℋ (ℝ × Launch → Launch) := fun x =>
    (x.2.1, x.1, Ray.flow T.zoom.g 0 x.2.2.1 x.1 x.2.2.2)
  exact (h.read (a := f (u, a)) (ha.fst_nhds.prodMk_nhds (hu.prodMk_nhds q.val))).comp_shift
    (f := f) (b := (B, B, 0)) (d.snd.fst.prodMk (d.fst.prodMk (zero_shift q)))

end FollowsWind

/-! ### Tail fencing

If `w` is nonnegative continuous with mass ≤ 1 on unit
intervals, integrate `(1+w) e^(kt)` by geometric series.
Use this to bootstrap backwards.
-/

structure Weak (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  nonneg : ∀ t, 0 ≤ w t
  mass : ∀ t, (∫ u in t..t+1, w u) ≤ 1

namespace Weak

open intervalIntegral
variable {w : ℝ → ℝ} {k r C : ℝ}

open Real (exp)

def series (k : ℝ) := 2 / (1 - exp (-k))

lemma estimate (hw : Weak w) (hk : 0 < k) (a b r : ℝ) :
    (∫ t in a..b, (1 + w t) * exp (k*(t-r))) ≤ series k * exp (k*(b-r)) := by
  have den : 0 < 1 - exp (-k) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk))
  let f := fun t => 1 + w t
  have fp t : 0 ≤ f t := add_nonneg zero_le_one (hw.nonneg t)
  have fc : Continuous f := continuous_const.add hw.cont
  have i : Continuous (fun t => (1 + w t) * exp (k*(t-r))) := fc.mul (by fun_prop)
  obtain ⟨n, hn⟩ := exists_nat_gt (b - a)
  induction n generalizing b with
  | zero =>
    have le : b ≤ a := by simpa using hn.le
    rw [integral_symm]
    refine (neg_nonpos.mpr (integral_nonneg le
      (fun t _ => mul_nonneg (fp t) (Real.exp_pos _).le))).trans ?_
    unfold series; positivity
  | succ n ih =>
    rw [← integral_add_adjacent_intervals (i.intervalIntegrable a (b-1)) (i.intervalIntegrable _ b)]
    have le : b-1 ≤ b := sub_le_self _ zero_le_one
    have mass : (∫ t in b-1..b, f t) ≤ 2 := by
      dsimp [f]
      rw [integral_add intervalIntegrable_const (hw.cont.intervalIntegrable ..), integral_const]
      simpa [← one_add_one_eq_two] using hw.mass (b-1)
    calc
      _ ≤ series k * exp (k*(b-1-r)) + 2 * exp (k*(b-r)) := by
        refine add_le_add (ih _ (by push_cast at hn; linarith only [hn])) ?_
        apply le_trans _ (mul_le_mul_of_nonneg_right mass (Real.exp_pos _).le)
        rw [← integral_mul_const]
        apply integral_mono_on le (i.intervalIntegrable ..)
          ((fc.mul continuous_const).intervalIntegrable ..)
        exact fun t ht => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hk.le)) (fp t)
      _ = _ := by
        rw [show k*(b-1-r) = -k + k*(b-r) by ring, Real.exp_add, series]
        field_simp; ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem fence (hw : Weak w) (hk : 0 < k) (hC : 0 < C)
    {R s : ℝ} {x : E} {f f' : ℝ → E}
    (hf : ∀ t ≤ s, HasDerivAt f (f' t) t)
    (hb : ∀ t ≤ s, dist (f t) x ≤ R →
      ‖f' t‖ ≤ C * ((1 + w t) * Real.exp (k * (t-r))))
    (hs : C * series k * Real.exp (k * (s-r)) + dist (f s) x < R) :
    ∃ y, Tendsto f atBot (𝓝 y) ∧ ∀ u ≤ s,
      dist (f u) y ≤ C * series k * Real.exp (k * (u-r)) := by
  let cost := fun u => C * series k * exp (k*(u-r))
  have cont : Continuous (fun t => C * ((1+w t) * exp (k*(t-r)))) :=
    continuous_const.mul ((continuous_const.add hw.cont).mul (by fun_prop))
  have move {u v : ℝ} (hv : v ≤ u) (hu : u ≤ s) (stay : ∀ t ∈ Icc v u, dist (f t) x ≤ R) :
      dist (f u) (f v) ≤ cost u := by
    rw [dist_eq_norm]
    have d : DifferentiableOn ℝ f (Icc v u) :=
      fun t ht => (hf _ (ht.2.trans hu)).differentiableAt.differentiableWithinAt
    refine (norm_sub_le_integral_of_norm_deriv_le_of_le hv d.continuousOn
      (d.mono Ioo_subset_Icc_self) ?_ (cont.intervalIntegrable ..)).trans ?_
    · refine .of_forall fun t ht => ?_
      have h := ht.2.le.trans hu
      rw [(hf t h).deriv]
      exact hb t h (stay t ⟨ht.1.le, ht.2.le⟩)
    · rw [integral_const_mul]; unfold cost; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw.estimate hk v u r) hC.le
  have stay (t) (ht : t ≤ s) : dist (f t) x < R := by
    have nn : 0 ≤ cost s := by
      unfold cost; rw [mul_assoc]; apply mul_nonneg hC.le
      simpa using hw.estimate hk s s r
    refine bootstrap_uIcc (f := fun t => dist (f t) x) ?_
      (le_trans (le_add_of_nonneg_left nn) hs.le) ?_ t right_mem_uIcc
    · rw [uIcc_of_ge ht]
      exact fun _ h => ContinuousAt.continuousWithinAt
        ((hf _ h.2).continuousAt.dist continuousAt_const)
    · rw [uIcc_of_ge ht]
      intro a ha
      rw [uIcc_of_ge ha.2]
      intro ok
      refine (dist_triangle _ (f s) _).trans_lt (lt_of_le_of_lt (add_le_add ?_ le_rfl) hs)
      rw [dist_comm]
      exact move ha.2 le_rfl ok
  have hstep {u v : ℝ} (hv : v ≤ u) (hu : u ≤ s) : dist (f u) (f v) ≤ cost u :=
    move hv hu (fun _ ht => (stay _ (ht.2.trans hu)).le)

  have hc : Cauchy (map f atBot) := by
    refine (Metric.cauchySeq_iff' (β := OrderDual ℝ) (u := f)).mpr fun ε hε => ?_
    have ht : Tendsto cost atBot (𝓝 0) := by
      have hd := (tendsto_atBot_add_const_right atBot (-r) tendsto_id).const_mul_atBot hk
      simpa only [cost, Function.comp_def, id_eq, sub_eq_add_neg, mul_zero] using
        (Real.tendsto_exp_atBot.comp hd).const_mul (C * series k)
    obtain ⟨u, hu, lt⟩ := ((eventually_le_atBot s).and (ht.eventually (gt_mem_nhds hε))).exists
    exact ⟨u, fun v hv => by rw [dist_comm]; exact (hstep hv hu).trans_lt lt⟩
  obtain ⟨y, hy⟩ := cauchy_iff_exists_le_nhds.mp hc
  change Tendsto _ _ _ at hy
  exact ⟨y, hy, fun u hu => le_of_tendsto (tendsto_const_nhds.dist hy)
    ((eventually_le_atBot u).mono fun _ hv => hstep hv hu)⟩

end Weak

/-! ### The joint trajectory (phase, derivative)

Fix the reference time in variations; this isolates a homogeneous
linearized equation (no reference-time forcing). Restore the
reference variable later by exact dilation.
-/

abbrev State := Phase 3 × (Flight →L[ℝ] Phase 3)

def state (f : Launch → Phase 3) (a : Launch) : State :=
  (f a, fderiv ℝ (fun z => f (a.1, z)) a.2)

def path (Z : Zoom) (a : Launch) (u : ℝ) : State := state (Z.view u) a

def destination (Z : Zoom) (a : Launch) : State := state Z.aim a

def augment (f : Phase 3 → Phase 3) (x : State) : State :=
  (f x.1, (fderiv ℝ f x.1).comp x.2)

theorem path_deriv {Z : Zoom} (hz : Z.Charted) {u : ℝ}
    (hf : Flows Z.g 0 a₀.2.1 u a₀.2.2) :
    HasDerivAt (path Z a₀) (augment (rhs (Z.moving a₀.1) 0 u) (path Z a₀ u)) u := by
  let f t z := Z.view t (a₀.1, z)
  let g := rhs (Z.moving a₀.1) 0
  have reg : Joint 1 f u a₀.2 := by
    apply joint_of_contDiffAt
    exact (hz.sample_reg hf a₀.1).comp (u, a₀.2) (f := fun p => (p.1, a₀.1, p.2))
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))

  have field : Joint 1 g u (f u a₀.2) := by
    change Joint 1 g u (Z.sample a₀.1 a₀.2.1 a₀.2.2 u)
    obtain ⟨hm, he⟩ := hz.sample_flow hf a₀.1
    rw [he]
    exact joint_of_contDiffAt hm.good.reg_rhs
  have var : HasDerivAt (fun t => fderiv ℝ (f t) a₀.2)
      ((fderiv ℝ (g u) (f u a₀.2)).comp (fderiv ℝ (f u) a₀.2)) u := by
    rw [← fderiv_comp _ (field.contDiffAt.differentiableAt (by simp))
      (reg.contDiffAt.differentiableAt (by simp))]
    refine Ode.hasDerivAt_fderiv reg (field.comp reg) ?_
    have c : ContinuousAt (fun p : ℝ × Flight => (p.2.1, p.1, p.2.2)) (u, a₀.2) :=
      (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)).continuousAt
    filter_upwards [c.eventually hf.eventually] with p hp
    exact hz.sample_deriv hp a₀.1
  exact (hz.sample_deriv hf a₀.1).prodMk var

theorem cv_state {f : ℋ (Launch → Phase 3)} {f₀}
    (hf : CvJet 1 f a f₀ a₀) : Cv (state f a) (state f₀ a₀) := by
  exact hf.val.prodMk_nhds (hf.right.fderiv_cv le_rfl)

theorem trajectory_limit {Z : Zoom} (hz : Z.Decodes)
    (hb : Z.Basin a₀.2.1 a₀.2.2) :
    Tendsto (path Z a₀) atBot (𝓝 (destination Z a₀)) :=
  tendsto_of_follows fun _ hu => cv_state (hz.cv hb (cv_const (a := a₀)) hu)

theorem augment_dom {f : ℋ (Phase 3 → Phase 3)} {x : ℋ State} {m : ℋ ℝ}
    (hf : ordinary.Sym 1 f x.1 1 m) (hx : ordinary.Dom x.2 1) :
    ordinary.Dom (augment f x) m := by
  have hc := (hf.drift.d1_one le_rfl).bilinear hx (.compL ℝ _ _ _)
  exact hf.val.prodMk (hc.congr_right (Ev.all (mul_one _)))

/-! ### Diagonal entry and trapping -/

variable {s u : ℋ ℝ}

theorem late {t : ℋ ℝ} {t₀ : ℝ}
    (hu : Follows (u-B) atBot) (ht : Cv (t-B) t₀) :
    Ev (u ≤ t) ∧ Follows (u-t) atBot := by
  have hd : Follows (u-t) atBot :=
    (hu.atBot_add ht.neg).congr (fun _ => by ring)
  exact ⟨(hd.ev (eventually_le_atBot 0)).mono fun h => sub_nonpos.mp h, hd⟩

namespace FollowsWind

variable (h : FollowsWind S T B)
include h

/-- Enter the small-ODE regime via fixed-time convergence,
choosing a diagonal time tending slowly into the past. -/
theorem enter (ha : Cv (offset B a) a₀) (hr : Ready a₀)
    (hb : S.zoom.Basin a₀.2.1 a₀.2.2) (hu : Follows (u-B) atBot) :
    ∃ s : ℋ ℝ, Ev (u ≤ s) ∧ Follows (s-B) atBot ∧
      Cv (path T.zoom a s) (destination S.zoom a₀) := by
  have lim := trajectory_limit h.limiting.decodes hb
  obtain ⟨v, hv, e, d⟩ := Spillover.diagonal lim
    (fun t => path T.zoom a (t+B)) (fun t => u ≤ t+B) (by
      filter_upwards [eventually_lt_atBot a₀.2.1] with t lt
      have cv : Cv (t+B-B) t := by simp only [add_sub_cancel_right]; exact cv_const
      have l : Ev (t+B ≤ a.2.1) :=
        (cv.eventually_lt ha.snd_nhds.fst_nhds lt).mono fun _ hl =>
          ((sub_lt_sub_iff_right _).mp hl).le
      exact ⟨(late hu cv).1, cv_state (h.finite ha cv hr l).right⟩)
  exact ⟨_, e, by simpa only [add_sub_cancel_right] using hv, d⟩

def rate (S : Station c) := 0.4 * αs S.v 0 * S.v.κ

theorem rate_pos : 0 < rate S :=
  mul_pos (mul_pos (by norm_num) (h.limiting.rates.weights 0).1) h.limiting.rates.pos

omit h in
theorem cv_rate {k : ℝ} (hk : 0 < k)
    (ha : Cv (offset B a) a₀) (hu : Follows (u-B) atBot) :
    Cv (Real.exp (k * (u-a.1))) 0 :=
  Real.tendsto_exp_atBot.comp ((late hu ha.fst_nhds).2.const_mul_atBot hk)

/-- Localize to a compact neighborhood of the target; extract a uniform
bound along the augmented trajectory (in fact at any state there). -/
theorem bound {x : State} (hx : x.1.2 0 < 0)
    (ha : Cv (offset B a) a₀) (hs : Follows (s-B) atBot) :
    ∃ w : ℋ (ℝ → ℝ), ∃ C > (0 : ℝ), ∃ R > (0 : ℝ),
      Ev (Weak w ∧ ∀ t ≤ s, ∀ y, dist y x ≤ R →
        ‖augment (rhs (T.zoom.moving a.1) 0 t) y‖ ≤
          C * ((1 + w t) * Real.exp (rate S * (t - a.1)))) := by
  have we : Ev (∃ w, Weak w ∧ HessNear w S T) := by
    evt [h.soft 1 zero_lt_one] with h1
    obtain ⟨w, hw, hn, hm, hh⟩ := h1.hess
    exact ⟨w, ⟨hw, hn, hm⟩, hh⟩
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp we

  have hc : Continuous (fun y : State => y.1.2 0) :=
    (continuous_apply 0).comp continuous_fst.snd
  obtain ⟨R, hR, nb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds hx))
  let p : ℋ (ℝ × State → Prop) := fun z => z.1 ≤ s ∧ dist z.2 x ≤ R
  let f : ℋ (ℝ × State → State) := fun z => augment (rhs (T.zoom.moving a.1) 0 z.1) z.2
  let m : ℋ (ℝ × State → ℝ) := fun z => (1 + w z.1) * Real.exp (rate S * (z.1 - a.1))
  have localEst (z : ℋ (ℝ × State)) (hz : Ev (p z)) : ordinary.Dom (f z) (m z) := by
    have hu : Follows (z.1-B) atBot := tendsto_atBot_mono' _
      (hz.mono fun hz => sub_le_sub hz.1 le_rfl) hs
    obtain ⟨y, hy, cv⟩ := exists_cv_mem (x := z.2) (isCompact_closedBall x R)
      (hz.mono fun hz => hz.2)
    have jet := h.limiting.field_soft h.wind h.soft
      (cv_rate h.limiting.rates.pos ha hu) cv.fst_nhds (nb hy)
      (hw.mono fun hw => ⟨hw.2, hw.1.nonneg⟩)
    simp only [depth_rpow] at jet
    exact augment_dom jet (Cv.dom cv.snd_nhds)
  obtain ⟨C, hC, he⟩ := Gauge.Dom.uniform_ordinary (p := p) (x := f) (a := m) localEst
  refine ⟨w, C, hC, R, hR, ?_⟩
  evt [hw, he]
  refine ⟨hw.1, fun t ht y hy => ?_⟩
  have h0 : 0 ≤ m (t, y) := mul_nonneg
    (add_nonneg zero_le_one (hw.1.nonneg _)) (Real.exp_pos _).le
  simpa only [abs_of_nonneg h0] using he (t, y) ⟨ht, hy⟩

variable (ha : Cv (offset B a) a₀) (hr : Ready a₀)
variable (hb : S.zoom.Basin a₀.2.1 a₀.2.2)
include ha hr hb

theorem trap (hu : Follows (u-B) atBot) :
    Ev (T.zoom.Basin a.2.1 a.2.2) ∧
      Cv (destination T.zoom a) (destination S.zoom a₀) ∧
      Cv (path T.zoom a u) (destination S.zoom a₀) ∧
      ordinary.Dom (T.zoom.view u a - T.zoom.aim a) (Real.exp (rate S * (u-a.1))) := by
  obtain ⟨s, hus, hs, cv⟩ := h.enter ha hr hb hu
  let x := destination S.zoom a₀
  have hx : x.1.2 0 < 0 := hb.label_neg a₀.1
  obtain ⟨w, C, hC, R, hR, bd⟩ := h.bound hx ha hs
  let K := C * Weak.series (rate S)
  have hs0 := cv_rate h.rate_pos ha hs
  have small : Ev (K * Real.exp (rate S * (s-a.1)) + dist (path T.zoom a s) x < R) :=
    ((hs0.const_mul K).add (cv.dist (cv_const (a := x)))).eventually
      (gt_mem_nhds (by simpa [x] using hR))
  have tail : Ev (∃ y, Tendsto (path T.zoom a) atBot (𝓝 y) ∧ ∀ t ≤ s,
      dist (path T.zoom a t) y ≤ K * Real.exp (rate S * (t-a.1))) := by

    evt [h.wind, ready_ev ha hr, (late hs ha.snd_nhds.fst_nhds).1, bd, small]
      with hw hr l bd sm
    exact bd.1.fence h.rate_pos hC
      (fun t ht => path_deriv hw.charted (ready_segment hw hr (ht.trans l)).flows)
      (fun t ht => bd.2 t ht _) sm
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp tail
  have close (v : ℋ ℝ) (hv : Ev (v ≤ s)) :
      ordinary.Dom (path T.zoom a v - y) (Real.exp (rate S * (v-a.1))) := by
    refine ⟨K, ?_⟩
    evt [hy, hv]
    rw [abs_of_pos (Real.exp_pos _), ← dist_eq_norm]
    exact hy.2 _ hv
  have cy : Cv y x := by
    simpa using cv.sub ((close s (Ev.all le_rfl)).cv_zero hs0)
  have yn : Ev (y.1.2 0 < 0) :=
    (Cv.post cy ((continuous_apply 0).comp continuous_fst.snd).continuousAt).ev
      (gt_mem_nhds hx)
  have basin : Ev (T.zoom.Basin a.2.1 a.2.2) := by
    evt [h.wind, ready_ev ha hr, hy, yn] with hw hr hy yn
    exact basin_of_limit (c := a.1) (fun _ ht => (ready_segment hw hr ht).flows)
      hy.1.fst_nhds yn
  have eq : Ev (y = destination T.zoom a) := by
    evt [h.wind, basin, hy] with hw b hy
    exact tendsto_nhds_unique hy.1 (trajectory_limit hw.decodes b)

  refine ⟨basin, cy.congr_ev eq, ?_, ?_⟩
  · simpa using ((close u hus).cv_zero (cv_rate h.rate_pos ha hu)).add cy
  · refine ((close u hus).clm (.fst ..)).congr ?_
    evt [eq]
    rw [eq]
    rfl

end FollowsWind

/-! ### Restoring the reference time -/

/-- Regularity and reference-time covariance near a launch. -/
def Scales (Z : Zoom) (f : Launch → Phase 3) (a : Launch) :=
  CAt 1 f a ∧ f =ᶠ[𝓝 a]
    fun x => dilPhase Z.b (depth Z.b a.1 x.1) (f (a.1, x.2))

variable {Z : Zoom}

theorem scales_aim (hz : Z.Decodes) (hb : Z.Basin a₀.2.1 a₀.2.2) :
    Scales Z Z.aim a₀ := by
  refine ⟨hz.aim _ hb, ?_⟩
  filter_upwards [(continuous_snd.continuousAt (x := a₀)).eventually (hz.nhds hb)]
    with x hx
  exact hx.label_change x.1 a₀.1

theorem scales_view {u : ℝ} (hz : Z.Charted) (hf : Flows Z.g 0 a₀.2.1 u a₀.2.2) :
    Scales Z (Z.view u) a₀ :=
  ⟨(hz.sample_reg hf a₀.1).comp a₀ (f := fun x => (u, x))
    (contDiffAt_const.prodMk contDiffAt_id),
    Eventually.of_forall fun x => Z.sample_change x.1 a₀.1 _ _ u⟩

namespace FollowsWind
variable (h : FollowsWind S T B)
include h

theorem restore (ha : Cv (offset B a) a₀)
    {f : ℋ (Launch → Phase 3)} {f₀ : Launch → Phase 3}
    (hf : Ev (Scales T.zoom f a)) (hf₀ : Scales S.zoom f₀ a₀)
    (cv : Cv (state f a) (state f₀ a₀)) :
    CvJet 1 f a f₀ a₀ := by
  have d : CvJet 1 (fun z => f (a.1, z)) a.2 (fun z => f₀ (a₀.1, z)) a₀.2 := by
    refine jet_one (hf.mono fun hf => ?_) ?_ cv.fst_nhds cv.snd_nhds
    · exact hf.1.comp _ (f := fun z => (a.1, z)) (contDiffAt_const.prodMk contDiffAt_id)
    · exact hf₀.1.comp _ (f := fun z => (a₀.1, z)) (contDiffAt_const.prodMk contDiffAt_id)
  have jet := offset_jet ha
  have de := h.cv_depth (s := fun _ => a.1) (t := Prod.fst)
    (CvJet.const ha.fst_nhds) jet.fst
  have pull := d.preClm (x := a) (x₀ := a₀) (ContinuousLinearMap.snd ..)
  exact (h.cv_dil de (depth_pos ..) pull).congr
    (hf.mono fun hf => hf.2) hf₀.2

end FollowsWind

/-! ### Conclusion for the inner zoom -/

theorem ready_basin (hx : len a₀.2.2.1 < 1) (hb : Z.Basin a₀.2.1 a₀.2.2) : Ready a₀ :=
  ⟨hx, (hb.flows _ le_rfl).start.snd_ne⟩

theorem exists_late (B : ℋ ℝ) : ∃ u : ℋ ℝ, Follows (u-B) atBot := by
  obtain ⟨v, hv, -⟩ := exists_follows (l := (atBot : Filter ℝ))
    (Eventually.of_forall fun _ => True.intro).frequently
  exact ⟨v+B, by simpa using hv⟩

theorem inner (h : FollowsWind S T B) :
    FollowsZoom T.zoom B S.zoom where
  read := h.read
  emit := h.emit
  finite ha hu hx hp _ le := h.finite ha hu ⟨hx, hp⟩ le
  tail_dist ha hu hx hb :=
    ⟨_, h.rate_pos, (h.trap ha (ready_basin hx hb) hb hu).2.2.2⟩
  basin {t p t₀ p₀} ht hp hx hb := by
    obtain ⟨_, hu⟩ := exists_late B
    have ha : Cv (offset B (t, t, p)) (t₀, t₀, p₀) := ht.prodMk_nhds (ht.prodMk_nhds hp)
    exact (h.trap ha (ready_basin hx hb) hb hu).1
  label ha hx hb := by
    obtain ⟨_, hu⟩ := exists_late B
    obtain ⟨b, cv, -⟩ := h.trap ha (ready_basin hx hb) hb hu
    refine h.restore ha ?_ (scales_aim h.limiting.decodes hb) cv
    evt [h.wind, b] with hw b
    exact scales_aim hw.decodes b
  tail ha hu hx hb := by
    obtain ⟨b, -, cv, -⟩ := h.trap ha (ready_basin hx hb) hb hu
    refine h.restore ha ?_ (scales_aim h.limiting.decodes hb) cv
    evt [h.wind, b, (late hu ha.snd_nhds.fst_nhds).1] with hw b le
    exact scales_view hw.charted (b.flows _ le)

/-! ### Wide extension -/

theorem wide_view (hw : S.Winds) {v : ℝ} (hr : Ready a₀) (hv : v ≤ a₀.2.1) :
    Function.uncurry S.wideZoom.view =ᶠ[𝓝 (v, a₀)] Function.uncurry S.zoom.view := by
  have hg : Cyl.Good (↑(4*c.M : ℕ)) S.G := by push_cast; exact hw.opt.good
  have eq : EqOn S.wideZoom.g S.zoom.g (tube 1) :=
    CoreModel.wide_eq hg hw.opt.pos hw.opt.periodic .inner
  have seg := ready_segment hw hr hv
  have tr := seg.flows.eventually_congr (G' := S.wideZoom.g) (μ' := 0) (by
    intro t ht
    refine ⟨eq.symm.eventuallyEq_of_mem ?_, EventuallyEq.rfl⟩
    rw [← mem_interior_iff_mem_nhds, tube_interior]
    have le : t ≤ a₀.2.1 := by rw [uIcc_of_ge hv] at ht; exact ht.2
    rcases le.eq_or_lt with rfl | lt
    · rw [flow_self]
      exact hr.1
    · exact (side hw).ends_inside (by simpa [Side.sign]) (seg.mono ht))
  have cv : ContinuousAt (fun p : ℝ × Launch => (p.2.2.1, p.1, p.2.2.2)) (v, a₀) :=
    (continuous_snd.snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd.snd)).continuousAt
  filter_upwards [cv.eventually tr] with p hp
  exact congrArg (S.zoom.read p.2.1 p.1) hp.2.1.symm

theorem wide_aim (hw : S.Winds) (hr : Ready a₀) (hb : S.zoom.Basin a₀.2.1 a₀.2.2) :
    S.wideZoom.aim =ᶠ[𝓝 a₀] S.zoom.aim := by
  filter_upwards [ready_nhds hr,
    (continuous_snd.continuousAt (x := a₀)).eventually (hw.decodes.nhds hb)] with x rx bx
  exact hw.label_wide rx.1 bx

lemma at_time {f g : ℝ → Launch → Phase 3} {t : ℝ}
    (e : Function.uncurry f =ᶠ[𝓝 (t, a₀)] Function.uncurry g) :
    f t =ᶠ[𝓝 a₀] g t :=
  e.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)

theorem wide (h : FollowsWind S T B) :
    FollowsZoom T.wideZoom B S.wideZoom where
  read := h.read
  emit := h.emit
  finite ha hu hx hp hv le := by
    refine (h.finite ha hu ⟨hx, hp⟩ le).congr ?_ (wide_view h.limiting ⟨hx, hp⟩ hv)
    evt [h.wind, ready_ev ha ⟨hx, hp⟩, le] with hw hr l
    exact wide_view hw hr l
  basin ht hp hx hb := by
    have eb := (inner h).basin ht hp hx ((h.limiting.basin_wide hx).mp hb)
    evt [h.wind, eb, (Cv.post hp.fst_nhds continuous_len.continuousAt).ev
      (gt_mem_nhds hx)] with hw b hx
    exact (hw.basin_wide hx).mpr b
  label ha hx hb := by
    have b := (h.limiting.basin_wide hx).mp hb
    refine ((inner h).label ha hx b).congr ?_ (wide_aim h.limiting (ready_basin hx hb) b)
    have eb := (inner h).basin ha.snd_nhds.fst_nhds ha.snd_nhds.snd_nhds hx b
    evt [h.wind, ready_ev ha (ready_basin hx hb), eb] with hw hr hb
    exact wide_aim hw hr hb
  tail ha hu hx hb := by
    have b := (h.limiting.basin_wide hx).mp hb
    refine ((inner h).tail ha hu hx b).congr ?_ (wide_aim h.limiting (ready_basin hx hb) b)
    evt [h.wind, ready_ev ha (ready_basin hx hb), (late hu ha.snd_nhds.fst_nhds).1] with hw hr l
    exact at_time (wide_view hw hr l)
  tail_dist ha hu hx hb := by
    have b := (h.limiting.basin_wide hx).mp hb
    obtain ⟨_, hc, dom⟩ := (inner h).tail_dist ha hu hx b
    refine ⟨_, hc, dom.congr ?_⟩
    have eb := (inner h).basin ha.snd_nhds.fst_nhds ha.snd_nhds.snd_nhds hx b
    evt [h.wind, ready_ev ha (ready_basin hx hb), (late hu ha.snd_nhds.fst_nhds).1, eb]
      with hw hr l hb
    exact congrArg₂ _ (wide_view hw hr l).self_of_nhds.symm (wide_aim hw hr hb).self_of_nhds.symm

end WindCompare

-- end internal

public section

namespace Station.Winds
open Wedge.Zoom

variable {c : Source.Config} {S : Station c} {T : ℋ (Station c)}
variable (h : S.Winds) (ht : Ev T.Winds)
variable (hs : ∀ ε > 0, Ev (soft ε S T)) (n : ℋ ℤ)
include h ht hs

theorem follows :
    FollowsZoom T.zoom ((n : ℤ) * S.L) S.zoom := /-impl-/
  WindCompare.inner ⟨h, ht, hs, n, rfl⟩

theorem follows_wide :
    FollowsZoom T.wideZoom ((n : ℤ) * S.L) S.wideZoom := /-impl-/
  WindCompare.wide ⟨h, ht, hs, n, rfl⟩

end Station.Winds
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
