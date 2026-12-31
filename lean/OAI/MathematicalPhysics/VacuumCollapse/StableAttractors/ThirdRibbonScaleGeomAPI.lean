module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom.Input
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonPrederiv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily

-- end internal

/-!
# From scaled geometry to ribbon geometry

Main results Ready.geo, damping, bounds, approx (at end).

* Compactness and uniform regularity for the algebraic frame constructions
* Integrable Hamilton coefficients and ray bounds
* Axial scalar damping
* High coefficient estimates (reserves)
* Improved estimates on the incoming section

Every record in the test region has an *ideal* limit; in particular
the frame recipe works uniformly regularly, and the rescaled transverse
form has a positive lower bound.

Our low-order arguments get the genuinely compact bounds needed for the
axis ODEs. The reserves pay a tiny power fee; it fits in all high-order
estimates, but could not be paid in ODE exponents.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

namespace Ribbon.ScaleGeom
open scoped Dominance
open ER

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)} {x : ℋ (X 4)}

-- begin internal

section
open scoped ER.PolyRel.Tactic
open Filter Topology Mat
open scoped Accelerate

local notation "s" => (T.s)

section Low
local notation "b" => (g p)
local notation "Z" => (record s b x)

/-! ## Local regularity -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Reserve.cont {k} {a} {f : ℋ (P → X 4 → F)} (h : Reserve T p x k f a) :
    Ev (ContinuousAt (fun z : P × X 4 => f z.1 z.2) (p, x)) :=
  ((h [] (Nat.zero_le _)).uc 1 le_top).mono (fun h => h.continuousAt)
end

lemma Point.emb_cont (h : Point T p g x) :
    Ev (Tendsto (fun z : P × X 4 => (z.1, (g z.1).emb z.2))
      (𝓝 (p, x)) (𝓝 (p, (b).emb x))) := by
  evt [h.emb 1 le_top] with he
  exact continuousAt_fst.prodMk_nhds he.continuousAt

lemma Point.patch (h : Point T p g x) :
    Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x), Patch s (g z.1) z.2) := by
  evt [h.emb 3 le_top, h.back 3 le_top, h.metric.uc 2 le_top,
    h.regular, h.leftInv, h.rightInv, h.frame, h.emb_cont] with he hb hm hr hl hi hf he'
  filter_upwards [he.eventually (by decide),
    he'.eventually (hb.eventually (by decide)),
    he'.eventually (hm.eventually (by decide)),
    he'.eventually hr.eventually_nhds,
    hl.eventually_nhds, he'.eventually hi.eventually_nhds, hf.eventually_nhds]
    with z he hb hm hr hl hi hf
  have cf (u : X 4) : ContinuousAt (fun v => (z.1, v)) u := by fun_prop
  exact
    { emb := CAt.right he
      back := CAt.right hb
      metric := CAt.right hm
      oriented := ((cf _).eventually hr).mono (fun _ h => h.1)
      left := (cf _).eventually hl
      right := (cf _).eventually hi
      frame := (cf _).eventually hf }

lemma Point.record_cont (h : Point T p g x) :
    Ev (ContinuousAt (fun z : P × X 4 => record s (g z.1) z.2) (p, x)) := by
  evt [(h.metric.high [] (Nat.zero_le _)).cont, h.h_high.cont, h.v_high.cont] with g' h' v'
  exact g'.prodMk (v'.prodMk (h'.prodMk
    ((smooth_weight s 0.5 x 1).continuousAt.comp (x := (p, x)) (f := Prod.snd) continuousAt_snd)))

lemma Point.real_patch (h : Point T p g x) : Ev (Patch s b x) :=
  h.patch.mono (fun h => h.self_of_nhds)

/-! ## Axis comparison -/

private lemma segment_in (h : T.Valid) (hx : T.In x) {y : ℋ (X 4)}
    (hy : Ev (y ∈ segment ℝ (axisPt (axisKey x)) x)) : T.In y := by
  have ha := h.axis_in hx
  obtain ⟨hx, n, hn⟩ := hx
  have hz : Ev (y ∈ (s).Box (T.hi - (s).width / (↑n+1))) := by
    evt [ha.1, hx, hn, hy] with ha hx hn hy
    exact ((s).box_convex _).segment_subset ⟨ha, hn⟩ ⟨hx, hn⟩ hy
  exact ⟨hz.mono And.left, n, hz.mono And.right⟩

private lemma segment_size (hx : T.In x) :
    Ev (‖x - axisPt (axisKey x)‖ ≤ (s).width) := by
  evt [hx.1] with hx
  have h := (norm_nonneg _).trans hx.2
  refine (pi_norm_le_iff_of_nonneg h).2 fun i => ?_
  change ‖x i - ixt (x 0) 0 (x 3) i‖ ≤ _
  cases i using tx_cases <;> simp only [ixt_zero, ixt_tx, ixt_last, Pi.zero_apply, sub_self,
    norm_zero, h, sub_zero]
  rename_i i
  exact (norm_le_pi_norm (xx x) i).trans hx.2

lemma Ready.cv_axis_sub (h : Ready T p g) (hx : T.In x) :
    Cv (hOf s b x - hOf s b (axisPt (axisKey x))) 0 := by
  have hg : T.K.g.Dom (hOf s b x - hOf s b (axisPt (axisKey x)))
      (fee s * ‖x - axisPt (axisKey x)‖) := by
    apply Gauge.dom_segment (f := hOf s b)
    intro y hy
    have point := h.point y (segment_in h.valid hx hy)
    refine ⟨point.real_patch.mono (fun h => h.smooth_H.differentiableAt (by decide)), fun i => ?_⟩
    have := (point.h_high [i] (by simp)).val
    simp only [List.length_singleton, pow_one, one_mul] at this; exact this
  have hd := segment_size hx
  unfold fee at hg
  unfold Span.width at hd
  rw [cv_zero_iff]
  dominance only [hg, hd, h.valid.sep]

/-! ## Weights -/

lemma rate_tx (v : T.Valid) (i : Fin 2) :
    Ev (rate s (tx i) ∈ Set.Icc 0.4 0.5) := by
  evt [v.good.α_mem] with h
  rw [rate, ixt_tx]
  obtain ⟨ha, hb⟩ := h i
  constructor <;> linarith only [ha, hb]

lemma rate_mem (v : T.Valid) (i : Fin 4) :
    Ev (0 ≤ rate s i ∧ rate s i ≤ 0.5) := by
  cases i using tx_cases with
  | tx i =>
    evt [rate_tx v i] with h
    exact ⟨le_trans (by norm_num) h.1, h.2⟩
  | _ => exact Ev.all (by intro; change 0 ≤ (0 : ℝ) ∧ 0 ≤ (0.5 : ℝ); norm_num)

lemma rate_bound (v : T.Valid) (i : Fin 4) : ordinary.Dom (rate s i) 1 := by
  dominance only [(rate_mem v i).mono And.left, (rate_mem v i).mono And.right]

lemma exp_bound {a : ℋ ℝ} (ha : ordinary.Dom a 1) : ordinary.Dom (Real.exp a) 1 := by
  obtain ⟨_, h⟩ := ha.exists_cv
  exact (h.post Real.continuous_exp.continuousAt).dom

namespace Ready
variable (h : Ready T p g) (hx : T.In x)
include h hx

lemma weight_bound {a : ℋ ℝ} (ha : Ev (0 ≤ a)) (hb : ordinary.Dom a 1) :
    ordinary.Dom (weight s a x) 1 := by
  obtain ⟨t, ht⟩ := h.future
  have ci : ordinary.Dom (a * (s).κ * t) 1 := by
    dominance only [hb, h.valid.good.κ_bound]
  have he : Ev (0 < weight s a x ∧ weight s a x ≤ Real.exp (a * (s).κ * t)) := by
    evt [ht, h.valid.le_hi hx.2, h.valid.κ_pos, ha] with ht hx hk ha
    rw [weight_exp]
    exact ⟨Real.exp_pos _, Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hx.trans ht) (by positivity))⟩
  dominance only [he.mono And.left, he.mono And.right, exp_bound ci]

lemma depth_bound : ordinary.Dom (depth s x) 1 := by
  have := h.weight_bound hx (a := 1) (by evt []; norm_num) (by dominance only)
  simpa only [weight, Real.rpow_one] using this

lemma r_bound : ordinary.Dom (Z).r 1 :=
  h.weight_bound hx (a := 0.5) (by evt []; norm_num) (by dominance only)

lemma par_bound (i) : ordinary.Dom ((s).par x i) 1 := by
  have := h.weight_bound hx ((rate_mem h.valid i).mono And.left) (rate_bound h.valid i)
  simpa only [← par_eq] using this

lemma par_tx (i) : ordinary.Dom ((s).par x (tx i)) (depth s x ^ (0.4 : ℝ)) := by
  have hg : ordinary.Dom (rate s (tx i) - 0.4) 1 :=
    (rate_bound h.valid _).sub (by dominance only)
  have hc := h.weight_bound hx ((rate_tx h.valid i).mono (fun h => sub_nonneg.mpr h.1)) hg
  have e : Ev ((s).par x (tx i) = weight s (rate s (tx i) - 0.4) x * depth s x ^ (0.4 : ℝ)) := by
    evt []
    rw [weight, ← Real.rpow_add (depth_pos s x), sub_add_cancel]
    exact congrFun (par_eq _ _) _
  dominance! only [hc, e]
end Ready

/-! ## Ideal limit -/

lemma limit_ne {a : ℋ ℝ} {c} (h : Cv a c) (hl : ordinary.Dom (1 : ℋ ℝ) a) : c ≠ 0 :=
  fun e => one_ne_zero (tendsto_nhds_unique cv_const (hl.cv_zero (e ▸ h)))

lemma cv_entry {d} {y : ℋ (Mat d)} {m} (h : Cv y m) (i j) : Cv (y i j) (m i j) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j

lemma cv_equal {a c : ℋ ℝ} {u v} (h : Cv a u) (k : Cv c v) (e : Ev (a = c)) : u = v :=
  tendsto_nhds_unique_of_eventuallyEq h k e

lemma cv_lorentz {y : ℋ (Mat 4)} {m} (h : Cv y m)
    (hd : ordinary.Dom (1 : ℋ ℝ) y.det) (hl : Ev (IsLorentz y)) : IsLorentz m :=
  isLorentz_of_tendsto h (limit_ne (h.post continuous_det.continuousAt) hd) hl

lemma Ready.aligned (h : Ready T p g) {u : ℋ (ℝ × ℝ)} (hu : T.In (axisPt u)) :
    Ev (Aligned (hOf s b) (axisPt u)) := by
  obtain ⟨_, _, ha⟩ := h.axis
  exact (ha u hu).aligned.mono (fun h => h.self_of_nhds)

/-- Standard part is axially aligned even at off-axis points: use
`cv_axis_sub` (transverse diameter beats the single derivative loss). -/
lemma Ready.ideal (h : Ready T p g) (hx : T.In x) {z : Record} (c : Cv Z z) : z.Ideal := by
  have hp := h.point x hx
  have he := hp.real_patch
  have cH := c.post z.smooth_H.continuousAt
  have lh := cv_lorentz cH hp.h_det (he.mono (fun h => h.lorentz))
  have lg := cv_lorentz (c.post z.smooth_G.continuousAt) hp.g_det
    (he.mono (fun h => h.orientation.lorentz))
  have ax : Cv (hOf s b (axisPt (axisKey x))) z.H := by
    apply cH.congr_dist
    simpa only [dist_eq_norm, norm_zero] using! (h.cv_axis_sub hx).norm
  have ah := h.aligned (h.valid.axis_in hx)
  exact {
    host := lg.isMetric
    metric := lh.isMetric
    lorentz := lh
    adapted := {
      toIsMetric := lh.isMetric
      tt := cv_equal (cv_entry ax 3 3) cv_const (ah.mono Aligned.tt)
      tA i := cv_equal (cv_entry ax 3 (tx i)) cv_const (ah.mono (fun a => a.tA i))
    }
    nonzero := norm_ne_zero_iff.mp
      (limit_ne (c.post (z.smooth_col 3).continuousAt.norm) hp.v_time)
    pull i j := cv_equal
      (c.post (z.smooth_G.bil (z.smooth_col i) (z.smooth_col j)).continuousAt)
      (((c.post (z.smooth_ρ i).continuousAt).mul
        (c.post (z.smooth_ρ j).continuousAt)).mul (cv_entry cH i j))
      (he.mono (fun h => h.clean.pull i j))
  }

/-- A station on the tube, together with its ideal limit (`Station.ideal`).
We check low-order estimates at each station, then high-order estimates
using the same compact limit data in smooth operations on fields. -/
structure Station (T : Test ι) (p : ℋ P) (g : ℋ (P → Tube)) (x : ℋ (X 4))
    extends Point T p g x where
  ready : Ready T p g
  loc : T.In x
  z : Record
  cv : Cv (record T.s (g p) x) z

def Ready.station (h : Ready T p g) (hx : T.In x) : Station T p g x := by
  have a := h.point x hx
  have hd : ordinary.Dom Z 1 :=
    a.metric.low.val.prodMk (a.v_compact.prodMk (a.h_compact.prodMk (h.r_bound hx)))
  exact ⟨a, h, hx, hd.exists_cv.choose, hd.exists_cv.choose_spec⟩

namespace Station
variable (h : Station T p g x)
include h

lemma ideal : h.z.Ideal := h.ready.ideal h.loc h.cv

lemma cvH : Cv (Z).H h.z.H := h.cv.post h.z.smooth_H.continuousAt

lemma cvG : Cv (Z).G h.z.G := h.cv.post h.z.smooth_G.continuousAt

lemma cvF : Cv (Z).F h.z.F := h.cv.post h.ideal.smooth_F.continuousAt

lemma cvD : Cv (Z).D h.z.D := h.cv.post h.ideal.smooth_D.continuousAt

lemma cvK : Cv (Z).K h.z.K := h.cv.post h.ideal.smooth_K.continuousAt

lemma cvI : Cv (Z).H.inv h.z.H.inv :=
  h.cvH.post (Mat.continuousAt_inv h.ideal.metric.det)

/-- Hence the frame recipe works exactly — regular in the sense of Record.Regular
and giving a nonvanishing transverse-to-phase coefficient. -/
lemma regularity :
    Ev (∀ᶠ y : P × X 4 in 𝓝 (p, x), (record s (g y.1) y.2).Regular ∧
      (record s (g y.1) y.2).D 0 0 ≠ 0) := by
  have cd : ContinuousAt (fun y : Record => y.D 0 0) h.z :=
    (h.ideal.smooth_D.entry 0 0).continuousAt
  have ev := h.ideal.eventually_regular.and (cd.eventually_ne h.ideal.D_ne)
  evt [h.cv.ev ev.eventually_nhds, h.record_cont, h.patch] with he hc hp
  filter_upwards [hc.eventually he, hp] with y hy hp
  exact ⟨hy.1 hp.clean, hy.2⟩

lemma point : Ev (∀ᶠ y : P × X 4 in 𝓝 (p, x), Tube.PointOK s (g y.1) y.2) := by
  evt [h.patch, h.regularity, h.regular, h.emb_cont] with hp hr ha hc
  filter_upwards [hp, hr, hc.eventually ha] with y hp hr ha
  exact hp.point_ok hr.1 hr.2 ha.2

lemma symm : Ev (∀ᶠ y : P × X 4 in 𝓝 (p, x), ((g y.1).A s y.2).Symm) := by
  evt [h.patch] with hp
  filter_upwards [hp] with y hp
  rw [hp.principal]
  exact hp.pulled_lorentz.inv.symm.smul _

lemma par (i) : ordinary.Dom ((s).par x i) 1 := h.ready.par_bound h.loc i

lemma frm_cv : Cv ((b).frm x) h.z.F :=
  h.cvF.congr_ev (h.real_patch.mono (fun h => h.F.symm))

lemma frm_inv : ordinary.Dom ((b).frm x).inv 1 :=
  (h.frm_cv.post (Mat.continuousAt_inv h.ideal.regular.det)).dom

lemma A_val (i j) : ordinary.Dom ((b).A s x i j) ((s).par x i * (s).par x j) := by
  dominance only [(cv_entry h.cvI i j).dom, h.real_patch.mono (fun h => h.A i j)]

lemma A : ordinary.Dom ((b).A s x) 1 :=
  .pi fun i => .pi fun j => by dominance only [h.A_val i j, h.par i, h.par j]

lemma A_cv : Cv ((b).A s x 3 0) (h.z.H.inv 3 0) := by
  refine (cv_entry h.cvI 3 0).congr_ev ?_
  evt [h.real_patch] with hp
  rw [hp.A]; change _ = (1 : ℝ) * 1 * _; rw [one_mul, one_mul]

lemma A_lo : ordinary.Dom (1 : ℋ ℝ) ((b).A s x 3 0) :=
  h.A_cv.lower_dom h.ideal.adapted.inv_tu_ne

lemma dj_row (i) : ordinary.Dom ((b).dj s x i) 1 := by
  have k := h.cvK.post (continuous_apply i).continuousAt
  dominance only [h.real_patch.mono (fun h => h.dj i), k.dom, h.par i]

lemma dj : ordinary.Dom ((b).dj s x) 1 := .pi h.dj_row

lemma djFrame : ordinary.Dom ((b).djFrame s x) 1 := .pi fun i => .pi fun j => by
  dominance only [(cv_entry h.cvD i j).dom, h.real_patch.mono (fun h => h.djFrame i j), h.par i]

lemma djFrame_lo : ordinary.Dom (1 : ℋ ℝ) ((b).djFrame s x 0 0) := by
  apply Cv.lower_dom _ h.ideal.D_ne
  refine (cv_entry h.cvD 0 0).congr_ev ?_
  evt [h.real_patch] with hp
  rw [hp.djFrame]; exact (one_mul _).symm

lemma elliptic_limit : (block h.z.H.inv).PosDef := h.ideal.adapted.inv_pos h.ideal.lorentz

lemma elliptic (v : ℋ (X 2)) :
    ordinary.Dom (‖v‖ ^ 2) (Test.ellipticForm s x ((b).A s x) v) := by
  obtain ⟨c, hc, e⟩ := h.elliptic_limit.eventually_bound
  have cts : Continuous block :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (tx j)).comp (continuous_apply (tx i))
  have hf : Ev (c * ‖v‖ ^ 2 ≤ Test.ellipticForm s x ((b).A s x) v) := by
    evt [(h.cvI.post cts.continuousAt).ev e, h.real_patch] with he hp
    rw [hp.elliptic]; exact he _
  dominance only [hc, hf]

lemma diagonal_lo (i) : ordinary.Dom (1 : ℋ ℝ) ((Z).H.inv (tx i) (tx i)) :=
  (cv_entry h.cvI _ _).lower_dom (by
    change block h.z.H.inv i i ≠ 0
    rw [← bil_axis_axis (block h.z.H.inv)]
    exact (h.elliptic_limit.pos _ (Pi.single_ne_zero_iff.mpr one_ne_zero)).ne')

lemma inv : ordinary.Dom ((b).inv x) 1 :=
  (h.cvG.post (Mat.continuousAt_inv h.ideal.host.det)).dom.clm packCLM

lemma settings_bound : ordinary.Dom ((b).base.a ((b).emb x)) 1 := h.settings.low.val
end Station

def zPair (d : Aux ℝ × X 4) := Raw.z d.1 ⬝ᵥ d.2
lemma zPair_smooth (d) : CAt 1 zPair d := by unfold zPair dotProduct; polysmooth

lemma zTrace_eq (sp : Span) (t : Tube) : zTrace t = fun u =>
    zPair (t.base.a (t.emb (axisPt u)), (vOf sp t (axisPt u)).tp 3) := by
  funext u
  rw [vOf_t]
  rfl

lemma Reserve.one {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k} {a} {f : ℋ (P → X 4 → F)} (h : Reserve T p x k f a) :
    Ev (CAt 1 (f p) x) := by
  evt [(h [] (Nat.zero_le _)).uc 1 le_top] with hf
  exact CAt.right hf

namespace Ready
variable {u : ℋ (ℝ × ℝ)} (h : Ready T p g) (hu : T.In (axisPt u))
include h hu

lemma zBound : ordinary.Dom (zTrace b u) 1 := by
  let a := h.station hu
  obtain ⟨d, e⟩ := (a.settings_bound.prodMk
    (a.cv.post (a.z.smooth_col 3).continuousAt).dom).exists_cv
  have ez := e.post (zPair_smooth d).continuousAt
  refine (ez.congr_ev (y := zTrace b u) ?_).dom
  evt []
  exact (congrFun (zTrace_eq s b) u).symm

lemma zSmooth : Ev (CAt 1 (zTrace b) u) := by
  let a := h.station hu
  evt [(a.settings.high [] (Nat.zero_le _)).one, a.v_high.one] with ha hv
  rw [zTrace_eq s]
  exact (zPair_smooth _).comp _
    ((ha.prodMk (contDiffAt_pi.mp hv.tp 3)).comp u contDiff_axisPt.contDiffAt)

lemma axis_germ : Ev (∀ᶠ y : P × (ℝ × ℝ) in 𝓝 (p, u),
    OnAxis s (g y.1) (axisPt y.2) ∧ (record s (g y.1) (axisPt y.2)).Regular) := by
  let a := h.station hu
  obtain ⟨_, _, ha⟩ := h.axis
  evt [(ha u hu).aligned, a.patch, a.regularity] with ha hp hr
  have c : ContinuousAt (fun y : P × (ℝ × ℝ) => (y.1, axisPt y.2)) (p, u) :=
    continuousAt_fst.prodMk
      ((axisPt_continuous.comp continuous_snd).continuousAt)
  filter_upwards [ha, c.eventually hp, c.eventually hr] with y ha hp hr
  exact ⟨⟨hp, ha⟩, hr.1⟩

lemma axis_plain : Ev (∀ᶠ y in 𝓝 u, OnAxis s b (axisPt y)) := by
  evt [h.axis_germ hu] with ha
  have c : ContinuousAt (fun y => (p, y)) u := continuousAt_const.prodMk continuousAt_id
  exact (c.eventually ha).mono (fun _ h => h.1)

lemma center : Ev (∀ᶠ y : P × (ℝ × ℝ) in 𝓝 (p, u), Tube.CenterOK s (g y.1) y.2) :=
  (h.axis_germ hu).mono (fun h => h.mono (fun _ hy => hy.1.center hy.2))

lemma phase : Ev (∀ᶠ y : P × (ℝ × ℝ) in 𝓝 (p, u),
    Test.PhaseAligned ((g y.1).A s) y.2) :=
  (h.axis_germ hu).mono (fun h => h.mono (fun _ hy => hy.1.phase))

end Ready

/-! ## Hamilton matrix: regularity -/

lemma ham_reg {u : ℝ × ℝ} {a : X 4 → Mat 4} (ha : CAt 2 a (axisPt u))
    (hn : a (axisPt u) 3 0 ≠ 0) : CAt 0 (Quad.mkOf a).ham u := by
  let q := Quad.mkOf a
  have ax : CAt 0 axisPt u := contDiff_axisPt.contDiffAt
  have hc := CAt.mat_iff.mp ha
  have base (i j) : CAt 0 (fun v => a (axisPt v) i j) u :=
    ((hc i j).of_le (by decide)).comp u ax
  have m : CAt 0 q.M u := CAt.mat_iff.mpr fun i j => (base _ _).div (base 3 0) hn
  have l : CAt 0 q.L u := CAt.mat_iff.mpr fun i j =>
    (((hc (tx i) 0).pd (tx j) (by decide)).comp u ax).div (base 3 0) hn
  have n : CAt 0 q.N u := CAt.mat_iff.mpr fun i j =>
    ((((hc 0 0).pd (l := 1) (tx j) (by decide)).pd (tx i) (by decide)).comp u ax).div
      ((contDiffAt_const (c := (2 : ℝ))).mul (base 3 0)) (mul_ne_zero (by norm_num) hn)
  exact CAt.clm (l.prodMk (m.prodMk n)) Quad.hamL

/-! ## Hamilton matrix: decay -/

/-- A station on axis with payoff on two low transverse derivatives. -/
structure Center (T : Test ι) (p : ℋ P) (g : ℋ (P → Tube)) (c : ℝ) (u : ℋ (ℝ × ℝ))
    extends Station T p g (axisPt u) where
  axis : Axis T p g c u
  pos : 0 < c

variable {c : ℝ} {u : ℋ (ℝ × ℝ)}
local notation "ax" => (axisPt u)
local notation "d" => (T.s.d (Prod.snd u))
local notation "H₀" => (hOf s b)
local notation "Q" => (Quad.mkOf (Tube.A b s))

private lemma mul_left_bound {a e m : ℋ ℝ} (ha : ordinary.Dom a 1) (he : ordinary.Dom e m) :
    ordinary.Dom (a * e) m := by
  simpa only [one_mul] using ha.mul_real he

namespace Center
variable (h : Center T p g c u)
include h

lemma on_axis : Ev (OnAxis s b ax) :=
  (h.ready.axis_plain h.loc).mono (fun h => h.self_of_nhds)

lemma pref : ordinary.Dom (-(H₀ ax 3 0)⁻¹) 1 :=
  ((cv_entry h.cvH 3 0).post (continuousAt_inv₀ h.ideal.adapted.tu_ne)).dom.neg

lemma invH (i j) : ordinary.Dom ((H₀ ax).inv i j) 1 := (cv_entry h.cvI i j).dom

lemma first (i j) : ordinary.Dom
    (pd (tx j) (fun y => (H₀ y).inv (tx i) 0) ax) (d ^ c) := by
  refine Gauge.Dom.congr ?_ (h.on_axis.mono
    (fun h => ((h.row (tx i) (tx_ne_last i)).first j).symm))
  refine mul_left_bound h.pref (.sum _ (fun k _ => ?_))
  dominance! only [h.axis.d_tA j k, h.invH (tx k) (tx i)]

lemma d_bound : ordinary.Dom d 1 := h.ready.depth_bound h.loc

lemma d_pos : Ev (0 < d) := (h.ready.valid.d_size h.loc.2).1

lemma second (i j) : ordinary.Dom
    (pd (tx i) (pd (tx j) (fun y => (b).A s y 0 0)) ax) (d ^ c) := by
  refine Gauge.Dom.congr ?_ (h.on_axis.mono (fun h =>
    ((pds_congr [tx i, tx j] h.A_uu).trans
      ((h.row 0 (by decide)).second h.block.inv_Au i j)).symm))
  refine mul_left_bound h.pref (.add (.sum _ (fun k _ => ?_)) ?_)
  · dominance! only [h.axis.d_tA i k, h.axis.d_tA j k, h.first k i, h.first k j,
      h.d_bound, h.d_pos, h.pos]
  · dominance! only [h.axis.dd_tt i j, h.invH 3 0]

lemma N : ordinary.Dom ((Q).N u) (d ^ min c 0.4) := .pi fun i => .pi fun j => by
  dsimp only [Quad.mkOf]
  dominance! only [h.second i j, h.A_lo, h.d_bound, h.d_pos, min_le_left c 0.4]

lemma L : ordinary.Dom ((Q).L u) (d ^ min c 0.4) := .pi fun i => .pi fun j => by
  dsimp only [Quad.mkOf]
  dominance! only [h.on_axis.mono (fun h => h.d_AAu i j), h.par (tx i), h.first i j,
    h.A_lo, h.d_bound, h.d_pos, min_le_left c 0.4]

lemma M : ordinary.Dom ((Q).M u) (d ^ min c 0.4) := .pi fun i => .pi fun j => by
  dsimp only [Quad.mkOf]
  have dm : ordinary.Dom ((s).par ax (tx i)) (d ^ (0.4 : ℝ)) := h.ready.par_tx h.loc i
  dominance! only [h.A_val (tx i) (tx j), h.par (tx j), dm, h.A_lo,
    h.d_bound, h.d_pos, min_le_right c 0.4]

lemma ham : ordinary.Dom ((Q).ham u) (d ^ min c 0.4) :=
  (h.L.prodMk (h.M.prodMk h.N)).clm Quad.hamL
end Center

lemma Station.M_lo (h : Station T p g ax) (i) :
    ordinary.Dom ((s).ti u.2 i ^ 2) ((Q).M u i i) := by
  have eq : Ev ((s).par ax (tx i) = (s).ti u.2 i) := by evt []; exact ixt_tx ..
  dsimp only [Quad.mkOf]
  dominance! only [eq, h.real_patch.mono (fun h => h.A (tx i) (tx i)),
    h.diagonal_lo i, h.A_cv.dom, h.A_lo]

/-- The Hamilton matrix is integrable along axis: we have power decay in d. -/
lemma Ready.ham_decay (h : Ready T p g) : ∃ c' : ℝ, 0 < c' ∧
    ∀ u' : ℋ (ℝ × ℝ), T.In (axisPt u') →
      ordinary.Dom ((Q).ham u') (T.s.d u'.2 ^ c') := by
  obtain ⟨c', hc, e⟩ := h.axis
  refine ⟨min c' 0.4, lt_min hc (by norm_num), fun u' hu => ?_⟩
  exact Center.ham ⟨h.station hu, e u' hu, hc⟩

/-! ## Integrable bounds -/

open Set MeasureTheory

variable {v r t w : ℋ ℝ}

lemma between (h : T.Valid) (hr : T.In (axisPt (v, r))) (ht : T.In (axisPt (v, t)))
    (hw : Ev (w ∈ uIcc r t)) : T.In (axisPt (v, w)) :=
  h.axisPt_in hr.label (InTime.seg (r := r) (t := t) hr.2 ht.2 hw)

lemma Ready.integral (h : Ready T p g)
    (hr : T.In (axisPt (v, r))) (ht : T.In (axisPt (v, t)))
    {f : ℋ (ℝ → ℝ)} (hc : 0 < c)
    (hd : ∀ y : ℋ ℝ, T.In (axisPt (v, y)) → ordinary.Dom (f y) ((s).d y ^ c)) :
    ordinary.Dom (∫ y in r..t, f y) 1 := by
  obtain ⟨m, hm, he⟩ := Gauge.Dom.uniform (x := f) (a := fun y => (s).d y ^ c)
    (p := fun y => y ∈ uIcc r t) (fun y hy => hd y (between h.valid hr ht hy))
  have key : Ev (‖∫ y in r..t, f y‖ ≤
      |m * ((c * (s).κ)⁻¹ * ((s).d t ^ c - (s).d r ^ c))|) := by
    evt [he, h.valid.κ_pos] with he hk
    have pow (y) : (s).d y ^ c = Real.exp (c * (s).κ * y) :=
      congrFun (weight_exp s c) (axisPt (v, y))
    have eval : (∫ y in r..t, m * Real.exp (c * (s).κ * y)) =
        m * ((c * (s).κ)⁻¹ * ((s).d t ^ c - (s).d r ^ c)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.exp (mul_pos hc hk).ne',
        integral_exp, smul_eq_mul, pow, pow]
    rw [← eval]
    apply intervalIntegral.norm_integral_le_abs_of_norm_le _
      (Continuous.intervalIntegrable (by fun_prop) ..)
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    simpa only [pow, abs_of_pos (Real.exp_pos _)]
      using! he.2 y (uIoc_subset_uIcc hy)
  have bound {y : ℋ ℝ} (hy : T.In (axisPt (v, y))) : ordinary.Dom ((s).d y ^ c) 1 :=
    h.weight_bound hy (a := c) (Ev.all hc.le) (by dominance only)
  obtain ⟨k, hk, hl⟩ := h.valid.good.κ_lower
  dominance only [bound ht, bound hr, key, hm, hc, hk, hl]

namespace Ready

lemma ray (h : Ready T p g) : T.RayBound Q := by
  intro v r t hr ht
  have hc : Ev (Ode.Coeff (fun y => (Q).ham (v, y)) r t) := by
    unfold Ode.Coeff
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
    evt [h.axis_plain (between h.valid hr ht hy)] with ha
    have h0 := ha.self_of_nhds
    exact CAt.right (ham_reg h0.smooth_A h0.A_tu_ne)
  obtain ⟨k, hk, hd⟩ := h.ham_decay
  have hi : ordinary.Dom (∫ y in uIcc r t, ‖(Q).ham (v, y)‖) 1 := by
    refine (h.integral (f := fun y => ‖(Q).ham (v, y)‖) hr ht hk
      (fun y hy => (hd _ hy).norm)).mono_left ?_
    evt []
    rw [uIcc, integral_Icc_eq_integral_Ioc, ← uIoc,
      intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  have he := hc.mono Ode.Coeff.norm_le_exp
  exact Gauge.Dom.trans (.of_le (he.mono (fun e => e.trans (le_abs_self _))))
    (exp_bound hi).of_ordinary

end Ready

/-! ## Scalar damping -/

def error (b' : Tube) (v' t' : ℝ) := zTrace b' (v', t') + 1

def correction (sp : Span) (b' : Tube) (u' : ℝ × ℝ) :=
  ∫ y in sp.lo..u'.2, error b' u'.1 y

/-- Scalar integrating factor. The divergence identity gives the required
ODE. Compact estimates on the density and integrability of the error
give growth control through the long interval. -/
def gauge (sp : Span) (b' : Tube) (u' : ℝ × ℝ) :=
  Real.exp (Real.log (flux sp b' 3 (axisPt u')) / 2 - u'.2 + correction sp b' u')

namespace Ready
variable (h : Ready T p g) (hu : T.In (axisPt u))
include h hu

lemma axis_lo : T.In (axisPt (u.1, (s).lo)) :=
  h.valid.axisPt_in hu.label h.valid.lo

lemma error_reg : Ev (CAt 1 (error b u.1) u.2) := by
  evt [h.zSmooth hu] with hz
  exact (CAt.right hz).add contDiffAt_const

lemma correction_deriv : Ev (HasDerivAt (fun y => correction s b (u.1, y))
    (error b u.1 u.2) u.2) := by
  have hc : Ev (∀ y ∈ uIcc (s).lo u.2, CAt 1 (error b u.1) y) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
      h.error_reg (between h.valid (h.axis_lo hu) (t := u.2) hu hy)
  exact hc.mono fun h => integral_hasDerivAt h

lemma scalar : Ev (0 < gauge s b u ∧ HasDerivAt (fun y => gauge s b (u.1, y))
    (gauge s b u * ((b).focus s u - ((Q).L u).tr / 2)) u.2) := by
  evt [h.axis_plain hu, h.correction_deriv hu] with ha hd
  refine ⟨Real.exp_pos _, ?_⟩
  unfold gauge
  have hn := ha.self_of_nhds.flux_ne
  convert! (((((focusing ha).log hn).div_const 2).sub (hasDerivAt_id' u.2)).add hd).exp using 1
  congr 1
  dsimp [error]
  field_simp
  ring

variable {N : ℋ (X 4 → Norms)} {t₀ : ℝ} (hd : Damps T (g p) N t₀)
include hd

lemma error_bound : ordinary.Dom (error b u.1 u.2) d := by
  by_cases he : Ev (u.2 ≤ t₀)
  · apply Gauge.Dom.of_le
    evt [hd.z_t u hu he] with hz
    change zTrace b u = -1 at hz
    rw [error, hz, neg_add_cancel, norm_zero]
    exact abs_nonneg _
  · obtain ⟨l, hk⟩ := h.future
    have mem : Ev (u.2 ∈ Icc t₀ l) := by
      have hh := h.valid.le_hi (t := u.2) hu.2
      evt [hk, hh, Ev.not_iff.mpr he] with hk hh he
      exact ⟨le_of_not_ge he, hh.trans hk⟩
    obtain ⟨a, _, ca⟩ := exists_cv_mem isCompact_Icc mem
    obtain ⟨k, ck⟩ := h.valid.good.κ_bound.exists_cv
    have cd : ordinary.Dom (1 : ℋ ℝ) d :=
      (show Cv d (Real.exp (k * a)) from (ck.mul ca).rexp).lower_dom (Real.exp_pos _).ne'
    exact ((h.zBound hu).add (by dominance only)).trans cd

lemma corr_bound : ordinary.Dom (correction s b u) 1 := by
  refine h.integral (h.axis_lo hu) (t := u.2) hu one_pos (fun y hy => ?_)
  simpa only [Real.rpow_one] using! h.error_bound hy hd

lemma growth : T.K.g.Dom (gauge s b u * (s).dt u.2) 1 ∧
    T.K.g.Dom (1 : ℋ ℝ) (gauge s b u * (s).dt u.2) := by
  let a := h.station hu
  let val : ℋ ℝ := (H₀ ax).dens * (b).A s ax 3 0
  let val₀ := a.z.H.dens * a.z.H.inv 3 0
  have cv : Cv val val₀ :=
    ((a.cvH.post continuous_det.continuousAt).abs.sqrt).mul a.A_cv
  have vn : val₀ ≠ 0 := mul_ne_zero
    (Real.sqrt_pos.mpr (abs_pos.mpr a.ideal.metric.det)).ne' a.ideal.adapted.inv_tu_ne
  have eq : Ev (gauge s b u * (s).dt u.2 =
      Real.exp (Real.log val / 2 + correction s b u)) := by
    evt [hd.balance, h.valid.κ_pos, cv.ev (eventually_ne_nhds vn)] with hb hk hv
    have f : flux s b 3 ax = d ^ ((s).α 0 + (s).α 1) * val := by
      rw [flux, ratio, dens, mul_assoc]; rfl
    rw [gauge, f, Span.dt, Span.d, ← Real.exp_mul,
      Real.log_mul (by positivity) hv, ← Real.exp_mul, Real.log_exp, ← Real.exp_add, hb]
    congr 1
    field_simp
    ring
  obtain ⟨k, ck⟩ := (h.corr_bound hu hd).exists_cv
  have cp : Cv (gauge s b u * (s).dt u.2) (Real.exp (Real.log val₀ / 2 + k)) :=
    Cv.congr_ev ((((cv.log vn).div_const _).add ck).rexp) (eq.mono Eq.symm)
  exact ⟨cp.dom.of_ordinary, (cp.lower_dom (Real.exp_pos _).ne').of_ordinary⟩

end Ready
end Low

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Reserve algebra

We can work with a shifted `Sym` throughout; this absorbs the whole
prepayment mechanism into a mask and costs on the extra shift directions.
-/

section
variable {a : ℋ ℝ} {G : Gauge} {m : Mask ι} {c : ℋ (ι → ℝ)} {k : ℕ∞}
  {f f' : ℋ (P → ℝ)}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.mul_one_left (h : G.Sym k f p c 1 m) (h' : G.Sym k f' p c a m) :
    G.Sym k (fun y => f y * f' y) p c a m := by simpa using h.mul h'

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.mul_one_right (h : G.Sym k f p c a m) (h' : G.Sym k f' p c 1 m) :
    G.Sym k (fun y => f y * f' y) p c a m := by simpa using h.mul h'

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.entry {v : ℋ (P → Mat 4)} (h : G.Sym k v p c a m) (i j) :
    G.Sym k (fun y => v y i j) p c a m := (h.apply i).apply j

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.half (h : G.Sym k f p c a m) :
    G.Sym k (fun y => f y / 2) p c a m := by
  simp only [div_eq_mul_inv]
  exact h.mul_one_right (.fixed _)
end

abbrev Same (p : ℋ P) (x : ℋ (X 4)) (f f' : ℋ (P → X 4 → E)) :=
  Ev (∀ᶠ y in 𝓝 (p, x), f y.1 y.2 = f' y.1 y.2)

lemma fee_dom (h : T.Valid) : T.K.g.Dom (1 : ℋ ℝ) (fee s) := by
  unfold fee; dominance only [h.sep]

abbrev Shifted (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (k : ℕ)
    (f : ℋ (P → X 4 → E)) (a : ℋ ℝ) :=
  T.K.g.Sym ⊤ (fun y => f y.1.1 (y.1.2 + y.2)) ((p, x), 0)
    (Sum.elim (Sum.elim (T.cheap.w (x 3)) (T.s.slow T.R x)) (fun _ => fee T.s))
    a (Mask.simple.left.pairMask (Mask.limit k))

section
variable {k : ℕ} {a : ℋ ℝ} {f f' : ℋ (P → X 4 → E)}

lemma Reserve.lower (h : Reserve T p x k f a) {l} (hl : l ≤ k) : Reserve T p x l f a :=
  fun w hw => h w (hw.trans hl)

lemma Reserve.shift : Reserve T p x k f a ↔ Shifted T p x k f a := by
  unfold Shifted
  rw [Gauge.sym_prederiv_iff (f := f)]
  simp only [Mask.mem_limit, List.map_const', List.prod_replicate]
  rfl

lemma Reserve.shifted (h : Reserve T p x k f a) : Shifted T p x k f a := shift.mp h

lemma Shifted.of_same (he : Same p x f' f) (h : Shifted T p x k f a) :
    Shifted T p x k f' a := by
  apply h.congr
  evt [he] with he
  have ht : ContinuousAt (fun y => (y.1.1, y.1.2 + y.2)) ((p, x), (0 : X 4)) :=
    continuousAt_fst.fst.prodMk (continuousAt_fst.snd.add continuousAt_snd)
  exact ht.eventually (by simpa using he)

lemma Shifted.post [FiniteDimensional ℝ E]
    (h : Shifted T p x k f 1) {e : E} (c : Cv (f p x) e)
    {r : E → F} (hr : CAt ⊤ r e) : Shifted T p x k (fun q y => r (f q y)) 1 := by
  exact h.drift.post_smooth_cv (by simpa only [add_zero] using! c) hr

lemma Reserve.pd_one (h : Reserve T p x (k + 1) f 1) (i) :
    Reserve T p x k (fun q => pd i (f q)) (fee s) := by
  intro w hw
  have := h (w ++ [i]) (by simpa)
  simpa only [List.length_append, List.length_singleton, pow_succ', one_mul, pds_append] using! this

lemma weight_res (h : T.Valid) (ha : ordinary.Dom a 1) :
    Shifted T p x k (fun _ => weight s a) (weight s a x) := by
  simp only [weight_exp]
  refine Gauge.Drift.exp ?_ (by simp only [add_zero]; exact .refl)
  apply Gauge.Drift.mono
  · refine Gauge.Drift.map (L := ContinuousLinearMap.mul ℝ ℝ (a * (s).κ)) (t := 1) («s» := 1)
      (f := fun y : (P × X 4) × X 4 => (y.1.2 + y.2) 3) ?_ ?_
    · refine Gauge.Drift.add
        (.coord_self (Sum.inl (Sum.inr 3)) ?_) (.coord_self (Sum.inr 3) ?_)
      · change T.K.g.Dom (1 : ℋ ℝ) (1 * T.R)
        dominance only [h.sep]
      · change T.K.g.Dom (1 : ℋ ℝ) (1 * fee s)
        dominance only [fee_dom h]
    · exact Gauge.Dom.clm (by dominance only [ha, h.good.κ_bound]) _
  · dominance only

end

variable {f : ℋ (P → X 4 → E)} {m : ℋ (X 4 → ℝ)}

lemma fine_fee (v : T.Valid)
    (h : ∀ x' : ℋ (X 4), T.In x' → Shifted T p x' 3 f (m x' * fee s)) : T.Fine p f m := by
  intro x' hx w hw
  apply (Reserve.shift.mpr (h x' hx) w hw).mono
  change T.K.g.Dom _ _
  unfold fee
  dominance only [v.sep, hw]

lemma fine (v : T.Valid)
    (h : ∀ x' : ℋ (X 4), T.In x' → Shifted T p x' 3 f (m x')) : T.Fine p f m :=
  fine_fee v (fun x' hx => (h x' hx).mono (by dominance only [fee_dom v]))

lemma tame (v : T.Valid) (h : T.Fine p f m) : T.Tame p 3 f m := by
  intro x' hx w hw
  apply (h x' hx w hw).mono
  change T.K.g.Dom _ _
  dominance only [v.sep]

lemma background {k} (v : T.Valid)
    (h : ∀ x' : ℋ (X 4), T.In x' → AmbientAt T p g x' k f) :
    T.Background p g k f where
  smooth x' hx := (h x' hx).uc
  fine w hw := fine v (fun x' hx => ((h x' hx).high w hw).shifted)

-- end internal

/-- Ambient metric estimates hold also in the packed-component representation. -/
public lemma Point.packed_metric (h : Point T p g x) :
    AmbientAt T p g x 3 (fun q => (g q).base.G) := /-impl-/ by
  have e (b : Tube) : b.base.G = fun y => packCLM (b.base.metric y) :=
    funext fun _ => (pack_unpack _).symm
  simp only [e]
  refine ⟨h.metric.uc.clm _, h.metric.low.clm _, fun w hw => ?_⟩
  apply Reserve.shift.mpr
  refine Shifted.of_same (f := fun q y => packCLM (pds w (g q).base.metric ((g q).emb y))) ?_
    ((h.metric.high w hw).shifted.clm packCLM)
  evt [h.metric.uc w.length le_top, h.emb_cont] with hm he
  filter_upwards [he.eventually hm.ev_nat] with y hy
  exact pds_clm _ _ (CAt.right hy)

-- begin internal

-- One more ambient low estimate, used in damping.

lemma Station.constraint (h : Station T p g x) :
    ordinary.Dom ((g p).base.frozen.C (g p).base.G ((g p).emb x)) 1 := by
  have m := h.packed_metric.low
  have hd : ordinary.Dom ((g p).dh x) 1 := .pi fun i => by
    have := (m.pd i (l := 0) (by decide)).val
    simp only [Pi.one_apply, mul_one] at this
    exact this
  obtain ⟨d, e⟩ := (m.val.prodMk (h.inv.prodMk (hd.prodMk h.settings_bound))).exists_cv
  have cs : CAt 1 (fun y : Ten ℝ × Ten ℝ × Four (Ten ℝ) × Aux ℝ =>
      Raw.C y.1 y.2.1 y.2.2.1 y.2.2.2) d := by polysmooth
  exact (e.post cs.continuousAt).dom

/-! ## High estimates at a station -/

namespace Station
variable (h : Station T p g x)
include h
local notation "R" => (Shifted T p x 3)
local notation "q₀" => (T.s.par x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma same {v w : ℋ (P → X 4 → E)}
    (eq : ∀ [Cur] q y, Patch s (g q) y → v q y = w q y) : Same p x v w :=
  h.patch.mono (fun e => e.mono (fun _ => eq _ _))

lemma depthR : R (fun _ => depth s) 1 := by
  apply Gauge.Sym.mono _ (Gauge.Dom.of_ordinary (h.ready.depth_bound h.loc))
  have w (sp : Span) : weight sp 1 = depth sp := funext fun _ => Real.rpow_one _
  simpa only [w] using
    (weight_res (p := p) (x := x) (k := 3) (a := 1)
      h.ready.valid (by dominance only))

lemma parR (i) : R (fun _ y => T.s.par y i) (q₀ i) := by
  simp only [show ∀ (sp : Span) y, sp.par y i = weight sp (rate sp i) y
    from fun sp y => congrFun (par_eq _ _) _]
  exact weight_res h.ready.valid (rate_bound h.ready.valid i)

lemma parU (i) : R (fun _ y => T.s.par y i) 1 :=
  (h.parR i).mono (h.par i).of_ordinary

lemma recordR : R (fun q => record s (g q)) 1 := by
  refine (h.metric.high [] (Nat.zero_le _)).shifted.prodMk (h.v_high.shifted.prodMk
    ((h.h_high.lower (by decide)).shifted.prodMk ?_))
  exact (weight_res (a := 0.5) h.ready.valid (by dominance only)).mono
    (h.ready.r_bound h.loc).of_ordinary

lemma FR : R (fun q y => (record s (g q) y).F) 1 :=
  h.recordR.post h.cv h.ideal.smooth_F

lemma KR : R (fun q y => (record s (g q) y).K) 1 :=
  h.recordR.post h.cv h.ideal.smooth_K

lemma DR : R (fun q y => (record s (g q) y).D) 1 :=
  h.recordR.post h.cv h.ideal.smooth_D

lemma IR : R (fun q y => (record s (g q) y).H.inv) 1 :=
  h.recordR.post h.cv (h.z.smooth_H.matInv h.ideal.metric.det)

lemma gInvR : R (fun q y => (record s (g q) y).G.inv) 1 :=
  h.recordR.post h.cv (h.z.smooth_G.matInv h.ideal.host.det)

lemma invR : R (fun q => (g q).inv) 1 := h.gInvR.clm packCLM

lemma frmR : R (fun q => (g q).frm) 1 := h.FR.of_same h.frame

lemma frmInvR : R (fun q y => ((g q).frm y).inv) 1 := by
  refine (h.recordR.post h.cv (h.ideal.smooth_F.matInv h.ideal.regular.det)).of_same ?_
  exact h.frame.mono (fun e => e.mono fun _ => congrArg Mat.inv)

lemma AR (i j) : R (fun q y => (g q).A s y i j) (q₀ i * q₀ j) :=
  .of_same (h.same fun _ _ hp => hp.A i j)
    (((h.parR i).mul (h.parR j)).mul_one_right (h.IR.entry i j))

lemma djR (i) : R (fun q y => (g q).dj s y i) (q₀ i) :=
  .of_same (h.same fun _ _ hp => hp.dj i) <|
    .pi fun j => (h.parR i).mul_one_right (h.KR.entry i j)

lemma djInvR : R (fun q y => ((g q).djFrame s y 0 0)⁻¹) 1 := by
  have s' : CAt ⊤ (fun y : Record => (y.D 0 0)⁻¹) h.z :=
    (h.ideal.smooth_D.entry 0 0).inv h.ideal.D_ne
  refine (h.recordR.post h.cv s').of_same (h.same fun q y hp => ?_)
  rw [hp.djFrame, show T.s.par y 0 = 1 from rfl, one_mul]

lemma normR : R (fun q y =>
    ((g q).base.normFactor (g q).base.G ((g q).emb y))⁻¹) 1 := by
  obtain ⟨τ, c⟩ := h.clock.low.val.exists_cv
  have ci := h.cvG.post (Mat.continuousAt_inv h.ideal.host.det)
  have sm : CAt ⊤ (fun z : Mat 4 × X 4 => z.1.bil z.2 z.2) (h.z.G.inv, τ) :=
    CAt.bil contDiffAt_fst contDiffAt_snd contDiffAt_snd
  have hn := limit_ne (Cv.post (ci.prodMk_nhds c) sm.continuousAt) h.timelike
  have m : R (fun q y => ((record s (g q) y).G.inv, (g q).base.clock ((g q).emb y))) 1 :=
    h.gInvR.prodMk (h.clock.high [] (Nat.zero_le _)).shifted
  simp only [Ambient.normFactor, invTen_unpack]
  exact m.post (ci.prodMk_nhds c) (sm.inv hn)

lemma hostGammaR (i j k) : R (fun q y => hostGamma (g q) y i j k) 1 := by
  have m (a b c) := (h.metric.high [a] (by simp)).shifted.entry b c
  unfold hostGamma christ
  exact .sum _ fun l _ => ((h.gInvR.entry i l).mul_one_left
    (((m j k l).add (m k j l)).sub (m l j k))).half

lemma hostTraceR (i) : R (fun q y => hostTrace (g q) y i) 1 := by
  unfold hostTrace Mat.trace
  exact .sum _ fun j _ => .sum _ fun k _ => (h.gInvR.entry j k).mul_one_left (h.hostGammaR i j k)

lemma jetR (i j k) : R (fun q y => jet s (g q) y i j k) (fee s) := by
  have w : T.K.g.Dom (cost s j k * pace s i) (fee s) := by
    unfold cost pace
    by_cases hi : i = 3 <;> simp only [hi, ↓reduceIte] <;>
      dominance only [h.ready.valid.good.κ_bound, rate_bound h.ready.valid j,
        rate_bound h.ready.valid k, fee_dom h.ready.valid]
  have m : Reserve T p x 4 (fun q y => hOf s (g q) y j k) 1 :=
    Reserve.shift.mpr (h.h_high.shifted.entry j k)
  exact (m.pd_one i).shifted.add
    ((Gauge.Sym.const w).mul_one_right (m.lower (by decide)).shifted)

lemma gammaR (i j k) : R (fun q y => gamma s (g q) y i j k) (fee s) := by
  have m (a b c) := (h.parU a).mul_one_left (h.jetR a b c)
  unfold gamma
  exact .sum _ fun l _ => ((h.IR.entry i l).mul_one_left
    (((m j k l).add (m k j l)).sub (m l j k))).half

lemma wbR (i) : R (fun q y => (g q).wb s y i) (q₀ i * fee s) := by
  refine .of_same (h.same fun _ _ hp => hp.wb_scaled i) ?_
  refine (h.parR i).mul (.sub ?_ ?_)
  · unfold dotProduct
    exact .sum _ fun j _ =>
      ((h.KR.entry i j).mul_one_left (h.hostTraceR j)).mono (fee_dom h.ready.valid)
  · exact .sum _ fun j _ => .sum _ fun k _ => (h.IR.entry j k).mul_one_left (h.gammaR i j k)

lemma hesEntryR (a b i) : R (fun q y =>
    depth s y ^ 2 * hes4 (g q).back ((g q).emb y) a b i) (fee s) := by
  refine .of_same (h.same fun _ _ hp => hp.hes_scaled a b i) ?_
  have k (i j) := h.KR.entry i j
  exact (h.parU i).mul_one_left (.sub
    (h.depthR.mul_one_left (.sum _ fun j _ =>
      ((k i j).mul_one_left (h.hostGammaR j a b)).mono (fee_dom h.ready.valid)))
    (.sum _ fun j _ => .sum _ fun l _ =>
      ((h.gammaR i j l).mul_one_right (k j a)).mul_one_right (k l b)))

lemma hesR : R (fun q y =>
    depth s y ^ 2 • hes4 (g q).back ((g q).emb y)) (1 * fee s) := by
  simp only [one_mul]
  exact .pi fun a => .pi fun b => .pi fun i => h.hesEntryR a b i

end Station

/-! ## Negligible jet ideal -/

abbrev SymHere (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (f : ℋ (P → X 4 → E)) (a : ℋ ℝ) :=
  T.J p f x (x 3) (T.s.slow T.R x) a

lemma Shifted.sym {a} {k} (h : Shifted T p x k f a) (v : T.Valid) : SymHere T p x f a := by
  have h' := Reserve.shift.mpr h [] (Nat.zero_le _)
  simp only [List.length_nil, pow_zero, mul_one] at h'
  refine h'.cost ?_
  rintro (i|i)
  · change T.K.g.Dom (T.w (x 3) i / T.R ^ (0.5 : ℝ)) (T.w (x 3) i)
    dominance only [v.sep]
  · exact .refl

/-- Local specialization of Fades. A negligible ideal in unit symbols;
also closed under spatial derivatives since spatial costs are moderate
(we show this just for axis index 0). -/
def Ghost (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (f : ℋ (P → X 4 → E)) :=
  ∀ n : ℕ, SymHere T p x f (T.K.val ^ (-(n : ℤ)))

local notation "N" => (Ghost T p x)
local notation "S" => (SymHere T p x)

namespace Ghost
variable {f' : ℋ (P → X 4 → E)}

lemma of_same (e : Same p x f' f) (h : N f) : N f' :=
  fun n => (h n).congr e

lemma self (v : ℋ (P → X 4 → E)) : N (fun q y => v q y - v q y) := by
  simp only [sub_self]
  exact fun _ => .zero

lemma flip (h : N (fun q y => f q y - f' q y)) : N (fun q y => f' q y - f q y) := by
  intro n
  simpa using (h n).neg

/-- Substitution for a negligible perturbation of the inputs to a smooth operation. -/
lemma post [FiniteDimensional ℝ E] [CompleteSpace F] (h : N (fun q y => f q y - f' q y))
    (hf : S f' 1) {e : E} (c : Cv (f' p x) e)
    {r : E → F} (hr : CAt ⊤ r e) : N (fun q y => r (f q y) - r (f' q y)) := by
  have hd := h 0
  simp only [Nat.cast_zero, neg_zero, zpow_zero] at hd
  have hf' : S f 1 := by simpa only [sub_add_cancel] using! hd.add hf
  have hs : T.K.g.Dom (f p x - f' p x) (T.K.val ^ (-(1 : ℤ))) := (h 1).val
  have hz : Cv (f p x - f' p x) 0 := cv_zero_iff.mpr (by dominance only [hs])
  have c' : Cv (f p x) e := by simpa using hz.add c
  exact fun n => (h n).compare_cv hf'.drift hf.drift c' c hr

lemma pd0 (h : N f) (valid : T.Valid) : N (fun q => pd 0 (f q)) := by
  have : T.K.Modt T.R := by dominance only [valid.sep]
  obtain ⟨b, hb⟩ := this
  intro n
  obtain ⟨m, hm⟩ := exists_nat_gt (n + b)
  apply ((h m).pd_fiber 0 le_top).mono
  change T.K.g.Dom (T.K.val ^ (-(m:ℤ)) * T.R) (T.K.val ^ (-(n:ℤ)))
  dominance only [hb, hm]

end Ghost

/-! ## Faded coefficients on the incoming section -/

/-- A station on the incoming section; can additionally use fading. -/
structure Initial (T : Test ι) (p : ℋ P) (g : ℋ (P → Tube)) (x : ℋ (X 4)) extends
    Station T p g x where
  time : Ev (x 3 = T.s.lo)

namespace Initial
variable (h : Initial T p g x)
include h

lemma ghost (hf : T.Fades p f) : N f := hf x h.loc h.time

local notation "W" => (fun q => (record s (g q)))

lemma u : N (fun q y => (W q y).V.tp 0) := h.ghost h.ready.faded.v_u

/-- The ambient derivative in the label direction fades. -/
lemma dg : N (fun q => pd 0 (gOf (g q))) := by
  refine .of_same (h.same (fun _ _ hp =>
    (pd_comp 0 (hp.metric.diff (by decide)) (hp.emb.diff (by decide)) :))) ?_
  have hu : N (fun q => pd 0 (g q).emb) :=
    h.u.of_same (Ev.all (Eventually.of_forall fun _ => (vOf_u ..).symm))
  intro n
  refine .sum _ fun i _ => ?_
  have m := (h.metric.high [i] (by simp)).shifted.sym h.ready.valid
  exact (((hu n).apply i).smul m).mono (by dominance only)

lemma opSym {r : Record → E} (hr : CAt ⊤ r h.z) : S (fun q y => r (W q y)) 1 :=
  (h.recordR.post h.cv hr).sym h.ready.valid

lemma slopeSym : S (fun q y => slope (W q y).H) 1 :=
  h.opSym h.ideal.smooth_slope'

lemma pairFade (j) : N (fun q y => (W q y).G.bil ((W q y).V.tp 0) ((W q y).F.tp j)) := by
  have g' := h.opSym h.z.smooth_G
  unfold Mat.bil
  intro n
  exact .sum _ fun i _ => .sum _ fun k _ =>
    ((g'.entry i k).mul_one_left ((h.u n).apply i)).mul_one_right
      ((h.FR.sym h.ready.valid).entry k j)

lemma recipSym : S (fun q y => ((W q y).H 3 0)⁻¹) 1 :=
  h.opSym ((CAt.mat_iff.mp h.z.smooth_H 3 0).inv h.ideal.adapted.tu_ne)

lemma dsym (i j) : S (fun q y => (W q y).D i j) 1 :=
  (h.DR.sym h.ready.valid).entry i j

lemma ghost_reg {v w : ℋ (P → X 4 → E)}
    (eq : ∀ [Cur] q y, (record s (g q) y).Regular → v q y = w q y)
    (h' : N w) : N v :=
  h'.of_same (h.regularity.mono (fun e => e.mono (fun _ hr => eq _ _ hr.1)))

lemma du (j) (hj : j ≠ 0) : N (fun q y => (W q y).D 0 j) := by
  refine h.ghost_reg (fun _ _ hr => hr.D_u j) ?_
  simp only [hj, ↓reduceIte]
  intro n
  apply h.recipSym.mul_one_left
  exact .sub (.sub (.sub .zero (h.slopeSym.mul_one_left (h.pairFade j n)))
      (.sum _ fun k _ => (h.ghost (h.ready.faded.tA k) n).mul_one_right (h.dsym (tx k) j)))
    ((h.ghost h.ready.faded.tt n).mul_one_right (h.dsym 3 j))

lemma dt (j) : N (fun q y => (W q y).D 3 j) := by
  refine h.ghost_reg (fun _ _ hr => hr.D_t j) ?_
  intro n
  apply h.recipSym.mul_one_left
  exact .sub (.sub (h.pairFade j n)
      (.sum _ fun k _ => (h.ghost (h.ready.faded.uA k) n).mul_one_right (h.dsym (tx k) j)))
    ((h.ghost h.ready.faded.uu n).mul_one_right (h.dsym 0 j))

lemma tx (i) : N (fun _ y => T.s.par y (Ribbon.tx i)) := by
  have hd : T.K.Negl (depth s x) := by
    have e : Ev (depth s x = T.s.d T.s.lo) := h.time.mono (fun e => congrArg T.s.d e)
    dominance only [e, h.ready.valid.good.lo_deep]
  intro n
  apply ((h.parR (Ribbon.tx i)).sym h.ready.valid).mono
  have pos : Ev (0 < depth s x) := by evt []; exact depth_pos ..
  dominance only [h.ready.par_tx h.loc i, hd, pos]

lemma djGhost (i j) (hne : ¬ (i = 0 ∧ j = 0)) :
    N (fun q y => (g q).djFrame s y i j) := by
  refine .of_same (h.same (fun _ _ hp => hp.djFrame i j)) ?_
  intro n
  have paid := (h.parU i).sym h.ready.valid
  cases i using tx_cases with
  | zero => exact paid.mul_one_left (h.du j (fun e => hne ⟨rfl, e⟩) n)
  | last => exact paid.mul_one_left (h.dt j n)
  | tx i => exact (h.tx i n).mul_one_right (h.dsym _ _)

lemma approx {G V : ℋ (P → X 4 → Mat 4)}
    (hdg : N (fun q y => G q y - (W q y).G))
    (hdv : ∀ i, i ≠ 0 → N (fun q y => (V q y).tp i - (W q y).V.tp i)) :
    N (fun q y => (g q).frm y -
      axFrame (G q y) ((V q y).tp 3) ((V q y).tp 1) ((V q y).tp 2)) := by
  have hn : N (fun q y => (V q y).tp 3 - (W q y).n) := by
    intro n
    simp only [Record.n, ← sub_sub]
    exact (hdv 3 (by decide) n).sub ((h.slopeSym.smul (h.u n)).mono (by dominance only))
  have hb : N (fun q y =>
      (G q y, (V q y).tp 3, (V q y).tp 1, (V q y).tp 2) - (W q y).basis) :=
    fun n => (hdg n).prodMk ((hn n).prodMk
      ((hdv 1 (by decide) n).prodMk (hdv 2 (by decide) n)))
  have sm := h.ideal.smooth_basis
  refine (hb.post (h.opSym sm) (h.cv.post sm.continuousAt) h.ideal.smooth_ax).flip.of_same ?_
  exact h.frame.mono (fun e => e.mono (fun _ hy => congrArg (· - _) hy))

-- Use the approximation lemma first with the *bare* frame (G,V), omitting
-- the slope·V_u correction. Its u derivative directly sees only u derivatives
-- of G,V, both negligible.

def bare (z : Mat 4 × Mat 4) := axFrame z.1 (z.2.tp 3) (z.2.tp 1) (z.2.tp 2)
def data (z : Record) := (z.G, z.V)

lemma smoothBare : CAt ⊤ bare (data h.z) := by
  let pack : Mat 4 × Mat 4 → BasisData := fun z => (z.1, z.2.tp 3, z.2.tp 1, z.2.tp 2)
  have hb : CAt ⊤ BasisData.frame (pack (data h.z)) := by
    have := h.ideal.smooth_ax
    rw [Record.basis, h.ideal.n_eq] at this
    exact this
  have col (i) : CAt ⊤ (fun z : Mat 4 × Mat 4 => z.2.tp i) (data h.z) :=
    contDiffAt_pi.mp (CAt.tp contDiffAt_snd) i
  have hp : CAt ⊤ pack (data h.z) := contDiffAt_fst.prodMk ((col 3).prodMk
    ((col 1).prodMk (col 2)))
  exact hb.comp _ hp

lemma smoothData : CAt ⊤ data h.z := h.z.smooth_G.prodMk h.z.smooth_V

omit h in
lemma split {d : X 4 → Mat 4 × Mat 4} {v : X 4 → Mat 4} {y}
    (hd : DifferentiableAt ℝ d y) (hv : DifferentiableAt ℝ v y)
    (hb : DifferentiableAt ℝ bare (d y)) :
    pd 0 v y = pd 0 (fun y => v y - (bare ∘ d) y) y +
      fderiv ℝ bare (d y) (pd 0 (fun y => (d y).1) y, pd 0 (fun y => (d y).2) y) := by
  have e : pd 0 (bare ∘ d) y = fderiv ℝ bare (d y) (pd 0 d y) := by
    unfold pd; rw [fderiv_comp y hb hd]; rfl
  rw [← pd_prod 0 hd.fst hd.snd, ← e, pd_sub _ hv (hb.comp y hd), sub_add_cancel]

/-- ∂u of the frame fades because, modulo ghosts, the frame can be computed
from data with fading ∂u (see bare and split). -/
lemma frmGhost : N (fun q => pd 0 (g q).frm) := by
  have ds := h.opSym h.smoothData
  have err : N (fun q y => (g q).frm y - bare (data (W q y))) :=
    h.approx (.self _) (fun _ _ => .self _)
  have sm : CAt ⊤ (fun z => fderiv ℝ bare (data z)) h.z :=
    (h.smoothBare.fderiv_right (by simp)).comp _ h.smoothData
  have gg := h.dg
  have gv := h.ghost h.ready.faded.dv
  intro n
  have chain := (h.opSym sm).eval ((gg n).prodMk (gv n))
  apply ((err.pd0 h.ready.valid n).add (chain.mono (by dominance only))).congr
  let := Axes.ofBasis (Module.finBasis ℝ (Mat 4 × Mat 4))
  have cb := CvJet.fixed h.smoothBare (h.cv.post h.smoothData.continuousAt)
  evt [ds.uc 1 le_top, (h.frmR.sym h.ready.valid).uc 1 le_top, cb.uc 1 le_top] with hd hv hb
  filter_upwards [hd.ev_nat, hv.ev_nat, hd.continuousAt.eventually hb.ev_nat]
    with y hd hv hb
  exact split
    ((CAt.right hd).differentiableAt (by decide))
    ((CAt.right hv).differentiableAt (by decide))
    (hb.differentiableAt (by decide))

end Initial

/-! ## Assembly -/

namespace Ready

variable (h : Ready T p g)
include h

def initial (hx : T.In x) (ht : Ev (x 3 = T.s.lo)) : Initial T p g x :=
  ⟨h.station hx, ht⟩

lemma fineA (i j) : T.Fine p (fun q x => (g q).A s x i j)
    (fun x => T.s.par x i * T.s.par x j) :=
  fine h.valid (fun _ hx => (h.station hx).AR i j)

lemma principal : T.Principal p (fun q => (g q).A s) where
  tame i j := tame h.valid (h.fineA i j)
  val i j _ hx := ((h.station hx).A_val i j).of_ordinary
  symm _ hx := (h.station hx).symm
  elliptic _ hx v := ((h.station hx).elliptic v).of_ordinary
  aligned _ hu := h.phase hu
  lower _ hu := (h.station hu).A_lo.of_ordinary
  ray := h.ray

end Ready

end

-- end internal

/-! ## Results -/

public section

section
variable {G : Mat 4} {n u v : X 4}

theorem AxOK.gram_frame (h : AxOK G n u v) :
    G.pull (axFrame G n u v) = nullGram := /-impl-/
  (frame_ax (z := (G, n, u, v)) h).1

theorem AxOK.det (h : AxOK G n u v) :
    (axFrame G n u v).det ≠ 0 := /-impl-/
  (frame_ax (z := (G, n, u, v)) h).2.1

theorem AxOK.smooth (h : AxOK G n u v) :
    CAt ⊤ (fun z : Mat 4 × X 4 × X 4 × X 4 =>
      axFrame z.1 z.2.1 z.2.2.1 z.2.2.2) (G, n, u, v) := /-impl-/
  (frame_ax (z := (G, n, u, v)) h).2.2

theorem axFrame_col (G : Mat 4) (n u v : X 4) :
    (axFrame G n u v).tp 3 = n := rfl
end

namespace Ready

/-- Main theorem here: geometry hypotheses on plots (ScaleGeom.Input)
supply the geometry interface of ERibbon. -/
theorem geo (h : Ready T p g) : T.Geo p g := /-impl-/
  {
    point _ hx := (h.station hx).point
    rightInv _ hx := (h.station hx).rightInv
    center _ hu := h.center hu
    metric := background h.valid (fun _ hx => (h.station hx).packed_metric)
    coeff := background h.valid (fun _ hx => (h.station hx).settings)
    clock := background h.valid (fun _ hx => (h.station hx).clock)
    emb _ hx := (h.station hx).emb
    back _ hx := (h.station hx).back
    principal := h.principal
    A := h.fineA
    wb i := fine_fee h.valid (fun _ hx => (h.station hx).wbR i)
    dj i := fine h.valid (fun _ hx => (h.station hx).djR i)
    djFrame_inv := fine h.valid (fun _ hx => (h.station hx).djInvR)
    hes := fine_fee h.valid (fun _ hx => (h.station hx).hesR)
    inv := fine h.valid (fun _ hx => (h.station hx).invR)
    norm_inv := fine h.valid (fun _ hx => (h.station hx).normR)
    frm := fine h.valid (fun _ hx => (h.station hx).frmR)
    frm_inv := fine h.valid (fun _ hx => (h.station hx).frmInvR)
    fades_dj i j ne _ hx ht := (h.initial hx ht).djGhost i j ne
    fades_frm _ hx ht := (h.initial hx ht).frmGhost
  }

/-- Complementary axial damping, given Damps (host damping, depth weight
balance and normalization). Scalar integrating factor built explicitly
using the divergence identity. -/
theorem damping (h : Ready T p g) {N : ℋ (X 4 → Norms)} {t₀ : ℝ}
    (hd : Damps T (g p) N t₀) :
    ∃ μ : ℋ (ℝ × ℝ → ℝ), T.Damping (g p) μ N t₀ := /-impl-/
  ⟨gauge T.s (g p), {
    rate := by
      evt [hd.balance, h.valid.κ_pos, h.valid.good.α_mem] with hb hk ha
      rw [hb, sub_mul, one_div, inv_mul_cancel₀ hk.ne']
      exact (sub_le_self _ (mul_nonneg (div_nonneg
        (add_nonneg (ha 0).1 (ha 1).1) (by norm_num)) hk.le)).trans (by norm_num)
    future := h.future
    scalar _ hu := h.scalar hu
    growth _ hu := h.growth hu hd
    bounded u' hu := by
      let a := h.station hu
      dsimp only
      exact ⟨a.packed_metric.low.val, a.inv, a.settings_bound, a.constraint, a.dj_row 0,
        by dominance only [a.A_lo],
        by dominance only [a.djFrame_lo],
        a.frm_cv.dom.of_ordinary⟩
    damp := hd.damp
    coercive := hd.coercive
  }⟩

/-- Supplementary uniform (ordinary-gauge) bounds. -/
theorem bounds (h : Ready T p g) : Bounds T (g p) := /-impl-/
  {
    frm hx := (h.station hx).frm_cv.dom
    frm_inv hx := (h.station hx).frm_inv
    dj hx := (h.station hx).dj
    djFrame hx := (h.station hx).djFrame
    djFrame_lo hx := (h.station hx).djFrame_lo
    A hx := (h.station hx).A
    elliptic hx := (h.station hx).elliptic
    M_lo hz := (h.station hz).M_lo
    ham {z} hz := by
      obtain ⟨k, hk, hd⟩ := h.ham_decay
      apply (hd _ hz).trans
      exact h.weight_bound hz (a := k) (by evt []; exact hk.le) (by dominance only)
  }

/-- Initial frame agrees in tube jets up to negligible if computed from
approximate ambient metric and approximate scaled coordinate columns.
Only the initial section needs approximation (but in full `J` jets).
-/
theorem approx (h : Ready T p g)
    {G W : ℋ (P → X 4 → Mat 4)}
    (hG : T.Fades p (fun q x => G q x - gOf (g q) x))
    (hW : ∀ i : Fin 4, i ≠ 0 → T.Fades p
      (fun q x => (W q x).tp i - (vOf T.s (g q) x).tp i)) :
    T.Fades p (fun q x => (g q).frm x -
      axFrame (G q x) ((W q x).tp 3) ((W q x).tp 1) ((W q x).tp 2)) := /-impl-/
  fun _ hx ht => (h.initial hx ht).approx (hG _ hx ht) (fun i hi => hW i hi _ hx ht)

end Ready
end
end Ribbon.ScaleGeom

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
