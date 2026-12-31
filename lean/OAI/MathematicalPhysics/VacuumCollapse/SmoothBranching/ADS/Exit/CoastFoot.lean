module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoastArc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Reference calibration covers scri, and uniquely so

To each regular scri point assign its foot by tracing the normalized
gradient of the conformal factor down to the rim. The only danger to
this prescription is that we might run into a shade of a vertex.
But the gradient increases (in its positive time component) while
moving down near the vertex; this gives a barrier.

Also padding: a little uniform margin to work with the reference
calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Cartan
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Tide

lemma Tide.constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {a b : ℝ} (h : ∀ s ∈ uIcc a b, HasDerivAt u 0 s) :
    u b = u a := by
  have hi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (h s hs).hasDerivWithinAt) (fun _ _ => (norm_zero (E := E)).le)
    (convex_Icc ..) left_mem_uIcc right_mem_uIcc
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hi

lemma Tide.zero_near {a : ℝ} {u coeff : ℝ → ℝ} (h : u a = 0)
    (hc : ContinuousAt coeff a)
    (hd : ∀ᶠ s in 𝓝 a, HasDerivAt u (coeff s * u s) s) :
    ∀ᶠ s in 𝓝 a, u s = 0 := by
  obtain ⟨C, hC⟩ := exists_gt ‖coeff a‖
  have he : ∀ᶠ t in 𝓝 a, ∀ s ∈ uIcc a t, HasDerivAt u (coeff s * u s) s ∧ ‖coeff s‖ < C := by
    refine Evolution.eventually_uIcc tendsto_const_nhds tendsto_id ?_
    rw [uIcc_self]
    rintro _ rfl
    exact tendsto_snd.eventually (hd.and (hc.norm.eventually (gt_mem_nhds hC)))
  filter_upwards [he] with t ht
  have hz := norm_le_gronwall (ε := 0) (K := C) (d := 0)
    (fun s hs => (ht s hs).1.hasDerivWithinAt)
    (by simp [h]) (fun s hs => by rw [norm_mul, add_zero]; gcongr; exact (ht s hs).2.le)
  rwa [gronwallBound_ε0, zero_mul, norm_le_zero_iff] at hz

/-- Run back as long as the state remains in K, using a left viability test. -/
lemma Tide.backward {E : Type*} [TopologicalSpace E] [T2Space E]
    {P : Evolution E} {x : E} {a b : ℝ} {K : Set E}
    (good : P.Good) (hc : IsCompact K)
    (hd : ∀ t, ∀ y ∈ K, (t, y) ∈ P.domain)
    (hle : a ≤ b) (hx : x ∈ K)
    (step : ∀ t ∈ Ioc a b, P.Lives b x t → P.flow b x t ∈ K →
      ∀ᶠ s in 𝓝[<] t, P.flow b x s ∈ K) :
    Reach P b x K a := by
  let S := {t ∈ Icc a b | Reach P b x K t}
  have cl : IsClosed S := closed_reach good isClosed_Icc hc Subset.rfl
    (fun t _ => hd t) (fun _ _ h => h.mem)
  have hb : b ∈ S := ⟨right_mem_Icc.mpr hle, reach_self good (hd _ _ hx) hx⟩
  have least := cl.isLeast_csInf ⟨_, hb⟩ ⟨a, fun _ ht => ht.1.1⟩
  obtain ⟨⟨le, ge⟩, r⟩ := least.1
  rcases le.eq_or_lt with eq|lt
  · rw [eq]; exact r
  obtain ⟨s, ⟨hs, sl⟩, he⟩ := left_segment lt
    ((((good.isOpen_life b x).eventually_mem r.lives).filter_mono nhdsWithin_le_nhds).and
      (step _ ⟨lt, ge⟩ r.lives r.mem))
  have sb := sl.le.trans ge
  refine (sl.not_ge (least.2 ⟨⟨hs.le, sb⟩, fun t ht => ?_⟩)).elim
  rw [uIcc_of_ge sb] at ht
  rcases lt_or_ge t (sInf S) with l|l
  · exact he t ⟨ht.1, l⟩
  · exact r t (mem_uIcc.mpr (Or.inr ⟨l, ht.2⟩))

lemma Tide.right_lt {g : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt g d t) (hd : d < 0) :
    ∀ᶠ s in 𝓝[>] t, g s < g t := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsGT_le_nhdsNE t)
  filter_upwards [ht.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with s hs hts
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hts), zero_mul] at hs
  exact sub_neg.mp hs

namespace Model

def height (m : Model) (p : V 4) := m.f.grad p 0

def wind (m : Model) (p : V 4) := tx 1 (sp ((m.height p)⁻¹ • m.f.grad p))

def freight (m : Model) := odeC (fun z => m.wind z.2)

def drift (m : Model) (p : V 4) := m.freight.flow (p 0) p

def foot (m : Model) (p : V 4) := m.drift p 0

def Scri (m : Model) : Set (V 4) := {p ∈ m.K | m.f.Ω p = 0}

def Beach (m : Model) : Set (V 4) := {p ∈ m.Scri | ¬m.Tip p}

variable {m : Model} {k : ℕ∞ω} {p : V 4} {x : V 3} {t : ℝ}

lemma wind_eq (hp : m.height p ≠ 0) : m.wind p = (m.height p)⁻¹ • m.f.grad p := by
  dsimp only [wind]
  exact (congrArg (fun t => tx t _) (inv_mul_cancel₀ hp).symm).trans
    (tx_sp ((m.height p)⁻¹ • m.f.grad p))

lemma good (m : Model) : m.freight.Good := odeC_good _

lemma drift_self (m : Model) (p) : m.drift p (p 0) = p := m.freight.flow_self ..

lemma drift_deriv (h : m.freight.Lives (p 0) p t) :
    HasDerivAt (m.drift p) (m.wind (m.drift p t)) t :=
  by
    unfold freight odeC at h
    exact Evolution.Good.hasDerivAt (by exact m.good) h

lemma drift_time (h : m.freight.Lives (p 0) p t) : m.drift p t 0 = t := by
  have e : m.drift p t 0 - t = m.drift p (p 0) 0 - p 0 := by
    refine constant (u := fun s => m.drift p s 0 - s) (fun s hs => ?_)
    have hd := hasDerivAt_pi.mp (drift_deriv (m.good.uIcc_life h hs)) 0
    rw [wind, tx_zero] at hd
    rw [← sub_self (1 : ℝ)]
    exact hd.sub (hasDerivAt_id' s)
  rwa [drift_self, sub_self, sub_eq_zero] at e

lemma foot_drift (h : m.freight.Lives (p 0) p t) (h0 : m.freight.Lives (p 0) p 0) :
    m.foot (m.drift p t) = m.foot p := by
  rw [foot, drift, drift_time h]
  exact m.good.flow_flow h h0

lemma diff_foot (h : m.freight.Lives (p 0) p 0) :
    DifferentiableAt ℝ m.foot p := by
  unfold freight at h
  exact ((odeC_contDiffAt_flowMap h).comp p
    ((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.prodMk (contDiffAt_id.prodMk
      contDiffAt_const))).differentiableAt one_ne_zero

lemma foot_wind (h : m.freight.Lives (p 0) p 0) :
    fderiv ℝ m.foot p (m.wind p) = 0 := by
  have hs : m.freight.Lives (p 0) p (p 0) := m.good.uIcc_life h left_mem_uIcc
  have hd := (diff_foot h).hasFDerivAt
  rw [← m.drift_self p] at hd
  have hd' := hd.comp_hasDerivAt _ (drift_deriv hs)
  rw [drift_self] at hd'
  refine hd'.unique ((hasDerivAt_const _ (m.foot p)).congr_of_eventuallyEq ?_)
  exact ((m.good.isOpen_life _ _).eventually_mem hs).mono fun _ ht => foot_drift ht h

namespace Valid
variable (h : m.Valid k)
include h

lemma height_pos (hp : p ∈ m.Beach) : 0 < m.height p :=
  (h.scri hp.1.1 hp.2 hp.1.2).1

lemma beach (hp : p ∈ m.Scri) (ht : 0 < m.height p) : p ∈ m.Beach :=
  ⟨hp, fun hg => ht.ne' (congrFun (h.grad_tip hg) 0)⟩

lemma low_two : 2 ≤ k := (show (2 : ℕ∞ω) ≤ 8 by decide).trans h.low
lemma ne_zero : k ≠ 0 := (zero_lt_one.trans_le h.low_one).ne'

lemma cd_grad (hp : p ∈ m.K) : ContDiffAt ℝ 1 m.f.grad p :=
  (h.exact_mem hp).cd_grad h.low_two

lemma cd_height (hp : p ∈ m.K) : ContDiffAt ℝ 1 m.height p :=
  contDiffAt_pi.mp (h.cd_grad hp) 0

lemma domain (hp : p ∈ m.Beach) (t : ℝ) : (t, p) ∈ m.freight.domain := by
  have hw : ContDiffAt ℝ 1 m.wind p := (contDiffAt_const.tx
    ((((h.cd_height hp.1.1).inv (h.height_pos hp).ne').smul
      (h.cd_grad hp.1.1)).sp))
  exact hw.comp (t, p) contDiffAt_snd

lemma compact_scri : IsCompact m.Scri := by
  have hc : ContinuousOn m.f.Ω m.K :=
    fun _ hp => (h.exact_mem hp).cd_Ω.continuousAt.continuousWithinAt
  exact h.compact.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed h.compact.isClosed (isClosed_singleton (x := 0)))
    inter_subset_left

lemma tip_jac (hq : m.quiet = true) :
    ∃ b < (0 : ℝ), ∀ v, fderiv ℝ m.f.grad m.v v = b • v := by
  have hc := h.cone hq
  obtain ⟨b, hn, he⟩ := hc.hess
  have g := h.exact_mem hc.vertex
  have hg := (h.cd_grad hc.vertex).differentiableAt one_ne_zero
  refine ⟨b, hn, fun v => ext_bil_left g.sliced.det_ne (fun w => ?_)⟩
  have eq : (fun p => bil (m.f.g p) (m.f.grad p) w) =ᶠ[𝓝 m.v]
      fun p => fderiv ℝ m.f.Ω p w :=
    (h.exact_ hc.vertex).mono fun _ e => grad_bil e.sliced _ _
  have dΩ := (g.cd_Ω.fderiv_right (m := 1) h.low_two).differentiableAt one_ne_zero
  have d := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_bil (g.cd_g.differentiableAt h.ne_zero) hg (differentiableAt_const w),
    h.grad_tip ⟨hq,rfl⟩, bil_zero_left, bil_zero_left, zero_add, add_zero,
    fderiv_clm_apply dΩ (differentiableAt_const w), hc.crit,
    ContinuousLinearMap.zero_comp, zero_add, ContinuousLinearMap.flip_apply] at d
  rw [bil_smul_left, ← smul_bil, ← he, Coord.bil_hessian (g.cd_Ω.of_le h.low_two),
    hc.crit, zero_apply, sub_zero]
  exact d

lemma wind_bounded : ∃ C, ∀ p ∈ m.Beach, m.wind p ∈ Metric.closedBall (0 : V 4) C := by
  obtain ⟨C, -, hC⟩ := speed h.compact h.cont_g h.sliced
  refine ⟨C, fun p hp => ?_⟩
  have hw : m.wind p 0 = 1 := tx_zero ..
  have hn : bil (m.f.g p) (m.wind p) (m.wind p) = 0 := by
    rw [wind_eq (h.height_pos hp).ne', bil_smul_smul, (h.scri hp.1.1 hp.2 hp.1.2).2, mul_zero]
  simpa [Metric.mem_closedBall, hw] using hC p hp.1.1 _ hn.le

/-- Height strictly increases going down near a tip. -/
lemma barrier : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ m.Beach, m.height p ≤ ε →
    fderiv ℝ m.height p (m.wind p) < 0 := by
  obtain ⟨C, hC⟩ := h.wind_bounded
  let K := Metric.closedBall (0 : V 4) C ∩ {v | v 0 = 1}
  have hc : IsCompact K := (isCompact_closedBall ..).inter_right
    (isClosed_eq (continuous_apply 0) continuous_const)
  have he : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ m.Scri ×ˢ K,
      m.height y.1 ≤ ε → fderiv ℝ m.height y.1 y.2 < 0 := by
    refine (h.compact_scri.prod hc).eventually_forall_of_forall_eventually ?_
    rintro ⟨p, v⟩ ⟨hp, -, (hv : v 0 = 1)⟩
    have ht : ContDiffAt ℝ 1 m.height p := h.cd_height hp.1
    let σ (z : ℝ × V 4 × V 4) := z.2.1
    have hd : ContinuousAt (fun z : ℝ × V 4 × V 4 => m.height z.2.1) (0, p, v) :=
      ht.continuousAt.comp (f := σ) (x := ((0 : ℝ), p, v)) continuousAt_snd.fst
    by_cases tip : m.Tip p
    · have hf : ContinuousAt (fun z : ℝ × V 4 × V 4 => fderiv ℝ m.height z.2.1 z.2.2)
          (0, p, v) :=
        (((ht.fderiv_right (m := 0) (by simp)).continuousAt).comp (f := σ) (x := ((0 : ℝ), p, v))
          continuousAt_snd.fst).clm_apply continuousAt_snd.snd
      have hn : fderiv ℝ m.height p v < 0 := by
        obtain ⟨b, hb, he⟩ := h.tip_jac tip.1
        unfold height
        change p ∈ m.Scri at hp
        rw [fderiv_apply ((h.cd_grad hp.1).differentiableAt one_ne_zero)]
        change fderiv ℝ m.f.grad p v 0 < 0
        rwa [tip.2, he, Pi.smul_apply, hv, smul_eq_mul, mul_one]
      exact (hf.eventually (gt_mem_nhds hn)).mono fun _ hz _ => hz
    · exact (continuousAt_fst.eventually_lt hd (h.height_pos ⟨hp, tip⟩)).mono
        fun _ hz hle => (hz.not_ge hle).elim
  exact he.mono fun _ he p hp => he (p, m.wind p) ⟨hp.1, hC p hp, show m.wind p 0 = 1 from tx_zero ..⟩

local notation "P" => m.drift p

/-- The drift maintains scri (local statement). -/
lemma drift_scri (hl : m.freight.Lives (p 0) p t) (ht : P t ∈ m.Beach) :
    ∀ᶠ s in 𝓝 t, m.f.Ω (P s) = 0 := by
  let c q := (m.height q)⁻¹ * (-2 * pair (Y (m.f.A q)) (m.f.I q))
  have hp := ht.1.1
  have g := h.exact_mem hp
  have hc := (drift_deriv hl).continuousAt
  have he := (h.cd_height hp).continuousAt
  have hz := (h.height_pos ht).ne'
  have cont : ContinuousAt c (P t) :=
    (he.inv₀ hz).mul (continuousAt_const.mul
      (cd_pair (cd_Y g.cd_A g.good_A.det) g.cd_I).continuousAt)
  refine zero_near (u := m.f.Ω ∘ P) ht.1.2 (cont.comp hc) ?_
  filter_upwards [(m.good.isOpen_life _ _).eventually_mem hl, hc.eventually (he.eventually_ne hz),
    hc.eventually (h.exact_ hp)] with s hs hn e
  have hd := (e.cd_Ω.differentiableAt h.ne_zero).hasFDerivAt.comp_hasDerivAt _ (drift_deriv hs)
  rw [wind_eq hn, map_smul, norm_grad e h.ne_zero, smul_eq_mul, ← mul_assoc] at hd
  exact hd

lemma drift_top (hl : m.freight.Lives (p 0) p t) (ht : P t ∈ m.Beach)
    (hw : m.w (P t) = 0) : ∃ d < 0, HasDerivAt (m.w ∘ P) d t := by
  have hp := ht.1.1
  refine ⟨_, ?_, ((h.cd_w hp hw).self_of_nhds.differentiableAt h.ne_zero).hasFDerivAt.comp_hasDerivAt
    _ (drift_deriv hl)⟩
  have htr := (h.transverse hp hw ht.1.2).2
  rw [topGrad, grad_bil_rev (h.sliced _ hp)] at htr
  rw [wind_eq (h.height_pos ht).ne', map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (h.height_pos ht)) htr

lemma drift_K (hl : m.freight.Lives (p 0) p t) (ht : P t ∈ m.Beach) (tp : 0 < t) :
    ∀ᶠ s in 𝓝[<] t, P s ∈ m.Scri := by
  have hp := ht.1.1
  have hc := (drift_deriv hl).continuousAt
  have he : ∀ᶠ s in 𝓝[<] t, 0 < m.w (P s) := by
    rcases (h.w_nonneg hp).eq_or_lt with hw|hw
    · obtain ⟨d, hn, hd⟩ := h.drift_top hl ht hw.symm
      exact (left_gt hd hn).mono fun _ hs => hw.trans_lt hs
    · exact (hc.eventually (h.eventually_pos hp hw)).filter_mono nhdsWithin_le_nhds
  have hit : 0 < P t 0 := (drift_time hl).symm ▸ tp
  have htime : ∀ᶠ s in 𝓝 t, 0 < P s 0 :=
    hc.eventually ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds hit))
  have hi := (hc.eventually (h.local_iff hp ht.2)).and (htime.and (h.drift_scri hl ht))
  filter_upwards [he, hi.filter_mono nhdsWithin_le_nhds] with s hw hs
  exact ⟨hs.1.mpr ⟨hs.2.1.le, hs.2.2.ge, hw.le⟩, hs.2.2⟩

lemma drift_reach (hp : p ∈ m.Beach) : Reach m.freight (p 0) p m.Beach 0 := by
  obtain ⟨ε, bar, εp, εlt⟩ := ((h.barrier.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < m.height p from
      Ioo_mem_nhdsGT (h.height_pos hp))).exists
  let K := m.Scri ∩ m.height ⁻¹' Ici ε
  have sub : K ⊆ m.Beach := fun _ hy => h.beach hy.1 (εp.trans_le hy.2)
  suffices r : Reach m.freight (p 0) p K 0 from
    fun s hs => ⟨(r s hs).1, sub (r s hs).2⟩
  have hc : ContinuousOn m.height m.Scri :=
    fun _ hy => (h.cd_height hy.1).continuousAt.continuousWithinAt
  have ck : IsCompact K := h.compact_scri.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed h.compact_scri.isClosed isClosed_Ici) inter_subset_left
  refine backward m.good ck (fun t _ hy => h.domain (sub hy) t)
    (h.time_nonneg hp.1.1) ⟨hp.1, εlt.le⟩ ?_
  intro t ht hl hk
  have hd := ((h.cd_height hk.1.1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    _ (drift_deriv hl)
  have he : ∀ᶠ s in 𝓝[<] t, ε < m.height (P s) := by
    rcases (show ε ≤ m.height (P t) from hk.2).eq_or_lt with e|l
    · exact (left_gt hd (bar _ (sub hk) e.ge)).mono fun _ hs => e.trans_lt hs
    · exact (hd.continuousAt.eventually (lt_mem_nhds l)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he, h.drift_K hl (sub hk) ht.1] with s hs hm
  exact ⟨hm, hs.le⟩

lemma foot_mem (hp : p ∈ m.Beach) : m.foot p ∈ m.Rim :=
  h.rim_iff.mpr ⟨drift_time (h.drift_reach hp).lives, (h.drift_reach hp).mem.1⟩

lemma drift_no_top (hp : p ∈ m.Beach) (ht : t ∈ Ico 0 (p 0)) : m.w (P t) ≠ 0 := by
  intro hw
  have r := h.drift_reach hp
  have hb := r t (mem_uIcc.mpr (Or.inr (Ico_subset_Icc_self ht)))
  obtain ⟨d, hn, hd⟩ := h.drift_top hb.1 hb.2 hw
  obtain ⟨s, hs, hst, hsp⟩ := ((right_lt hd hn).and (Ioo_mem_nhdsGT ht.2)).exists
  have hm := (r s (mem_uIcc.mpr (Or.inr ⟨ht.1.trans hst.le, hsp.le⟩))).2.1
  exact (hs.trans_eq hw).not_ge (h.w_nonneg hm.1)

/-- Every non-tip position is on the drift trajectory from its foot. -/
lemma from_foot (hp : p ∈ m.Beach) :
    m.freight.Lives 0 (m.foot p) (p 0) ∧ m.freight.flow 0 (m.foot p) (p 0) = p :=
  ⟨(h.drift_reach hp).lives.symm, m.good.flow_back (h.drift_reach hp).lives⟩

/-! ### Tracing the generators from their feet -/

local notation "q" => fun s => m.line.pos (tx s x)
local notation "τ" => fun s => m.line.pos (tx s x) 0

variable (hx : x ≠ 0)
include hx

lemma run_beach (r : m.Runs (tx t x)) (tp : 0 < t) : q t ∈ m.Beach :=
  ⟨⟨r.mem, (h.eddy hx r).margin.scri⟩, (h.runs_tip hx r).not.mpr tp.ne'⟩

lemma foot_deriv (r : m.Runs (tx t x)) (tp : 0 < t) :
    HasDerivAt (m.foot ∘ q) 0 t := by
  have hb := h.run_beach hx r tp
  have hl := (h.drift_reach hb).lives
  have g := h.eddy hx r
  have hd := (diff_foot hl).hasFDerivAt.comp_hasDerivAt t g.deriv_pos
  have he := foot_wind hl
  have ht := (h.height_pos hb).ne'
  rw [wind_eq ht, g.margin.grad, tx_zero, map_smul, map_smul, smul_eq_zero, smul_eq_zero,
    or_iff_right (inv_ne_zero ht), or_iff_right (mul_ne_zero (neg_ne_zero.mpr tp.ne') g.lam.ne')] at he
  rwa [he] at hd

lemma τ_one : τ 1 = 0 := (h.runs_bottom hx (h.runs_one hx)).mpr rfl

lemma foot_run (r : m.Runs (tx t x)) (tp : 0 < t) : m.foot (q t) = q 1 := by
  have he : m.foot (q t) = m.foot (q 1) :=
    constant (u := m.foot ∘ q) fun s hs =>
      h.foot_deriv hx (r.seg hs) (tp.trans_le (by rw [uIcc_of_ge r.time.2] at hs; exact hs.1))
  rw [he, foot, drift, show q 1 0 = 0 from h.τ_one hx, Evolution.flow_self]

/-- If a tick time is also reached by an incoming drift with the
same foot, the positions agree. Requires a limit at tick zero. -/
lemma meet (hp : p ∈ m.Beach) (hf : q 1 = m.foot p)
    (r : m.Runs (tx t x)) (hle : τ t ≤ p 0) :
    q t = P (τ t) := by
  have rp := h.drift_reach hp
  have eq (s) (rs : m.Runs (tx s x)) (sp : 0 < s) (le : τ s ≤ p 0) :
      q s = P (τ s) := by
    have hi := (h.from_foot (h.run_beach hx rs sp)).2.symm
    rw [h.foot_run hx rs sp, hf] at hi
    have hs : τ s ∈ uIcc (p 0) 0 := mem_uIcc.mpr (Or.inr ⟨h.time_nonneg rs.mem, le⟩)
    exact hi.trans (m.good.flow_flow rp.lives (rp _ hs).1)
  rcases r.time.1.lt_or_eq with tp|tz
  · exact eq t r tp hle
  have hl := (rp (τ t) (mem_uIcc.mpr (Or.inr ⟨h.time_nonneg r.mem, hle⟩))).1
  have c := (h.eddy hx r).deriv_pos.continuousAt
  have ct : Tendsto τ (𝓝[>] t) (𝓝 (τ t)) :=
    ((continuous_apply 0).continuousAt.comp c).continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq c.continuousWithinAt
    ((drift_deriv hl).continuousAt.tendsto.comp ct) ?_
  filter_upwards [Ioo_mem_nhdsGT (tz.symm.trans_lt zero_lt_one)] with s hs
  have rs := r.seg (mem_uIcc.mpr (Or.inr (Ioo_subset_Icc_self hs)))
  exact eq s rs (tz.trans_lt hs.1) (le_trans
    (h.clock hx ((h.runs_iff hx).mp r) ((h.runs_iff hx).mp rs) hs.1).le hle)

/-- Cover the whole incoming drift. -/
lemma over (hp : p ∈ m.Beach) (hf : q 1 = m.foot p) :
    ∃ t ∈ Icc (m.edge x) 1, q t = p := by
  have ge : p 0 ≤ τ (m.edge x) := by
    by_contra! lt
    have r := h.edge_runs hx
    have hs : τ (m.edge x) ∈ Ico 0 (p 0) := ⟨h.time_nonneg r.mem, lt⟩
    have hb : P (τ (m.edge x)) ∈ m.Beach :=
      (h.drift_reach hp _ (mem_uIcc.mpr (Or.inr (Ico_subset_Icc_self hs)))).2
    have e := h.meet hx hp hf r lt.le
    rcases h.edge_end hx with hz|hz
    · exact hb.2 (e ▸ (h.runs_tip hx r).mpr hz)
    · exact h.drift_no_top hp hs (e ▸ hz)
  have le := (h.edge_lt hx).le
  have hc : ContinuousOn τ (Icc (m.edge x) 1) :=
    fun _ hs => (hasDerivAt_pi.mp
      (h.eddy hx ((h.runs_iff hx).mpr hs)).deriv_pos 0).continuousAt.continuousWithinAt
  obtain ⟨s, hs, e⟩ := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.mpr le) (left_mem_Icc.mpr le) hc
    (show p 0 ∈ Icc _ _ from ⟨(h.τ_one hx).le.trans (h.time_nonneg hp.1.1), ge⟩)
  refine ⟨s, hs, ?_⟩
  rw [h.meet hx hp hf ((h.runs_iff hx).mpr hs) e.le, e, drift_self]

omit hx

lemma cover (hp : p ∈ m.Scri) : ∃ c ∈ m.Face, m.line.pos c = p := by
  by_cases ht : m.Tip p
  · obtain ⟨y, hy⟩ := exists_ne (0 : V 3)
    have r := h.edge_runs hy
    have tip := (h.runs_tip hy r).mpr ((h.edge_zero hy).mpr ht.1)
    exact ⟨_, face_tx.mpr ⟨hy, (h.runs_iff hy).mp r⟩, tip.2.trans ht.2.symm⟩
  have hr := h.foot_mem ⟨hp, ht⟩
  have hy := h.rim_ne hr
  obtain ⟨s, hs, he⟩ := h.over hy ⟨hp, ht⟩ ((m.pos_one _).trans (h.rim_eq hr))
  exact ⟨_, face_tx.mpr ⟨hy, hs⟩, he⟩

include hx in
lemma unique_run {s y} (hy : y ≠ 0)
    (r : m.Runs (tx t x)) (r' : m.Runs (tx s y)) (tp : 0 < t)
    (eq : m.line.pos (tx t x) = m.line.pos (tx s y)) : t = s ∧ dir x = dir y := by
  have nt := (h.runs_tip hx r).not.mpr tp.ne'
  rw [eq] at nt
  have sp' := r'.time.1.lt_of_ne (Ne.symm ((h.runs_tip hy r').not.mp nt))
  have ef : m.line.pos (tx 1 x) = m.line.pos (tx 1 y) :=
    (h.foot_run hx r tp).symm.trans ((congrArg m.foot eq).trans (h.foot_run hy r' sp'))
  rw [pos_one, pos_one, h.plot_rim hx, h.plot_rim hy] at ef
  have ed : dir x = dir y := by
    apply smul_right_injective _ h.radius.ne'
    simpa only [sp_tx] using congrArg sp ef
  have es := (h.runs_iff hy).mp r'
  rw [← m.edge_dir, ← ed, m.edge_dir] at es
  refine ⟨(h.clock hx).injOn ((h.runs_iff hx).mp r) es ?_, ed⟩
  have seed : m.f.start m.sl x = m.f.start m.sl y := by
    simp only [Rig.start, Sleeve.rim_eq, ed]
  have state : m.line.state (tx s x) = m.line.state (tx s y) := by
    simp only [line, Rig.state_tx, seed]
  exact congrFun (eq.trans (congrArg Prod.fst state.symm)) 0

lemma face_run {c} (hc : c ∈ m.Face) : m.Runs (tx (c 0) (sp c)) :=
  (h.runs_iff hc.1).mpr hc.2

theorem coast : m.Coast k where
  edge_nonneg hx := (h.edge_runs hx).time.1
  edge_lt := h.edge_lt
  edge_zero := h.edge_zero
  edge_cd := h.cd_edge
  runs {c} hx := by rw [← tx_sp c, face_tx, h.runs_iff hx, and_iff_right hx]
  margin hc := by
    simpa only [tx_sp] using (h.eddy hc.1 (h.face_run hc)).margin_near
  mem hc := by simpa only [tx_sp] using (h.face_run hc).mem
  tip hc := by simpa only [tx_sp] using h.runs_tip hc.1 (h.face_run hc)
  top hc := by simpa only [tx_sp] using h.runs_top hc.1 (h.face_run hc)
  bottom hc := by simpa only [tx_sp] using h.runs_bottom hc.1 (h.face_run hc)
  cover hp hz := h.cover ⟨hp, hz⟩
  unique hc hd tp eq :=
    h.unique_run hc.1 hd.1 (h.face_run hc) (h.face_run hd) tp (by rwa [tx_sp, tx_sp])

end Valid
end Model

theorem coastAPI : CoastAPI where
  coast := Model.Valid.coast

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.coastAPI

/-! ### Padding -/

lemma Sleeve.eventually_collar {l : Sleeve} {P : V 4 → Prop}
    (h : ∀ x, x ≠ 0 → ∀ᶠ q in 𝓝 (l.rim x), P q) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ l.Collar δ, P q := by
  let K := (txCLE 3) '' (Icc (l.early - 1) (l.early + 1) ×ˢ {x | rad x ≤ 2})
  have hc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_rad_le 2)).image (txCLE 3).continuous
  let cost (q : V 4) := max |q 0 - l.early| |zed q|
  have cont : Continuous cost :=
    ((continuous_apply 0).sub continuous_const).abs.max continuous_zed.abs
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ K, cost q < δ → P q := by
    refine hc.eventually_forall_of_forall_eventually fun q _ => ?_
    rcases lt_or_ge 0 (cost q) with hp|hz
    · exact (continuousAt_fst.eventually_lt (cont.continuousAt.comp continuousAt_snd) hp).mono
        fun _ hlt hw => (hlt.not_gt hw).elim
    simp only [cost, max_le_iff, abs_nonpos_iff, sub_eq_zero] at hz
    have hx : sp q ≠ 0 := rad_pos_iff.mp (by rw [sub_eq_zero.mp hz.2]; norm_num)
    have e : l.rim (sp q) = q := by rw [rim, ← hz.2, ← hz.1, plot_zed]
    have hw := h _ hx
    rw [e] at hw
    exact (continuousAt_snd.eventually hw).mono fun _ hs _ => hs
  filter_upwards [he, gt_mem_nhds zero_lt_one] with δ hd (small : δ < 1)
  intro q hq
  refine hd q ⟨(q 0, sp q), ⟨?_, ?_⟩, tx_sp q⟩ (max_lt hq.1 hq.2)
  · change q 0 ∈ Icc _ _
    obtain ⟨ha, hb⟩ := abs_lt.mp (hq.1.trans small)
    constructor <;> linarith only [ha,hb]
  · change rad (sp q) ≤ 2
    have hq' : rad (sp q) - 1 < 1 := (abs_lt.mp hq.2).2.trans small
    linarith only [hq']

namespace Model

variable {m : Model} {k : ℕ∞ω} {ρ : ℝ}

lemma Coast.eventually_arcs (co : m.Coast k) {Q : V 4 → Prop}
    (hom : ∀ r, 0 < r → ∀ c, Q (stretch r c) → Q c)
    (h : ∀ c ∈ m.Face, ∀ᶠ d in 𝓝 c, Q d) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ c ∈ m.Arcs δ, Q c := by
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x : V 3, rad x = 1 →
      ∀ t ∈ uIcc (m.edge x - δ) (1 + δ), Q (tx t x) := by
    refine (isCompact_rad_eq 1).eventually_forall_of_forall_eventually fun x (hx : rad x = 1) => ?_
    have ne : x ≠ 0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
    have hc : ContinuousAt (fun z : ℝ × V 3 => m.edge z.2 - z.1) (0, x) :=
      ((co.edge_cd ne).continuousAt.comp (x := ((0 : ℝ), x)) (f := Prod.snd)
        continuousAt_snd).sub continuousAt_fst
    have hc' : ContinuousAt (fun z : ℝ × V 3 => 1 + z.1) (0, x) :=
      continuousAt_const.add continuousAt_fst
    refine Evolution.eventually_uIcc hc hc' ?_
    dsimp only
    rw [sub_zero, add_zero, uIcc_of_le (co.edge_lt ne).le]
    intro t ht
    rw [← nhds_prod_eq]
    exact (continuousAt_snd.tx continuousAt_fst.snd).eventually (h _ (face_tx.mpr ⟨ne, ht⟩))
  filter_upwards [he] with δ hδ
  intro c hc
  apply hom _ (inv_pos.mpr (rad_pos_iff.mpr hc.1))
  exact hδ _ (rad_dir hc.1) _ (by rw [edge_dir]; exact Icc_subset_uIcc (Ioo_subset_Icc_self hc.2))

lemma Valid.pad (h : m.Valid k) (hr : 0 < ρ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), m.Pad k ρ δ := by
  let Q c :=
    m.f.Lives m.sl c ∧ 0 < m.line.lam c ∧ m.line.pos c ∈ interior (m.Room ρ) ∧
      ∀ᶠ p in 𝓝 (m.line.pos c), m.f.Exact k p
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ c ∈ m.Arcs δ, Q c := by
    refine h.coast.eventually_arcs (fun r rp c => ?_) (fun c hc => ?_)
    · simp only [Q, m.f.lives_stretch _ rp, m.lam_stretch rp, m.pos_stretch rp, imp_self]
    · have hw := h.coast.margin hc
      have g := hw.self_of_nhds
      have hm := h.coast.mem hc
      have hi := h.interior_room hm g.scri hr
      filter_upwards [hw, g.cd_pos.continuousAt.eventually
        ((isOpen_interior.eventually_mem hi).and (h.exact_ hm).eventually_nhds)]
        with d hd hi'
      exact ⟨hd.lives, hd.lam, hi'⟩
  have hs : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ m.sl.Collar δ,
      m.sl.map q ∈ interior (m.Room ρ) ∧ m.f.Exact k (m.sl.map q) ∧
        m.sl.Gauge m.f k q ∧ m.sl.Still m.f q := by
    refine Sleeve.eventually_collar (fun x hx => ?_)
    have hm := h.mem_rim hx
    have hi := h.interior_room (h.rim_mem hm) (h.rim_Ω hm) hr
    filter_upwards [h.sleeve hx, (h.gauge hx).cd_map.continuousAt.eventually
      ((isOpen_interior.eventually_mem hi).and (h.exact_ (h.rim_mem hm)))]
      with q hq e
    exact ⟨e.1, e.2, hq⟩
  have small : (0 : ℝ) < 1/10 := by norm_num
  filter_upwards [Ioo_mem_nhdsGT hr, Ioo_mem_nhdsGT small,
    he.filter_mono nhdsWithin_le_nhds, hs.filter_mono nhdsWithin_le_nhds] with δ rp ht hw hk
  refine ⟨rp.1, rp.2, ht.2, ?_, fun hc => (hw _ hc).2.2.2, fun hc => (hw _ hc).2.2.1, fun hq => hk _ hq⟩
  intro c hc
  rw [← tx_sp c]
  have g t (ht : t ∈ uIcc 1 (c 0)) :=
    hw _ (h.coast.arcs_seg (t := t) rp.1 hc (by rw [uIcc_comm]; exact ht))
  exact Eddy.margin ⟨h, hc.1, (g _ right_mem_uIcc).1, fun _ hs => (g _ hs).2.1,
    fun _ hs => (g _ hs).2.2.2⟩

end Model

theorem padAPI : PadAPI where
  pad := Model.Valid.pad

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.padAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
