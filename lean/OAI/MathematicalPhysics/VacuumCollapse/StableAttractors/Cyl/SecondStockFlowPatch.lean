module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv -- internal
import Mathlib.Analysis.Calculus.FDeriv.Measurable -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Gronwall -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FloatPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform

-- internal

/-!
# A small primitive criterion for convergence of linearized direction flow

Used in Stock and Carve. On patches, the phase-space Jacobian of the
direction vector field is allowed a large error in its lower-left block,
provided that error admits a small primitive along rays. An L¹ error is
allowed by introducing a continuous nonnegative weight w of bounded
integrals on bounded intervals; convergence to zero means after division
by 1+w.

The proof estimates the linearized flow after subtracting a triangular
correction (the patch times spatial displacement, in the momentum slot).
This has derivative governed by the corrected coefficients: there is no
dangerous product "patch times material derivative of patch" by triangularity.
On intervals whose standard image is in one good patch, we get convergence
by a direct Grönwall argument with L¹-small errors, comparing against the
linearization at the limit evaluated at actual recentered times, even for
infinitesimal lengths. We chain patches by connectedness. Finally we recover
log frequency variation from rate, using the same stability lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false
open scoped Accelerate FastAdditive
public section

noncomputable section

open Filter Topology Set Ray

@[expose] section

abbrev FlowPatch := ℝ × Phase 3 → Mat 3

/-- Material derivative on rays. -/
def FlowPatch.dot (B : FlowPatch) (g : GField) (t : ℝ) (z : Phase 3) : Mat 3 :=
  fderiv ℝ B (t, z) (1, drhs g t z)

/-- Corrected linear coefficient. -/
def FlowPatch.res (B : FlowPatch) (g : GField) (t : ℝ) (z v : Phase 3) : Phase 3 :=
  fderiv ℝ (drhs g t) z v - (0, (B.dot g t z).mv v.1)

structure FlowPatch.Budget (c : ℋ ℝ) (w : ℋ (ℝ → ℝ)) : Prop where
  continuous : Ev (Continuous w)
  nonneg : Ev (∀ t, 0 ≤ w t)
  bound (a b : ℝ) (_ : a ≤ b) : ∃ M : ℝ, Ev ((∫ t in c+a..c+b, w t) ≤ M)

def FlowPatch.Good (B : ℋ FlowPatch) (g : ℋ GField) (c : ℋ ℝ) (g₀ : GField)
    (w : ℋ (ℝ → ℝ)) (p : ℝ × Phase 3) : Prop :=
  ∀ (t : ℋ ℝ) (z : ℋ (Phase 3)), Cv (t-c) p.1 → Cv z p.2 →
  Ev (freq z = 1 ∧ z.1 ∈ ball 1) →
    Cv (drhs g t z) (drhs g₀ p.1 p.2) ∧
    Ev (DifferentiableAt ℝ B (t, z)) ∧ Cv (B (t, z)) 0 ∧
      ∀ v : Phase 3,
        Cv ((1 + w t)⁻¹ • (B.res g t z v - fderiv ℝ (drhs g₀ p.1) p.2 v)) 0

end

-- begin internal

open Function MeasureTheory

/-! ## Grönwall with L¹-budget errors -/

section
variable {c t u : ℋ ℝ} {t₀ u₀ : ℝ} {w : ℋ (ℝ → ℝ)}

private lemma left_ev : Ev (t ∈ uIcc t u) := by evt []; exact left_mem_uIcc

private lemma right_ev : Ev (u ∈ uIcc t u) := by evt []; exact right_mem_uIcc

private lemma inv_limit (hw : FlowPatch.Budget c w) (v : ℋ ℝ) :
    ∃ a : ℝ, Cv (1+w v)⁻¹ a := by
  obtain ⟨a, _, ha⟩ := exists_cv_mem (isCompact_Icc (a := 0) (b := 1)) (x := (1+w v)⁻¹) (by
    evt [hw.nonneg] with h
    have hp : 1 ≤ 1+w v := le_add_of_nonneg_right (h v)
    exact ⟨inv_nonneg.mpr (zero_le_one.trans hp), inv_le_one_of_one_le₀ hp⟩)
  exact ⟨a, ha⟩

private lemma mass (hw : FlowPatch.Budget c w)
    (ht : Cv (t-c) t₀) (hu : Cv (u-c) u₀) :
    ∃ C : ℝ, 0 ≤ C ∧ Ev ((∫ v in uIcc t u, (1+w v)) ≤ C) := by
  obtain ⟨a, ha⟩ := exists_lt (min t₀ u₀)
  obtain ⟨b, hb⟩ := exists_gt (max t₀ u₀)
  obtain ⟨hat, hau⟩ := lt_min_iff.mp ha
  obtain ⟨htb, hub⟩ := max_lt_iff.mp hb
  obtain ⟨M, hM⟩ := hw.bound a b (hat.trans htb).le
  refine ⟨max (b-a+M) 0, le_max_right .., ?_⟩
  evt [hM, hw.nonneg, hw.continuous, ht.ev (Ioo_mem_nhds hat htb), hu.ev (Ioo_mem_nhds hau hub)]
    with hM nn cont ht hu
  have mem {x} (h : x-c ∈ Ioo a b) : x ∈ Icc (c+a) (c+b) :=
    ⟨(lt_sub_iff_add_lt'.mp h.1).le, (sub_lt_iff_lt_add'.mp h.2).le⟩
  have sub := ordConnected_Icc.uIcc_subset (mem ht) (mem hu)
  have cab := (mem ht).1.trans (mem ht).2
  refine (setIntegral_mono_set ((continuous_const.add cont).continuousOn.integrableOn_Icc)
    (Eventually.of_forall fun _ => add_nonneg zero_le_one (nn _))
    (Eventually.of_forall fun _ hx => sub hx)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le cab,
    intervalIntegral.integral_add intervalIntegrable_const (cont.intervalIntegrable ..),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_add_left_eq_sub]
  exact le_max_of_le_left (by gcongr)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma estimate
    {y : ℝ → E} {s r L W δ : ℝ} {p : ℝ → ℝ}
    (hc : Continuous p) (hn : ∀ v, 0 < p v) (hm : (∫ v in uIcc s r, p v) ≤ W)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hw : 0 ≤ W) (hi : ‖y s‖ ≤ δ)
    (h : ∀ v ∈ uIcc s r, DifferentiableAt ℝ y v ∧ ∃ A : E →L[ℝ] E, ‖A‖ ≤ L ∧
      ‖(p v)⁻¹ • deriv y v - A (y v)‖ ≤ δ) :
    ‖y r‖ ≤ (δ + δ * W) * Real.exp (L * W) := by
  have b v (hv : v ∈ uIcc s r) :
      ‖deriv y v‖ ≤ L * p v * ‖y v‖ + δ * p v := by
    obtain ⟨A, ha, he⟩ := (h v hv).2
    have a := (norm_le_norm_sub_add _ _).trans (add_le_add he
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hn v).le),
      inv_mul_le_iff₀ (hn v)] at a
    exact a.trans_eq (by ring)
  have cy : ContinuousOn y (uIcc s r) :=
    fun v hv => (h v hv).1.continuousAt.continuousWithinAt
  have c : ContinuousOn (fun v => L * p v * ‖y v‖ + δ * p v) (uIcc s r) := by fun_prop
  have i : IntervalIntegrable (deriv y) volume s r := by
    refine c.intervalIntegrable.mono_fun (stronglyMeasurable_deriv y).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    exact (b v (uIoc_subset_uIcc hv)).trans (le_abs_self _)
  refine (Ode.gronwall_norm (fun v hv => (h v hv).1.hasDerivAt.hasDerivWithinAt)
    i ((hc.const_mul L).intervalIntegrable ..) (fun v _ => mul_nonneg hL (hn v).le)
    ((hc.const_mul δ).intervalIntegrable ..) (fun v _ => mul_nonneg hδ (hn v).le) b).trans ?_
  rw [integral_const_mul, integral_const_mul]
  gcongr

private lemma cv_err
    (hw : FlowPatch.Budget c w)
    (ht : Cv (t-c) t₀) (hu : Cv (u-c) u₀)
    {y : ℋ (ℝ → E)} (hi : Cv (y t) 0)
    (A : ℋ (ℝ → E →L[ℝ] E))
    (h : ∀ v : ℋ ℝ, Ev (v ∈ uIcc t u) →
      Ev (DifferentiableAt ℝ y v) ∧ (∃ B, Cv (A v) B) ∧
        Cv ((1+w v)⁻¹ • deriv y v - A v (y v)) 0) :
    Cv (y u) 0 := by
  obtain ⟨W, nn, hm⟩ := mass hw ht hu
  obtain ⟨M, hM, hK⟩ := Gauge.Dom.uniform_ordinary_one (x := A)
    (p := fun v => v ∈ uIcc t u) (fun v hv => (h v hv).2.1.choose_spec.dom)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ct : Continuous (fun δ => (δ + δ * W) * Real.exp (M * W)) := by fun_prop
  obtain ⟨δ, hδ, ok⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    (ct.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hε)))).exists
  have hb : Ev (∀ v ∈ uIcc t u, DifferentiableAt ℝ y v ∧
      ‖(1+w v)⁻¹ • deriv y v - A v (y v)‖ < δ) := by
    refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => Ev.and_iff.mpr ⟨(h v hv).1, ?_⟩
    exact Cv.ev (h v hv).2.2.norm (gt_mem_nhds (by rwa [norm_zero]))
  change Ev _
  evt [hm, hw.nonneg, hw.continuous, hK, hb, Cv.ev hi.norm (gt_mem_nhds (by simpa using hδ))]
    with m n ct hK hb init
  rw [dist_zero_right]
  refine (estimate (continuous_const.add ct)
    (fun v => add_pos_of_pos_of_nonneg zero_lt_one (n v)) m
    hM.le hδ.le nn init.le ?_).trans_lt ok
  exact fun v hv => ⟨(hb v hv).1, A v, hK v hv, (hb v hv).2.le⟩

private def COne (y : ℝ → E) (a : ℝ) (d : E) : Prop :=
  HasDerivAt y d a ∧ (∀ᶠ v in 𝓝 a, DifferentiableAt ℝ y v) ∧ ContinuousAt (deriv y) a

/-- Stability on a bounded interval. Derivative divided by 1+w equals A times the
state, plus a source; A and source converge pointwise in the nonstandard sense as
compatible with this equation and with y₀. The actual limit of (1+w)⁻¹ (at a given
hyperreal time) may be zero. -/
private lemma stable
    (hw : FlowPatch.Budget c w)
    (ht : Cv (t-c) t₀) (hu : Cv (u-c) u₀)
    {y : ℋ (ℝ → E)} {y₀ : ℝ → E} (hi : Cv (y t) (y₀ t₀))
    (A : ℋ (ℝ → E →L[ℝ] E))
    (h : ∀ v : ℋ ℝ, Ev (v ∈ uIcc t u) → ∀ v₀ ∈ uIcc t₀ u₀, Cv (v-c) v₀ →
      Ev (DifferentiableAt ℝ y v) ∧ ∃ d, COne y₀ v₀ d ∧
      ∀ a : ℝ, Cv (1+w v)⁻¹ a →
        ∃ L, Cv (A v) L ∧ Cv ((1+w v)⁻¹ • deriv y v - A v (y v)) (a • d - L (y₀ v₀))) :
    Cv (y u) (y₀ u₀) := by
  let e : ℋ (ℝ → E) := fun v => y v - y₀ (v-c)
  have ct := (h t left_ev _ left_mem_uIcc ht).2.choose_spec.1.1.continuousAt
  have cu := (h u right_ev _ right_mem_uIcc hu).2.choose_spec.1.1.continuousAt
  suffices ce : Cv (e u) 0 by simpa [e] using ce.add (hu.post cu)
  refine cv_err hw ht hu (by simpa [e] using hi.sub (ht.post ct)) A fun v hv => ?_
  obtain ⟨v₀, hv₀, cv⟩ := (FloatPath.Window.mk ht hu).extract hv
  obtain ⟨hd, d, hd₀, lin⟩ := h v hv v₀ hv₀ cv
  obtain ⟨a, ca⟩ := inv_limit hw v
  obtain ⟨L, cL, val⟩ := lin a ca
  have dy : Ev (HasDerivAt e (deriv y v - deriv y₀ (v-c)) v) := by
    evt [hd, cv.ev hd₀.2.1] with h1 h2
    apply h1.hasDerivAt.sub
    exact h2.hasDerivAt.comp_sub_const v c
  refine ⟨dy.mono (fun f => f.differentiableAt), ⟨L, cL⟩, ?_⟩
  have b := cv.post hd₀.2.2
  rw [hd₀.1.deriv] at b
  have s := val.sub ((ca.smul b).sub (cL.clm_apply (cv.post hd₀.1.continuousAt)))
  rw [sub_self] at s
  refine Cv.congr_ev s ?_
  evt [dy] with dy
  rw [dy.deriv, smul_sub]
  simp only [e, map_sub]
  abel

end

/-! ## Induction on standard parts of times -/

section
variable {c t u : ℋ ℝ} {t₀ u₀ : ℝ}

private def Time (c t u v : ℋ ℝ) (v₀ : ℝ) : Prop :=
  Ev (v ∈ uIcc t u) ∧ Cv (v-c) v₀

private lemma time_induction (ht : Cv (t-c) t₀) (hu : Cv (u-c) u₀)
    {P : (ℋ ℝ) → ℝ → Prop} (init : P t t₀)
    (step : ∀ a ∈ uIcc t₀ u₀, ∃ S, S ⊆ uIcc t₀ u₀ ∧ S ∈ 𝓝[uIcc t₀ u₀] a ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ v r : ℋ ℝ, Time c t u v x → Time c t u r y → P v x → P r y) :
    P u u₀ := by
  let Q a := ∀ v : ℋ ℝ, Time c t u v a → P v a
  have qi : Q t₀ := by
    obtain ⟨S, _, hS, h⟩ := step t₀ left_mem_uIcc
    have m := mem_of_mem_nhdsWithin left_mem_uIcc hS
    exact fun v hv => h t₀ m t₀ m t v ⟨left_ev, ht⟩ hv init
  suffices Q u₀ from this u ⟨right_ev, hu⟩
  refine propagate ordConnected_uIcc left_mem_uIcc right_mem_uIcc qi fun a ha => ?_
  obtain ⟨S, sub, hS, h⟩ := step a ha
  have k x (hx : x ∈ S) y (hy : y ∈ S) (q : Q x) : Q y := by
    obtain ⟨v, hv⟩ := (FloatPath.Window.mk ht hu).pull (sub hx)
    exact fun r hr => h x hx y hy v r hv hr (q v hv)
  have m := mem_of_mem_nhdsWithin ha hS
  filter_upwards [hS] with b hb
  exact ⟨k a m b hb, k b hb a m⟩

end

/-! ## Two variational equations

We vary initial time and phase only; the
variation of final time can be added back algebraically. -/

private def logF (g : GField) (p : ℝ × ℝ × Phase 3) := Real.log (factor g p.1 p.2.1 p.2.2)

private def logVar (g : GField) (t u : ℝ) (z : Phase 3) (τ σ : ℝ) (v : Phase 3) :=
  fderiv ℝ (logF g) (t, u, z) (τ, σ, v)

section
variable {g : GField} {t u : ℝ} {z : Phase 3}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma last {F : ℝ × ℝ × Phase 3 → E}
    (hf : CAt 1 F (t, u, z)) {w : E} (hw : HasDerivAt (fun a => F (t, a, z)) w u)
    (τ σ : ℝ) (v : Phase 3) :
    fderiv ℝ F (t, u, z) (τ, σ, v) = fderiv ℝ F (t, u, z) (τ, 0, v) + σ • w := by
  have e := (variation (fun a => (t, a, z)) u 1).trans (Moves.of_diff hf.diff1)
  have ew : fderiv ℝ F (t, u, z) (0, 1, 0) = w :=
    e.velocity.symm.trans (Moves.of_deriv hw).velocity
  rw [← ew, ← map_smul, ← map_add]
  simp [Prod.mk_add_mk]

variable (τ : ℝ) (v : Phase 3) (h : Flows g 0 t u z)
include h

private lemma ev_end : ∀ᶠ r in 𝓝 u, Flows g 0 t r z := by
  exact (show ContinuousAt (fun r => (t, r, z)) u by fun_prop).eventually
    (p := fun q => Flows g 0 q.1 q.2.1 q.2.2) h.eventually

private lemma log_reg : CAt 1 (logF g) (t, u, z) :=
  h.factor_reg.log h.factor_pos.ne'

private lemma last_dir (σ : ℝ) :
    dflowVar g t u z τ σ v =
      dflowVar g t u z τ 0 v + σ • drhs g u (dflow g t u z) :=
  last h.dreg h.deriv_dflow τ σ v

private lemma last_log (σ : ℝ) :
    logVar g t u z τ σ v =
      logVar g t u z τ 0 v + σ • rate g u (dflow g t u z) :=
  last (log_reg h) h.deriv_logFactor τ σ v

private lemma first_dir :
    dflowVar g t t z τ 0 v =
      fderiv ℝ dir z v - τ • drhs g t (dflow g t t z) := by
  have f := h.mono left_mem_uIcc
  rw [eq_sub_iff_add_eq, ← last_dir _ _ f]
  have i := ((variation (fun p => (p.1, p.1, p.2)) (t, z) (τ, v)).trans
    (Moves.of_diff f.dreg.diff1)).congr (g := fun p => dir p.2)
    (by simp [dflow_self])
  have j := ((variation (fun p => p.2) (t, z) (τ, v)).trans
    (Moves.of_diff (diff_dir h.ne_start))).velocity
  dsimp only [Function.comp_def] at j
  exact i.velocity.symm.trans j

private lemma first_log :
    logVar g t t z τ 0 v = 0 - τ • rate g t (dflow g t t z) := by
  have f := h.mono left_mem_uIcc
  rw [eq_sub_iff_add_eq, ← last_log _ _ f]
  have i := ((variation (fun p => (p.1, p.1, p.2)) (t, z) (τ, v)).trans
    (Moves.of_diff (log_reg f).diff1)).congr (g := fun _ => 0) (by
      have a : ContinuousAt (fun p => p.2.2) (t, z) := by fun_prop
      filter_upwards [a.eventually_ne h.ne_start] with p hp
      simp [logF, factor_self hp])
  exact i.velocity.symm.trans (by simp)

private lemma variation_c1 (f : ℝ → E)
    (F : ℝ → Phase 3 → E)
    (hf : CAt 1 (uncurry F) (u, dflow g t u z))
    (hd : ∀ r : ℝ, Flows g 0 t r z →
      HasDerivAt f (fderiv ℝ (uncurry F) (r, dflow g t r z) (0, dflowVar g t r z τ 0 v)) r) :
    COne f u (fderiv ℝ (F u) (dflow g t u z) (dflowVar g t u z τ 0 v)) := by
  rw [show fderiv ℝ (F u) _ _ = _ from fderiv_right hf.diff1 _]
  refine ⟨hd u h, (ev_end h).mono fun r hr => (hd r hr).differentiableAt, ?_⟩
  have c := continuousAt_id.prodMk h.deriv_dflow.continuousAt
  have a := (hf.continuousAt_fderiv (by simp)).comp
    (f := fun r => (r, dflow g t r z)) (x := u) c
  have cy := (h.derd_dflow (τ, 0, v)).continuousAt
  exact (a.clm_apply (continuousAt_const.prodMk cy)).congr
    ((ev_end h).mono fun r hr => (hd r hr).deriv.symm)

private lemma deriv_dir :
    COne (fun r => dflowVar g t r z τ 0 v) u
      (fderiv ℝ (drhs g u) (dflow g t u z) (dflowVar g t u z τ 0 v)) :=
  variation_c1 τ v h _ (drhs g) (drhs_reg h.dgood.metric h.ne_dflow)
    (fun _ hr => hr.derd_dflow (τ, 0, v))

private lemma deriv_log :
    COne (fun r => logVar g t r z τ 0 v) u
      (fderiv ℝ (rate g u) (dflow g t u z) (dflowVar g t u z τ 0 v)) :=
  variation_c1 τ v h _ (rate g) (rate_reg h.dgood.metric h.ne_dflow)
    (fun _ hr => hr.derd_logFactor (τ, 0, v))

end

/-! ## Triangular change of frame -/

open ContinuousLinearMap

private lemma scaled {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℋ (E →L[ℝ] F)} {A₀ : E →L[ℝ] F} {r : ℋ ℝ} {a : ℝ} (hr : Cv r a)
    (h : ∀ x : E, Cv (r • (A x - A₀ x)) 0) :
    Cv (r • A) (a • A₀) := by
  have val x : Cv ((r • A) x) ((a • A₀) x) := by
    simpa [smul_sub] using (h x).add (hr.smul (cv_const (a := A₀ x)))
  rw [← funext fun [Cur] => sum_columnL (r • A), ← sum_columnL (a • A₀)]
  exact tendsto_finsetSum _ fun i _ => (val _).post (columnL E F i).continuous.continuousAt

private def block : Mat 3 →L[ℝ] Phase 3 →L[ℝ] Phase 3 :=
  compL ℝ _ _ _ (inr ℝ _ _) ∘L (compL ℝ (Phase 3) (X 3) (X 3)).flip (fst ℝ _ _) ∘L
    Mat.clmEquiv.toContinuousLinearMap

private def down (M : Mat 3) := ContinuousLinearMap.id ℝ (Phase 3) - block M

private def up (M : Mat 3) := ContinuousLinearMap.id ℝ (Phase 3) + block M

private def resL (B : FlowPatch) (g : GField) (r : ℝ) (z : Phase 3) :=
  fderiv ℝ (drhs g r) z - block (B.dot g r z)

private def coeff (B : FlowPatch) (g : GField) (r : ℝ) (z : Phase 3) (a : ℝ) :=
  down (B (r, z)) ∘L (a • resL B g r z) ∘L up (B (r, z))

private lemma sq (M N : Mat 3) (v : Phase 3) : block M (block N v) = 0 := by simp [block]

private lemma up_down (M : Mat 3) (v : Phase 3) : up M (down M v) = v := by
  simp [up, down, sq]

private lemma corrected {B : FlowPatch} {g : GField} {r : ℝ} {x y : ℝ → Phase 3}
    (hx : HasDerivAt x (drhs g r (x r)) r)
    (hy : HasDerivAt y (fderiv ℝ (drhs g r) (x r) (y r)) r)
    (hb : DifferentiableAt ℝ B (r, x r)) (a : ℝ) :
    let z := fun s => down (B (s, x s)) (y s)
    DifferentiableAt ℝ z r ∧ a • deriv z r = coeff B g r (x r) a (z r) := by
  have d : HasDerivAt (fun s => B (s, x s)) (B.dot g r (x r)) r :=
    hb.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk hx)
  have e := hy.sub ((block.hasFDerivAt.comp_hasDerivAt r d).clm_apply hy)
  refine ⟨e.differentiableAt, (congrArg (a • ·) e.deriv).trans ?_⟩
  simp only [coeff, ContinuousLinearMap.comp_apply, up_down, smul_apply, map_smul]
  simp [down, resL, sq, sub_add_eq_sub_sub]

private lemma cv_frames {M : ℋ (Mat 3)} (h : Cv M 0) :
    let ident := ContinuousLinearMap.id ℝ (Phase 3)
    Cv (down M) ident ∧ Cv (up M) ident := by
  have b := h.post block.continuous.continuousAt
  rw [map_zero] at b
  intro ident
  have c : Cv ident ident := cv_const
  exact ⟨sub_zero ident ▸ c.sub b, add_zero ident ▸ c.add b⟩

private lemma cv_down {M : ℋ (Mat 3)} {v : ℋ (Phase 3)} {v₀ : Phase 3} (h : Cv M 0) :
    Cv (down M v) v₀ ↔ Cv v v₀ := by
  constructor
  · intro cv
    simpa only [up_down] using! (cv_frames h).2.clm_apply cv
  · exact fun cv => (cv_frames h).1.clm_apply cv

private lemma cv_coeff {B : ℋ FlowPatch} {g : ℋ GField} {r k : ℋ ℝ}
    {z : ℋ (Phase 3)} (D : Phase 3 →L[ℝ] Phase 3) {a : ℝ}
    (hb : Cv (B (r, z)) 0)
    (hd : ∀ x, Cv (k • (B.res g r z x - D x)) 0) (ha : Cv k a) :
    Cv (coeff B g r z k) (a • D) := by
  have hc : Cv (k • resL B g r z) (a • D) := scaled ha hd
  have frames := cv_frames hb
  exact Cv.post (f := fun p => p.1 ∘L p.2.1 ∘L p.2.2)
    (frames.1.prodMk_nhds (hc.prodMk_nhds frames.2)) (by fun_prop)

/-! ## Applying patches along rays -/

section
variable {g : ℋ GField} {c : ℋ ℝ} {g₀ : GField} {D : Set (ℝ × Phase 3)}
  {t u : ℋ ℝ} {t₀ u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3} {w : ℋ (ℝ → ℝ)}
  (hr : RayCmp g c g₀) (hw : FlowPatch.Budget c w)
  (ht : Cv (t-c) t₀) (hu : Cv (u-c) u₀) (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
  (hs : Ev (Segment g t u z (tube 1)))

include hs in
private lemma sub {r : ℋ ℝ} (h : Ev (r ∈ uIcc t u)) :
    Ev (Segment g t r z (tube 1)) := by
  evt [hs, h] with hs h
  exact hs.mono h

include hs in
private lemma unit :
    Ev (freq (dflow g t u z) = 1 ∧ (dflow g t u z).1 ∈ ball 1) := by
  evt [hs] with hs
  refine ⟨hs.flows.freq_dflow, ?_⟩
  change len (flow g 0 t u z).1 ≤ 1
  simpa [tube, rad, Ray.event] using hs.stays u right_mem_uIcc

include hz hn in
private lemma dir_var {v : ℋ (Phase 3)} {v₀ : Phase 3} (hv : Cv v v₀) :
    Cv (fderiv ℝ dir z v) (fderiv ℝ dir z₀ v₀) :=
  (hz.post ((dir_reg hn).continuousAt_fderiv (by simp))).clm_apply hv

variable {τ σ : ℋ ℝ} {τ₀ σ₀ : ℝ} {v : ℋ (Phase 3)} {v₀ : Phase 3}
include hr hw ht hz hn hs

/-- Transfer convergence across one good patch. -/
private lemma step {B : ℋ FlowPatch} {r s : ℋ ℝ} {a b : ℝ}
    (ha : Time c t u r a) (hb : Time c t u s b)
    (hp : ∀ q ∈ uIcc a b, FlowPatch.Good B g c g₀ w (q, dflow g₀ t₀ q z₀))
    (ini : Cv (dflowVar g t r z τ 0 v) (dflowVar g₀ t₀ a z₀ τ₀ 0 v₀)) :
    Cv (dflowVar g t s z τ 0 v) (dflowVar g₀ t₀ b z₀ τ₀ 0 v₀) := by
  let x : ℋ (ℝ → Phase 3) := fun l => dflow g t l z
  let y : ℋ (ℝ → Phase 3) := fun l => down (B (l, x l)) (dflowVar g t l z τ 0 v)
  let y₀ (q : ℝ) := dflowVar g₀ t₀ q z₀ τ₀ 0 v₀
  let A : ℋ (ℝ → Phase 3 →L[ℝ] Phase 3) := fun l => coeff B g l (x l) (1+w l)⁻¹
  have small (l : ℋ ℝ) {q} (hq : q ∈ uIcc a b) (hl : Time c t u l q) :
      Cv (B (l, x l)) 0 := by
    have f := sub hs hl.1
    exact (hp q hq l _ hl.2 (hr.segment_full ht hl.2 hz hn f).2.2.1 (unit f)).2.2.1
  have i : Cv (y r) (y₀ a) := (cv_down (small r left_mem_uIcc ha)).mpr ini
  refine (cv_down (small s right_mem_uIcc hb)).mp
    (stable hw ha.2 hb.2 (y := y) (y₀ := y₀) i A ?_)
  intro l hl q hq cl
  have f : Ev (Segment g t l z (tube 1)) := by
    apply sub hs
    evt [ha.1, hb.1, hl] with ar bs hl
    exact uIcc_subset_uIcc ar bs hl
  obtain ⟨f₀, _, cx, _⟩ := hr.segment_full ht cl hz hn f
  obtain ⟨_, d, sm, close⟩ := hp q hq l _ cl cx (unit f)
  have e : Ev (DifferentiableAt ℝ y l ∧ (1+w l)⁻¹ • deriv y l = A l (y l)) := by
    evt [d, f] with d f
    exact corrected f.flows.deriv_dflow (deriv_dir τ v f.flows).1 d _
  let L := fderiv ℝ (drhs g₀ q) (dflow g₀ t₀ q z₀)
  refine ⟨(Ev.and_iff.mp e).1, L (y₀ q), deriv_dir τ₀ v₀ f₀.flows, fun k ck =>
    ⟨k • L, cv_coeff L sm close ck, ?_⟩⟩
  rw [smul_apply, sub_self]
  refine cv_const.congr_ev ?_
  evt [e] with e
  rw [e.2, sub_self]

include hu in
private lemma patched_variation
    (hp : ∀ p ∈ D, ∃ B : ℋ FlowPatch, ∀ᶠ q in 𝓝[D] p, FlowPatch.Good B g c g₀ w q)
    (hD : ∀ a ∈ uIcc t₀ u₀, (a, dflow g₀ t₀ a z₀) ∈ D)
    (hτ : Cv τ τ₀) (hσ : Cv σ σ₀) (hv : Cv v v₀) :
    Cv (dflowVar g t u z τ σ v) (dflowVar g₀ t₀ u₀ z₀ τ₀ σ₀ v₀) := by
  have f₀ := (hr.segment_full ht hu hz hn hs).1.flows
  have rhs_cv (r : ℋ ℝ) {a} (ha : a ∈ uIcc t₀ u₀) (mr : Ev (r ∈ uIcc t u)) (cr : Cv (r-c) a) :
      Cv (drhs g r (dflow g t r z)) (drhs g₀ a (dflow g₀ t₀ a z₀)) := by
    obtain ⟨B, h⟩ := hp _ (hD a ha)
    have f := sub hs mr
    exact (h.self_of_nhdsWithin (hD a ha) r _ cr (hr.segment_full ht cr hz hn f).2.2.1 (unit f)).1
  let P (r : ℋ ℝ) (a : ℝ) :=
    Cv (dflowVar g t r z τ 0 v) (dflowVar g₀ t₀ a z₀ τ₀ 0 v₀)
  suffices y : P u u₀ by
    rw [last_dir _ _ f₀]
    refine Cv.congr_ev (Tendsto.add y (hσ.smul (rhs_cv u right_mem_uIcc right_ev hu))) ?_
    evt [hs] with f
    exact (last_dir τ v f.flows σ).symm
  refine time_induction ht hu (P := P) ?_ ?_
  · unfold P
    rw [first_dir _ _ f₀]
    refine Cv.congr_ev ((dir_var hz hn hv).sub (hτ.smul (rhs_cv t left_mem_uIcc left_ev ht))) ?_
    evt [hs] with f
    exact (first_dir τ v f.flows).symm
  · intro a ha
    obtain ⟨B, h⟩ := hp _ (hD a ha)
    have near := (continuousAt_id.prodMk (f₀.mono ha).deriv_dflow.continuousAt).continuousWithinAt
      |>.tendsto_nhdsWithin hD
    obtain ⟨ε, he, sub⟩ := Metric.mem_nhdsWithin_iff.mp (near h)
    let S := Metric.ball a ε ∩ uIcc t₀ u₀
    have ord : S.OrdConnected := (convex_ball a ε).ordConnected.inter ordConnected_uIcc
    refine ⟨S, inter_subset_right, Metric.mem_nhdsWithin_iff.mpr ⟨ε, he, .rfl⟩, ?_⟩
    intro x hx y hy r s mr ms ini
    exact step (B := B) hr hw ht hz hn hs mr ms (fun q hq => sub (ord.uIcc_subset hx hy hq)) ini

end

private lemma lim_ne {z : ℋ (Phase 3)} {z₀ : Phase 3}
    (hz : Cv z z₀) (he : Ev (freq z = 1)) : z₀.2 ≠ 0 :=
  ne_of_freq_eq (hz.mem_closed (isClosed_eq (by unfold freq; fun_prop) continuous_const) he)

private lemma output {g : GField} {t u : ℝ} {z : Phase 3}
    (f : Flows g 0 t u z) (τ σ : ℝ) (v : Phase 3) :
    fderiv ℝ Corr.id.act (u, dflow g t u z) (σ, dflowVar g t u z τ σ v) =
      dflowVar g t u z τ σ v := by
  rw [Corr.diff_id _ f.ne_dflow]
  exact fderiv_dir_of_tangent f.freq_dflow (f.dflowVar_tangent τ σ v)

-- end internal

/-- Ray comparison plus local small primitives implies first-order comparison
for the direction flow. -/
theorem RayCmp.patched {g : ℋ GField} {c : ℋ ℝ} {g₀ : GField}
    {w : ℋ (ℝ → ℝ)} {D : Set (ℝ × Phase 3)}
    (hr : RayCmp g c g₀)
    (hw : FlowPatch.Budget c w)
    (hp : ∀ p ∈ D, ∃ B : ℋ FlowPatch, ∀ᶠ q in 𝓝[D] p, FlowPatch.Good B g c g₀ w q) :
    WeakCmp g Corr.id c g₀ D := /-impl-/ by
  refine ⟨hr, ?_, ?_⟩
  · intro t t₀ z z₀ ht hz he _
    constructor
    · refine hz.congr_ev ?_
      evt [he] with he
      rw [Corr.act_id, dir_of_freq he]
    · intro v v₀ hv
      refine (dir_var hz (lim_ne hz he) (cv_const.prodMk_nhds hv)).congr_ev ?_
      evt [he] with he
      rw [Corr.diff_id _ (ne_of_freq_eq he)]
  · intro t u t₀ u₀ z z₀ ht hu hz he hs hD τ σ τ₀ σ₀ v v₀ hτ hσ hv
    refine (patched_variation hr hw ht hu hz (lim_ne hz he) hs hp hD hτ hσ hv).congr_ev ?_
    evt [he, hs] with he f
    rw [output f.flows, Corr.diff_id _ f.flows.ne_start]
    simpa only [dir_of_freq he] using f.flows.dflowVar_dir τ σ v

/-! ## Full flow

With an additional comparison for the frequency rate we also get
full derivative convergence, not just direction. -/

@[expose] def FlowPatch.Rate (g : ℋ GField) (c : ℋ ℝ) (g₀ : GField)
    (w : ℋ (ℝ → ℝ)) (p : ℝ × Phase 3) : Prop :=
  ∀ (t : ℋ ℝ) (z : ℋ (Phase 3)), Cv (t-c) p.1 → Cv z p.2 →
  Ev (freq z = 1 ∧ z.1 ∈ ball 1) →
    Cv (rate g t z) (rate g₀ p.1 p.2) ∧
      ∀ v : Phase 3,
        Cv ((1 + w t)⁻¹ *
          (fderiv ℝ (rate g t) z v - fderiv ℝ (rate g₀ p.1) p.2 v)) 0

namespace WeakCmp

variable {g : ℋ GField} {c : ℋ ℝ} {g₀ : GField} {D : Set (ℝ × Phase 3)}
  (h : WeakCmp g Corr.id c g₀ D)
  {t u : ℋ ℝ} {t₀ u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}
  (ht : Cv (t-c) t₀) (hu : Cv (u-c) u₀) (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
  (hs : Ev (Segment g t u z (tube 1)))
  (hD : ∀ v ∈ uIcc t₀ u₀, (v, dflow g₀ t₀ v z₀) ∈ D)
include h ht hu hz hn hs hD

-- begin internal

private lemma variation_dir (τ σ : ℝ) (v : Phase 3) :
    Cv (dflowVar g t u z τ σ v) (dflowVar g₀ t₀ u₀ z₀ τ σ v) := by
  have f := (h.segment_full ht hu hz hn hs).1.flows
  rw [← f.dflowVar_dir]
  have D' : ∀ r ∈ uIcc t₀ u₀, (r, dflow g₀ t₀ r (dir z₀)) ∈ D := by
    intro r hr
    rw [(f.mono hr).dflow_dir]
    exact hD r hr
  refine (h.linear_dir (v := v) (by evt []; exact Corr.regular_id _) ht hu
    (hz.post (dir_reg hn).continuousAt) hs D' cv_const cv_const ?_).congr_ev ?_
  · refine (dir_var hz hn cv_const).congr_ev ?_
    evt [hs] with seg
    rw [Corr.diff_id _ seg.flows.ne_start]
  · evt [hs] with seg
    exact output seg.flows τ σ v

omit h ht hu hz hn hs hD in
private lemma jet_one {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E → F)} {f₀ : E → F} {x : ℋ E} {x₀ : E}
    (hf : Ev (CAt 1 f x)) (hf₀ : CAt 1 f₀ x₀) (val : Cv (f x) (f₀ x₀))
    (df : ∀ v, Cv (fderiv ℝ f x v) (fderiv ℝ f₀ x₀ v)) : CvJet 1 f x f₀ x₀ := by
  refine ⟨fun n hn => hf.mono fun a => a.lower hn, hf₀, ?_⟩
  rintro (_|⟨i, _|⟨j, w⟩⟩) hw
  · exact val
  · exact df _
  · have a : (i::j::w).length ≤ 1 := by exact_mod_cast hw
    simp at a

-- end internal

lemma cvJet_dflow :
    CvJet 1 (fun q => dflow g q.1 q.2.1 q.2.2) (t, u, z)
      (fun q => dflow g₀ q.1 q.2.1 q.2.2) (t₀, u₀, z₀) := /-impl-/ by
  obtain ⟨f, _, val, _⟩ := h.segment_full ht hu hz hn hs
  refine jet_one (hs.mono fun a => a.flows.dreg) f.flows.dreg val ?_
  rintro ⟨τ, σ, v⟩
  exact variation_dir h ht hu hz hn hs hD τ σ v

-- begin internal

private lemma variation_log {w : ℋ (ℝ → ℝ)} (hw : FlowPatch.Budget c w)
    (hr : ∀ p ∈ D, FlowPatch.Rate g c g₀ w p) (τ σ : ℝ) (v : Phase 3) :
    Cv (logVar g t u z τ σ v) (logVar g₀ t₀ u₀ z₀ τ σ v) := by
  have f₀ := (h.segment_full ht hu hz hn hs).1.flows
  have rhs_cv (r : ℋ ℝ) {a} (ha : a ∈ uIcc t₀ u₀) (mr : Ev (r ∈ uIcc t u)) (cr : Cv (r-c) a) :
      Cv (rate g r (dflow g t r z)) (rate g₀ a (dflow g₀ t₀ a z₀)) := by
    have f := sub hs mr
    exact (hr _ (hD a ha) r _ cr (h.segment_full ht cr hz hn f).2.2.1 (unit f)).1
  suffices y : Cv (logVar g t u z τ 0 v) (logVar g₀ t₀ u₀ z₀ τ 0 v) by
    rw [last_log _ _ f₀]
    refine Cv.congr_ev (y.add (cv_const.smul (rhs_cv u right_mem_uIcc right_ev hu))) ?_
    evt [hs] with f
    exact (last_log τ v f.flows σ).symm
  refine stable hw ht hu (y := fun r => logVar g t r z τ 0 v)
    (y₀ := fun a => logVar g₀ t₀ a z₀ τ 0 v) ?_ (fun _ => 0) ?_
  · rw [first_log _ _ f₀]
    refine Cv.congr_ev (cv_const.sub (cv_const.smul (rhs_cv t left_mem_uIcc left_ev ht))) ?_
    evt [hs] with f
    exact (first_log τ v f.flows).symm
  · intro r mr q mq cr
    have f := sub hs mr
    refine ⟨f.mono (fun s => (deriv_log τ v s.flows).1.differentiableAt),
      _, deriv_log τ v (f₀.mono mq), fun a ca => ⟨0, cv_const, ?_⟩⟩
    have close := (hr _ (hD q mq) r _ cr (h.segment_full ht cr hz hn f).2.2.1 (unit f)).2
    have dy := variation_dir h ht cr hz hn f
      (fun b hb => hD b (uIcc_subset_uIcc left_mem_uIcc mq hb)) τ 0 v
    have L : Cv ((1+w r)⁻¹ • fderiv ℝ (rate g r) (dflow g t r z))
        (a • fderiv ℝ (rate g₀ q) (dflow g₀ t₀ q z₀)) := scaled ca close
    simp only [zero_apply, sub_zero]
    refine (L.clm_apply dy).congr_ev ?_
    evt [f] with s
    rw [(deriv_log τ v s.flows).1.deriv]
    rfl

-- end internal

lemma cvJet_flow {w : ℋ (ℝ → ℝ)} (hw : FlowPatch.Budget c w)
    (hr : ∀ p ∈ D, FlowPatch.Rate g c g₀ w p) :
    CvJet 1 (fun q => flow g 0 q.1 q.2.1 q.2.2) (t, u, z)
      (fun q => flow g₀ 0 q.1 q.2.1 q.2.2) (t₀, u₀, z₀) := /-impl-/ by
  obtain ⟨f, _, _, val⟩ := h.segment_full ht hu hz hn hs
  have y := cvJet_dflow h ht hu hz hn hs hD
  have l : CvJet 1 (logF g) (t, u, z) (logF g₀) (t₀, u₀, z₀) := by
    refine jet_one (hs.mono fun s => log_reg s.flows) (log_reg f.flows)
      (val.log f.flows.factor_pos.ne') ?_
    rintro ⟨τ, σ, v⟩
    exact variation_log h ht hu hz hn hs hD hw hr τ σ v
  let π : ℝ × ℝ × Phase 3 →L[ℝ] Phase 3 := snd ℝ _ _ ∘L snd ℝ _ _
  have p : CvJet 1 (fun q => q.2.2) (t, u, z) (fun q => q.2.2) (t₀, u₀, z₀) := by
    change CvJet 1 π _ π _
    refine jet_one (by evt []; exact π.contDiff.contDiffAt) π.contDiff.contDiffAt hz ?_
    simp only [π.fderiv]
    exact fun _ => cv_const
  have r := (l.smooth Real.contDiff_exp.contDiffAt).mul (p.smooth ((freq_reg hn).lower le_top))
  have j := (r.prodMk y).smooth ((dil_reg _ _).lower le_top)
  dsimp only [Function.comp_def, uncurry, logF] at j
  refine j.congr ?_ ?_
  · evt [hs] with s
    filter_upwards [s.flows.eventually] with q hq
    rw [Real.exp_log hq.factor_pos]
    exact hq.flow_eq_dil
  · filter_upwards [f.flows.eventually] with q hq
    rw [Real.exp_log hq.factor_pos]
    exact hq.flow_eq_dil

end WeakCmp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
