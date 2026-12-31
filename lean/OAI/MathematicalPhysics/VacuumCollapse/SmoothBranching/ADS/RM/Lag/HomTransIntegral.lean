module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomTransBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator

/-!
# Smoothness, bounds and spectral representation of lag integrals

General calculus for integration against a finite, compactly carried
measure, when the integration parameters admit a smooth parametrization
from a vector space with a continuous right inverse. Applied in particular
to the velocity and lag-velocity integrals.

Also: cylinder L² estimate by Cauchy-Schwarz and invariance of sphere
measure. Representation of the action on tame periodic fields by a matrix
in the Fourier basis with the corresponding bound (also with a temporal
modulation). Temporal frequency response and continuity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {P E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Leibniz

variable {X : Type} [TopologicalSpace X]

private theorem curry [CompactSpace X] {γ : C(X, E)} {g : P × E → F} {x}
    (hg : ∀ t, ContDiffAt ℝ ∞ g (x, γ t)) :
    ∃ G : P → C(X, F), ContDiffAt ℝ ∞ G x ∧
      ∀ᶠ y in 𝓝 x, ∀ t, G y t = g (y, γ t) := by
  refine ⟨_, contDiffAt_mkD hg (by decide), ?_⟩
  have ha : ∀ᶠ z in 𝓝 x ×ˢ 𝓝 γ, ∀ t, ContinuousAt g (z.1, z.2 t) := by
    apply eventually_all_path (p := fun z => ContinuousAt g z)
    intro t
    rw [← nhds_prod_eq]
    exact (((hg t).of_le (show 0 ≤ _ from bot_le)).eventually (by decide)).mono
      fun _ h => h.continuousAt
  filter_upwards [(tendsto_id.prodMk (tendsto_const_nhds (x := γ))).eventually ha]
    with y hy
  have hc : Continuous (fun t => g (y, γ t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hy t).comp (x := t) (continuous_const.prodMk γ.continuous).continuousAt
  intro t
  rw [ContinuousMap.mkD_of_continuous hc]
  rfl

variable [MeasurableSpace X]

/-- Joint smoothness and directional differentiation-under-the-integral conclusion. -/
structure Leibniz (μ : Measure X) (f : P → X → F) (x : P) : Prop where
  smooth : ContDiffAt ℝ ∞ (fun y => ∫ z, f y z ∂μ) x
  deriv (v : P) :
    fderiv ℝ (fun y => ∫ z, f y z ∂μ) x v =
      ∫ z, fderiv ℝ (fun y => f y z) x v ∂μ

variable [OpensMeasurableSpace X]

private def integrator [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    C(X, F) →L[ℝ] F :=
  have hi (f : C(X, F)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(X, F) →ₗ[ℝ] F :=
    { toFun := fun f => ∫ t, f t ∂μ
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun c f => integral_smul c f }
  L.mkContinuous (μ.real univ) fun f =>
    (norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)).trans_eq (mul_comm ..)

theorem leibniz [T2Space X] {μ : Measure X} [IsFiniteMeasure μ] {K : Set X}
    (hK : IsCompact K) (hμ : ∀ᵐ z ∂μ, z ∈ K)
    {code : X → E} (hc : Continuous code) {read : E → X} (hr : ∀ z, read (code z) = z)
    {x} {f : P → X → F}
    (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ (fun w : P × E => f w.1 (read w.2)) (x, code z)) :
    Leibniz μ f x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : Measure K := μ.comap Subtype.val
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  let L : C(K, F) →L[ℝ] F := integrator ν
  have he (a : X → F) (A : C(K, F)) (h : ∀ z : K, A z = a z) :
      (∫ z, a z ∂μ) = L A := by
    change _ = ∫ z, A z ∂μ.comap Subtype.val
    simp_rw [h]
    rw [integral_subtype_comap hK.measurableSet,
      Measure.restrict_eq_self_of_ae_mem hμ]
  let γ : C(K, E) := ⟨_, hc.comp continuous_subtype_val⟩
  obtain ⟨G, hG, h⟩ := curry (γ := γ) fun z => hf z z.2
  change ∀ᶠ y in 𝓝 x, ∀ z : K, G y z = f y (read (code z)) at h
  simp_rw [hr] at h
  have eq : (fun y => ∫ z, f y z ∂μ) =ᶠ[𝓝 x] L ∘ G := h.mono fun _ => he _ _
  refine ⟨(L.contDiff.contDiffAt.comp x hG).congr_of_eventuallyEq eq, fun v => ?_⟩
  have hd := (hG.differentiableAt (by decide)).hasFDerivAt
  rw [((L.hasFDerivAt.comp x hd).congr_of_eventuallyEq eq).fderiv]
  refine (he _ (fderiv ℝ G x v) fun z => ?_).symm
  let T : C(K, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ z
  have eq' : (fun y => f y z) =ᶠ[𝓝 x] T ∘ G := h.mono fun _ hz => (hz z).symm
  rw [((T.hasFDerivAt.comp x hd).congr_of_eventuallyEq eq').fderiv]
  rfl

variable {x : P}

theorem leibniz_vel {f : P → Vels → F}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun w : P × Vels.Space => f w.1 (Vels.read w.2)) (x, Vels.code v)) :
    Leibniz vVol f x :=
  leibniz isCompact_vBox ae_vBox Vels.continuous_code Vels.read_code fun v _ => h v

theorem leibniz_box {f : P → ℝ × Vels → F}
    (h : ∀ l v, ContDiffAt ℝ ∞
      (fun w : P × ℝ × Vels.Space => f w.1 (w.2.1, Vels.read w.2.2)) (x, l, Vels.code v)) :
    Leibniz boxVol f x :=
  leibniz isCompact_box ae_box (continuous_fst.prodMk (Vels.continuous_code.comp continuous_snd))
    (read := fun w => (w.1, Vels.read w.2)) (fun _ => Prod.ext rfl (Vels.read_code _))
    fun _ _ => h _ _

namespace Valid

variable {L : Lag E F} {f : ESU → E}

theorem leibniz_integrand (h : L.Valid) (hf : Cm ESU ∞ f)
    {p : P → ESU} (hp : StagePlot p x) :
    Leibniz boxVol (fun y z => L.integrand f (p y) z) x := by
  refine leibniz_box fun l v => ?_
  let a := (x, l, Vels.code v)
  have hs : StagePlot (fun w => p w.1) a := hp.comp contDiffAt_fst
  have hv : Vels.Smooth (fun w => Vels.read w.2.2) a := .decode v contDiffAt_snd.snd rfl
  exact (h.fine hs.snd contDiffAt_snd.fst hv).clm_apply
    ((hs.look contDiffAt_snd.fst hv).post (hf _))

theorem cm_act (h : L.Valid) (hf : Cm ESU ∞ f) : Cm ESU ∞ (L.act f) := by
  intro p
  rw [cmAt_iff_stage]
  simp_rw [h.act_integral (.of_continuous hf.continuous)]
  exact (h.leibniz_integrand hf (.decode p)).smooth

end Valid
end Leibniz

/-! ## Basic bounds -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y]

def Carried (μ : Measure X) : Prop :=
  ∃ K, IsCompact K ∧ ∀ᵐ x ∂μ, x ∈ K

namespace Carried

variable {μ : Measure X} {ν : Measure Y}

theorem prod [SFinite ν] (hμ : Carried μ) (hν : Carried ν) :
    Carried (μ.prod ν) := by
  obtain ⟨_, h, hμ⟩ := hμ
  obtain ⟨_, k, hν⟩ := hν
  exact ⟨_, h.prod k, (Measure.quasiMeasurePreserving_fst.ae hμ).and
    (Measure.quasiMeasurePreserving_snd.ae hν)⟩

omit [NormedSpace ℝ E] in
theorem integrable [IsFiniteMeasure μ] (hμ : Carried μ) {f : X → E} (hf : Tame f) :
    Integrable f μ := by
  obtain ⟨_, h, hμ⟩ := hμ
  exact hf.integrable h hμ

omit [NormedSpace ℝ E] in
theorem memLp [IsFiniteMeasure μ] (hμ : Carried μ) {f : X → E} (hf : Tame f) {p} :
    MemLp f p μ := by
  obtain ⟨_, h, hμ⟩ := hμ
  obtain ⟨_, hC⟩ := hf.bound h
  exact MemLp.of_bound hf.meas.aestronglyMeasurable _ (hμ.mono hC)

theorem tame_integral [FiniteDimensional ℝ E] [IsFiniteMeasure ν]
    (hν : Carried ν) {f : X × Y → E} (hf : Tame f) :
    Tame (fun x => ∫ y, f (x, y) ∂ν) := by
  refine ⟨hf.meas.integral_prod_right', fun h => ?_⟩
  obtain ⟨_, k, hν⟩ := hν
  obtain ⟨C, hC⟩ := hf.bound (h.prod k)
  refine ⟨_, isCompact_closedBall 0 (C * ν.real univ), fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_integral_le_of_norm_le_const (hν.mono fun _ hy => hC _ ⟨hx, hy⟩)

end Carried

theorem carried_vel : Carried vVol := ⟨_, isCompact_vBox, ae_vBox⟩
theorem carried_box : Carried boxVol := ⟨_, isCompact_box, ae_box⟩

theorem carried_cyl [Period] : Carried cylVol := by
  rw [cylVol_eq]
  exact ⟨Icc 0 Period.len ×ˢ univ, isCompact_Icc.prod isCompact_univ,
    (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono
      fun _ h => ⟨⟨h.1.1.le, h.1.2⟩, h.2⟩⟩

theorem continuous_shift (s : ℝ) : Continuous (ESU.shift s) :=
  (continuous_fst.add continuous_const).prodMk continuous_snd

theorem look_shift (s : ℝ) (p l v) :
    look (ESU.shift s p) l v = ESU.shift s (look p l v) :=
  Prod.ext (add_sub_right_comm ..) rfl

namespace Valid

variable {L : Lag E F} {f g : ESU → E}

theorem shift_act (h : L.Valid) (hf : Tame f) (s p) :
    L.act f (ESU.shift s p) = L.act (fun x => f (ESU.shift s x)) p := by
  rw [h.act_integral hf, h.act_integral (hf.comp (continuous_shift _))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  rw [integrand, look_shift]
  rfl

theorem per_act [Period] (h : L.Valid) (hf : Tame f) (hp : Per f) :
    Per (L.act f) := by
  intro p
  rw [h.shift_act hf, show (fun x => _) = f from funext hp]

theorem tame_joint (h : L.Valid) (hf : Tame f) :
    Tame (fun w : ESU × (ℝ × Vels) => L.integrand f w.1 w.2) :=
  (Tame.of_continuous (h.continuous_amp continuous_fst.snd
    continuous_snd.fst continuous_snd.snd)).clm_apply
      (hf.comp (continuous_look continuous_fst continuous_snd.fst continuous_snd.snd))

theorem tame_act [FiniteDimensional ℝ F] (h : L.Valid) (hf : Tame f) :
    Tame (L.act f) := by
  rw [funext (h.act_integral hf)]
  exact carried_box.tame_integral (h.tame_joint hf)

theorem exists_bound (h : L.Valid) :
    ∃ C, 0 ≤ C ∧ ∀ q z, z ∈ box → ‖L.amp q z.1 z.2‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.prod isCompact_box).exists_bound_of_continuousOn
    (h.continuous_amp continuous_fst continuous_snd.fst continuous_snd.snd).continuousOn
  exact ⟨_, le_max_left 0 C, fun q z hz => (hC (q, z) ⟨trivial, hz⟩).trans (le_max_right ..)⟩

end Valid

/-! ## Periodic L² estimate -/

omit [NormedSpace ℝ E] in
theorem Tame.norm_sq {f : X → E} (hf : Tame f) : Tame (fun x => ‖f x‖ ^ 2) :=
  hf.post (continuous_norm.pow _)

omit [NormedSpace ℝ E] in
theorem Tame.lpNorm_sq {f : X → E} (hf : Tame f) (μ : Measure X) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.meas.aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem cauchy {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : Carried μ) {f : X → E} (hf : Tame f) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h : discrim (μ.real univ) (2 * ∫ x, ‖f x‖ ∂μ) (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ 0 := by
    apply discrim_le_zero
    intro a
    have h := integral_nonneg (μ := μ)
      (f := fun x => a * a + 2 * a * ‖f x‖ + ‖f x‖ ^ 2)
      (fun x => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (a + ‖f x‖)])

    have hi := (hμ.integrable hf).norm.const_mul (2*a)
    rw [integral_add (show Integrable (fun x => a*a + 2*a * ‖f x‖) μ from
          (integrable_const _).add hi) (hμ.integrable hf.norm_sq),
        integral_add (integrable_const _) hi, integral_const, smul_eq_mul,
        integral_const_mul] at h
    linarith only [h]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
  unfold discrim at h
  linarith only [h]

omit [TopologicalSpace X] in
private theorem integral_mp {μ : Measure X} {ν : Measure Y} {g : X → Y}
    (hg : MeasurePreserving g μ ν) {f : Y → E} (hf : Tame f) :
    (∫ x, f (g x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hg.map_eq]
  exact (integral_map hg.measurable.aemeasurable hf.meas.aestronglyMeasurable).symm

private def rotated (p : ESU) (l : ℝ) (v : Vels) : ESU :=
  (p.1 - l, spot 1 l v * p.2)

omit [MeasurableSpace X] in
private theorem continuous_rotated {p : X → ESU} {l : X → ℝ} {v : X → Vels}
    (hp : Continuous p) (hl : Continuous l) (hv : Continuous v) :
    Continuous (fun x => rotated (p x) (l x) (v x)) :=
  (hp.fst.sub hl).prodMk
    (continuous_s3_mul (continuous_spot continuous_const hl hv) hp.snd)

private theorem integral_look {f : ESU → E} (hf : Tame f) (p l) :
    (∫ v, f (look p l v) ∂vVol) = ∫ v, f (rotated p l v) ∂vVol := by
  rw [integral_vVol (carried_vel.integrable
      (hf.comp (continuous_look continuous_const continuous_const continuous_id'))),
    integral_vVol (carried_vel.integrable
      (hf.comp (continuous_rotated continuous_const continuous_const continuous_id')))]
  congr 1
  · simp [look, rotated, spot, sample]
  · symm
    exact integral_mp (S3.prob_mp_mul_right p.2)
      (hf.comp ((continuous_const (y := p.1 - l)).prodMk continuous_id))

private theorem box_look {f : ESU → E} (hf : Tame f) (p) :
    (∫ z, f (look p z.1 z.2) ∂boxVol) =
      ∫ z, f (rotated p z.1 z.2) ∂boxVol := by
  rw [integral_prod _ (carried_box.integrable
      (hf.comp (continuous_look continuous_const continuous_fst continuous_snd))),
    integral_prod _ (carried_box.integrable
      (hf.comp (continuous_rotated continuous_const continuous_fst continuous_snd)))]
  exact integral_congr_ae (.of_forall (integral_look hf p))

section

variable [Period] [BaseAPI]

private theorem rotated_cyl {f : ESU → E} (hf : Tame f) (hp : Per f) (l v) :
    (∫ p, f (rotated p l v) ∂cylVol) = ∫ p, f p ∂cylVol := by
  let r : ESU → ESU := Prod.map id (spot 1 l v * ·)
  have hm : MeasurePreserving r cylVol cylVol :=
    (MeasurePreserving.id _).prod (S3.area_mp_mul_left _)
  have he (p) : rotated p l v = ESU.shift (-l) (r p) :=
    Prod.ext (sub_eq_add_neg ..) rfl
  simp_rw [he]
  exact (integral_mp hm (hf.comp (continuous_shift _))).trans
    (hp.integral_shift (carried_cyl.integrable hf) _)

private theorem cyl_box_look [CompleteSpace E] {f : ESU → E} (hf : Tame f) (hp : Per f) :
    (∫ p, ∫ z, f (look p z.1 z.2) ∂boxVol ∂cylVol) =
      boxVol.real univ • ∫ p, f p ∂cylVol := by
  simp_rw [box_look hf]
  rw [integral_integral_swap]
  · simp_rw [rotated_cyl hf hp]
    exact integral_const _
  · exact (carried_cyl.prod carried_box).integrable
      (hf.comp (continuous_rotated continuous_fst continuous_snd.fst continuous_snd.snd))

namespace Valid

variable {L : Lag E F} {f : ESU → E}

omit [Period] [BaseAPI] in
private theorem act_sq (h : L.Valid) (hf : Tame f) {C}
    (hb : ∀ q z, z ∈ box → ‖L.amp q z.1 z.2‖ ≤ C) (p) :
    ‖L.act f p‖ ^ 2 ≤ boxVol.real univ *
      (C ^ 2 * ∫ z, ‖f (look p z.1 z.2)‖ ^ 2 ∂boxVol) := by
  rw [h.act_integral hf]
  refine (cauchy carried_box (h.tame hf p)).trans
    (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  rw [← integral_const_mul]
  refine integral_mono_ae (carried_box.integrable (h.tame hf p).norm_sq)
    ((carried_box.integrable (hf.norm_sq.comp
      (continuous_look continuous_const continuous_fst continuous_snd))).const_mul _) (ae_box.mono ?_)
  intro z hz
  dsimp only [integrand]
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hb _ _ hz) (norm_nonneg _))

theorem lpNorm_act [FiniteDimensional ℝ F]
    (h : L.Valid) (hf : Tame f) (hp : Per f) {C} (hc : 0 ≤ C)
    (hb : ∀ q z, z ∈ box → ‖L.amp q z.1 z.2‖ ≤ C) :
    lpNorm (L.act f) 2 cylVol ≤ (boxVol.real univ * C) * lpNorm f 2 cylVol := by
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg measureReal_nonneg hc) lpNorm_nonneg)
  rw [(h.tame_act hf).lpNorm_sq, mul_pow, hf.lpNorm_sq]
  have hi := ((carried_cyl.prod carried_box).integrable (hf.norm_sq.comp
    (continuous_look continuous_fst continuous_snd.fst continuous_snd.snd))).integral_prod_left
  have hi' := (hi.const_mul (C^2)).const_mul (boxVol.real univ)
  refine (integral_mono (carried_cyl.integrable (h.tame_act hf).norm_sq) hi'
    (h.act_sq hf hb)).trans_eq ?_
  rw [integral_const_mul, integral_const_mul,
      cyl_box_look hf.norm_sq (hp.map (fun a => ‖a‖ ^ 2)), smul_eq_mul]
  ring

end Valid
end

open Micro

/-! ## Realization as a spectral matrix -/

variable {I J : Type}

/-- Make an infinite matrix bound and graph inclusion from a bounded
linear relation containing the columns. -/
private theorem from_graph (R : Arr I → Arr J → Prop)
    (S : MatOp I J) (w : Wt I) (z : Wt J) (C : ℝ)
    (zero : R 0 0) (add : ∀ a b a' b', R a b → R a' b' → R (a + a') (b + b'))
    (smul : ∀ (d : ℂ) a b, R a b → R (d • a) (d • b))
    (bd : ∀ a b r, R a b → Ball w a r → Ball z b (C * r))
    (col : ∀ i, R (unit i) (S.col i)) :
    MBd w z S C ∧ ∀ a b, R a b → Fits w a → S a = b := by
  have on_fin (a) (ha : FinSupp a) : R a (S a) := by
    refine FinSupp.induction (fun a => R a (S a)) ?_ (fun i => ?_)
      (fun d a h => ?_) (fun a b h k => ?_) ha
    · rwa [map_zero]
    · rw [MatOp.ap_unit]; exact col i
    · rw [map_smul]; exact smul _ _ _ h
    · rw [map_add]; exact add _ _ _ _ h k
  have hS : MBd w z S C := by
    refine Bd.of_test S.produces.byRows (fun a ha h => ?_)
    simpa only [mul_one] using bd _ _ _ (on_fin _ ha) h
  refine ⟨hS, fun a b hab ha => ?_⟩
  apply tendsto_nhds_unique (ha.tendsto_proj.map hS.maps).tendsto
  apply WTendsto.tendsto (w := z)
  intro ε hε
  have hneg : R (-a) (-b) := by simpa using smul (-1) _ _ hab
  have hpos : 0 < |C| + 1 := by positivity
  filter_upwards [ha.tendsto_proj _ (div_pos hε hpos)] with t ht
  have hr : R (projOp t a - a) (S (projOp t a) - b) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add _ _ _ _ (on_fin _ (.proj_finset ..)) hneg
  refine (bd _ _ _ hr ht).mono ?_
  calc
    _ ≤ (|C| + 1) * (ε / (|C| + 1)) :=
      mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
    _ = ε := mul_div_cancel₀ _ hpos.ne'

omit [NormedSpace ℝ E] in
theorem Tame.add {f g : X → E} (hf : Tame f) (hg : Tame g) : Tame (f + g) :=
  (hf.prod hg).post (continuous_fst.add continuous_snd)

theorem Valid.act_add {L : Lag E F} (h : L.Valid) {f g} (hf : Tame f) (hg : Tame g) :
    L.act (f + g) = L.act f + L.act g := by
  funext p
  rw [Pi.add_apply, h.act_integral (hf.add hg), h.act_integral hf, h.act_integral hg,
    ← integral_add (h.integrable hf p) (h.integrable hg p)]
  simp [integrand]

theorem act_zero (L : Lag E F) : L.act 0 = 0 := by
  funext p
  simp [act, nearAct, farAct]

variable [Fintype I] [Fintype J]
variable {L : Lag (Arr I) (Arr J)}

/-- Complex linearity of the amplitude. -/
def CX (L : Lag (Arr I) (Arr J)) : Prop :=
  ∀ q l v (a : ℂ) b, L.amp q l v (a • b) = a • L.amp q l v b

theorem Tame.csmul {f : X → Arr I} (hf : Tame f) (a : ℂ) : Tame (a • f) :=
  hf.post (continuous_id.const_smul a)

theorem Valid.act_csmul (h : L.Valid) (hc : L.CX) {f} (hf : Tame f) (a : ℂ) :
    L.act (a • f) = a • L.act f := by
  funext p
  rw [Pi.smul_apply, h.act_integral (hf.csmul a), h.act_integral hf, ← integral_smul]
  exact integral_congr_ae (.of_forall fun z => hc ..)

section

variable [Period]

/-- Lag action, modulated at frequency `n` (for far-term estimates). -/
def play (L : Lag (Arr I) (Arr J)) (n : ℤ) (f : ESU → Arr I) (p : ESU) : Arr J :=
  tchar n p.1 • L.act f p

theorem play_zero (L : Lag (Arr I) (Arr J)) : L.play 0 = L.act := by
  funext f p
  simp [play]

theorem cm_tchar (n : ℤ) : Cm ESU ∞ (fun p => tchar n p.1) := by
  intro p
  rw [cmAt_iff_stage]
  change ContDiffAt ℝ ∞ (fun w : Ambient => tchar n w.1) _
  unfold tchar
  exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)).cexp

namespace Valid

variable {f : ESU → Arr I}

theorem per_play (h : L.Valid) (hf : Tame f) (hp : Per f) (n) : Per (L.play n f) :=
  Per.map₂ (f := fun p => tchar n p.1) (fun _ => periodic_tchar n _)
    (h.per_act hf hp) (· • ·)

theorem tame_play (h : L.Valid) (hf : Tame f) (n) : Tame (L.play n f) :=
  ((Tame.of_continuous (cm_tchar n).continuous).prod (h.tame_act hf)).post
    (continuous_fst.smul continuous_snd)

theorem cm_play (h : L.Valid) (hf : Cm ESU ∞ f) (n) : Cm ESU ∞ (L.play n f) :=
  (cm_tchar n).smul (h.cm_act hf)

theorem lpNorm_play (h : L.Valid) (hf : Tame f) (n) :
    lpNorm (L.play n f) 2 cylVol = lpNorm (L.act f) 2 cylVol := by
  rw [← lpNorm_norm (h.tame_play hf n).meas.aestronglyMeasurable,
    ← lpNorm_norm (h.tame_act hf).meas.aestronglyMeasurable]
  simp [play, norm_smul]

end Valid

/-- Spectral matrix (columns obtained by probing single waves). -/
def spec (L : Lag (Arr I) (Arr J)) (n : ℤ) : COp I J :=
  ⟨fun a b => coeff (L.play n (cWave b)) a⟩

theorem spec_col (L : Lag (Arr I) (Arr J)) (n : ℤ) (b) :
    (L.spec n).col b = coeff (L.play n (cWave b)) := rfl

variable [BaseAPI]

namespace Valid

private theorem spec_result (h : L.Valid) (hc : L.CX) (n : ℤ) {C} (hnn : 0 ≤ C)
    (hb : ∀ q z, z ∈ box → ‖L.amp q z.1 z.2‖ ≤ C) :
    MBd 1 1 (L.spec n) (Real.sqrt (Fintype.card J) * (boxVol.real univ * C)) ∧
    ∀ {f}, Tame f → Per f → L.spec n (coeff f) = coeff (L.play n f) := by
  let R := fun a b => ∃ f, Tame f ∧ Per f ∧ a = coeff f ∧ b = coeff (L.play n f)
  suffices MBd 1 1 (L.spec n) (Real.sqrt (Fintype.card J) * (boxVol.real univ * C)) ∧
      ∀ a b, R a b → Fits 1 a → L.spec n a = b from
    ⟨this.1, fun hf hp => this.2 _ _ ⟨_, hf, hp, rfl, rfl⟩ (fits_coeff (carried_cyl.memLp hf))⟩
  apply from_graph
  · refine ⟨0, .of_continuous continuous_const, Per.zero, (map_zero _).symm, ?_⟩
    rw [show L.play n 0 = 0 by funext p; simp [play, act_zero], map_zero]
  · rintro _ _ _ _ ⟨f, hf, hp, rfl, rfl⟩ ⟨g, hg, hq, rfl, rfl⟩
    refine ⟨_, hf.add hg, hp.add hq, (map_add ..).symm, ?_⟩
    rw [← map_add]
    congr 1
    funext p
    simp [play, h.act_add hf hg, smul_add]
  · rintro d _ _ ⟨f, hf, hp, rfl, rfl⟩
    refine ⟨_, hf.csmul d, hp.map (d • ·), (map_smul ..).symm, ?_⟩
    rw [← map_smul]
    congr 1
    funext p
    simp only [Pi.smul_apply, play, h.act_csmul hc hf]
    exact smul_comm ..
  · rintro _ _ r ⟨f, hf, hp, rfl, rfl⟩ ha
    have ho := carried_cyl.memLp (p := 2) (h.tame_play hf n)
    refine ball_iff.mpr ⟨fits_coeff ho, (wnorm_coeff_le ho).trans ?_⟩
    rw [h.lpNorm_play hf, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (h.lpNorm_act hf hp hnn hb).trans
      (mul_le_mul_of_nonneg_left
        ((lpNorm_le_wnorm_coeff (carried_cyl.memLp hf)).trans ha.wnorm_le)
        (mul_nonneg measureReal_nonneg hnn))
  · intro i
    exact ⟨_, .of_continuous (cm_cWave i).continuous, (CRep.wave i).per,
      (coeff_cWave i).symm, rfl⟩

theorem mbd_spec (h : L.Valid) (hc : L.CX) (n : ℤ) {C} (hnn : 0 ≤ C)
    (hb : ∀ q z, z ∈ box → ‖L.amp q z.1 z.2‖ ≤ C) :
    MBd 1 1 (L.spec n) (Real.sqrt (Fintype.card J) * (boxVol.real univ * C)) :=
  (h.spec_result hc n hnn hb).1

theorem spec_coeff (h : L.Valid) (hc : L.CX) (n : ℤ)
    {f} (hf : Tame f) (hp : Per f) :
    L.spec n (coeff f) = coeff (L.play n f) := by
  obtain ⟨_, hn, hb⟩ := h.exists_bound
  exact (h.spec_result hc n hn hb).2 hf hp

end Valid

/-! ## Independence of period -/

open scoped ComplexConjugate

omit [Period] [BaseAPI] [MeasurableSpace X] in
theorem Carried.continuous_integral [FirstCountableTopology X] [LocallyCompactSpace X]
    [SecondCountableTopology Y] [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    (hμ : Carried μ) {f : X → Y → E} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y, f x y ∂μ) := by
  obtain ⟨K, h, hμ⟩ := hμ
  rw [← Measure.restrict_eq_self_of_ae_mem hμ]
  exact continuous_parametric_integral_of_continuous hf h

private def tone (s l : ℝ) : ℂ := Complex.exp (-Complex.I * s * ↑(-l))

private def response (L : Lag (Arr I) (Arr J)) (b : S3.Freq × I) (s : ℝ) (q : S3) : Arr J :=
  ∫ z, L.amp q z.1 z.2 (tone s z.1 • sWave b (spot q z.1 z.2)) ∂boxVol

private def family (L : Lag (Arr I) (Arr J)) (s : ℝ) : SOp I J :=
  ⟨fun a b => ∫ q, conj (S3.psi a.1 q) * response L b s q a.2 ∂area3⟩

namespace Valid

omit [Period] in
private theorem continuous_family (h : L.Valid) (a b) :
    Continuous (fun s => (family L s).get a b) := by
  have hr : Continuous (fun w : ℝ × S3 => response L b w.1 w.2) := by
    apply carried_box.continuous_integral
    apply (h.continuous_amp continuous_fst.snd continuous_snd.fst continuous_snd.snd).clm_apply
    have ht : Continuous (fun z : (ℝ × S3) × (ℝ × Vels) => tone z.1.1 z.2.1) := by
      unfold tone
      fun_prop
    exact ht.smul ((cm_sWave b).continuous.comp
      (continuous_spot continuous_fst.snd continuous_snd.fst continuous_snd.snd))
  have ha : Carried area3 := ⟨_, isCompact_univ, .of_forall fun _ => trivial⟩
  exact ha.continuous_integral
    (((Base.Polynomial.spoly_psi a.1).cm.continuous.comp continuous_snd).star.mul
      ((continuous_apply _).comp hr))

private theorem wave_response (h : L.Valid) (hc : L.CX) (b : CIdx × I) (p) :
    L.act (cWave b) p = tmode b.1.1 p.1 • response L (b.1.2, b.2) (tau b.1.1) p.2 := by
  rw [h.act_integral (.of_continuous (cm_cWave b).continuous), response, ← integral_smul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← hc, integrand, look, cWave, cmode, sWave]
  dsimp only
  rw [sub_eq_add_neg, tmode_add, mul_smul, mul_smul]
  rfl

private theorem tmode_inner (j k : ℤ) :
    (∫ t, conj (tmode j t) * tmode k t ∂timeVol) = if j = k then 1 else 0 := by
  have hm := congrFun (tmean_tchar k) j
  rw [unit_apply, tmean, ← integral_smul] at hm
  refine Eq.trans ?_ hm
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [tmode, tmode, map_div₀, Complex.conj_ofReal, conj_tchar, div_mul_div_comm, ← pow_two,
    ← Complex.ofReal_pow, Real.sq_sqrt Period.len_pos.le, div_eq_inv_mul]
  rfl

private theorem fiber_eq (h : L.Valid) (hc : L.CX) :
    L.spec 0 = fiberOp (fun k => family L (tau k)) := by
  apply MatOp.ext
  rintro ⟨⟨j, a⟩, r⟩ ⟨⟨k, b⟩, s⟩
  rw [fiberOp_get]
  dsimp only
  let R := response L (b, s) (tau k)
  let g := fun t => conj (tmode j t) * tmode k t
  let f := fun q => conj (S3.psi a q) * R q r
  calc
    _ = ∫ p, g p.1 * f p.2 ∂cylVol := by
      change coeff (L.play 0 _) _ = _
      rw [play_zero, coeff_apply (carried_cyl.integrable
        (h.tame_act (.of_continuous (cm_cWave _).continuous)))]
      refine integral_congr_ae (.of_forall fun p => ?_)
      dsimp only [g, f, R]
      rw [h.wave_response hc, Pi.smul_apply, smul_eq_mul, cmode, map_mul]
      exact mul_mul_mul_comm ..
    _ = _ := by
      rw [cylVol, integral_prod_mul, tmode_inner]
      split
      · subst j; rw [one_mul]; rfl
      · rw [zero_mul]

omit [Period] in
theorem coherent_spec (h : L.Valid) (hc : L.CX) :
    ∃ T : ℝ → SOp I J, (∀ a b, Continuous (fun s => (T s).get a b)) ∧
      ∀ [Period], L.spec 0 = fiberOp (fun k => T (tau k)) :=
  ⟨_, h.continuous_family, h.fiber_eq hc⟩

end Valid

end

/-! ## Projecting to complex-linear amplitudes

This lets us apply real geometric constructions (lag splitting and chart
representation) to complex kernels.
-/

abbrev Hom (I J : Type) [Fintype I] [Fintype J] := Arr I →L[ℝ] Arr J

/-- Projection of a real-linear map onto its complex-linear part. -/
def project {R S : Type} [Fintype R] [Fintype S] : Hom R S →L[ℝ] Hom R S :=
  let i : Hom R R := Complex.I • ContinuousLinearMap.id ℝ _
  LinearMap.toContinuousLinearMap
    { toFun := fun T => (2:ℝ)⁻¹ • (T - Complex.I • T.comp i)
      map_add' := by
        intro T U
        rw [ContinuousLinearMap.add_comp, smul_add Complex.I, add_sub_add_comm, smul_add]
      map_smul' := by
        intro a T
        rw [RingHom.id_apply, smul_comm a, smul_sub a,
          ContinuousLinearMap.smul_comp, smul_comm Complex.I a] }

theorem project_apply (T : Hom I J) (x) :
    project T x = (2:ℝ)⁻¹ • (T x - Complex.I • T (Complex.I • x)) := rfl

private theorem half_turn (x : Arr J) :
    (2:ℝ)⁻¹ • (x - Complex.I • Complex.I • x) = x := by
  rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem project_eq (T : Hom I J) (h : ∀ (a : ℂ) x, T (a • x) = a • T x) :
    project T = T :=
  ContinuousLinearMap.ext fun x => by rw [project_apply, h, half_turn]

theorem project_csmul (T : Hom I J) (a : ℂ) (x) :
    project T (a • x) = a • project T x := by
  have hi : project T (Complex.I • x) = Complex.I • project T x := by
    rw [project_apply, project_apply, smul_comm Complex.I (2:ℝ)⁻¹, smul_sub Complex.I]
    simp [smul_smul, add_comm]
  rw [← Complex.re_add_im a, add_smul, add_smul, map_add,
    mul_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, map_smul, map_smul, hi]
  rw [Complex.coe_smul, Complex.coe_smul]

omit [TopologicalSpace X] in
theorem integral_project {μ : Measure X} (T : X → Hom I J) (f : X → Arr I)
    (hf : Integrable (fun x => T x (f x)) μ)
    (hg : Integrable (fun x => T x (Complex.I • f x)) μ)
    (hi : (∫ x, T x (Complex.I • f x) ∂μ) = Complex.I • ∫ x, T x (f x) ∂μ) :
    (∫ x, project (T x) (f x) ∂μ) = ∫ x, T x (f x) ∂μ := by
  simp_rw [project_apply]
  have ht : Integrable (fun x => Complex.I • T x (Complex.I • f x)) μ := hg.smul Complex.I
  rw [integral_smul, integral_sub hf ht, integral_smul, hi, half_turn]

theorem CX.short (hc : L.CX) (χ : ℝ → ℝ) : (L.short χ).CX := by
  rintro q l (v|r) a x
  · change χ l • L.amp q l (Sum.inl v) (a • x) = a • χ l • _
    rw [hc, smul_comm]
    rfl
  · exact (smul_zero a).symm

private theorem phase_tail {S K : Lag (Arr I) (Arr J)}
    (h : L.Valid) (hc : L.CX) (s : S.Valid) (sc : S.CX)
    (he : ∀ {f}, Tame f → ∀ p, L.act f p = S.act f p + K.act f p)
    {f} (hf : Tame f) (p) :
    K.act (Complex.I • f) p = Complex.I • K.act f p := by
  apply add_left_cancel (a := S.act (Complex.I • f) p)
  rw [← he (hf.csmul _), s.act_csmul sc hf, h.act_csmul hc hf,
    Pi.smul_apply, Pi.smul_apply, he hf, smul_add]

private theorem Valid.project_kernel (h : L.Valid) (ho : L.near = 0)
    (hp : ∀ {f}, Tame f → ∀ p, L.act (Complex.I • f) p = Complex.I • L.act f p) :
    ∃ K : Lag (Arr I) (Arr J), K.Valid ∧ K.CX ∧ K.near = 0 ∧
      ∀ {f}, Tame f → K.act f = L.act f := by
  let K := ofAmp (fun q l v => project (L.amp q l v))
  have he : K.amp = _ := ofAmp_amp _
  have k : K.Valid := by
    obtain ⟨_, hd, hw⟩ := h.windowed
    refine valid_ofAmp (fun hq hl hv =>
      (project (R := I) (S := J)).contDiff.contDiffAt.comp _ (h.fine hq hl hv)) hd ?_
    exact fun q l v hn => hw q l v (fun h0 => hn (by rw [h0, map_zero]))
  refine ⟨_, k, ?_, ?_, fun {f} hf => funext fun p => ?_⟩
  · intro q l v a x
    rw [he]
    exact project_csmul ..
  · funext q l v
    change project (L.near q l v) = 0
    rw [ho]
    exact map_zero _
  · have hi := hp hf p
    rw [h.act_integral (hf.csmul _), h.act_integral hf] at hi
    rw [k.act_integral hf, h.act_integral hf]
    unfold integrand
    rw [he]
    exact integral_project (μ := boxVol) (I := I) (J := J)
      (fun z => L.amp p.2 z.1 z.2) (fun z => f (look p z.1 z.2))
      (h.integrable hf p) (h.integrable (hf.csmul Complex.I) p) hi

theorem Valid.spec_split [LagChartAPI] [BaseAPI]
    (h : L.Valid) (hc : L.CX) {χ : ℝ → ℝ} (hg : ContDiff ℝ ∞ χ)
    (h0 : χ =ᶠ[𝓝 0] 1) :
    ∃ K : Lag (Arr I) (Arr J), K.Valid ∧ K.CX ∧ K.near = 0 ∧
      ∀ [Period], L.spec 0 = (L.short χ).spec 0 + K.spec 0 := by
  obtain ⟨M, m, mo, me⟩ := h.split_act hg h0
  obtain ⟨K, k, kc, ko, ke⟩ := m.project_kernel mo
    (fun hf => phase_tail h hc (h.short_ok hg) (hc.short _) me hf)
  refine ⟨_, k, kc, ko, fun [_] => MatOp.ext fun a b => ?_⟩
  have hf := Tame.of_continuous (cm_cWave b).continuous
  change coeff (L.play 0 _) a = coeff ((L.short χ).play 0 (cWave b)) a
    + coeff (K.play 0 (cWave b)) a
  rw [play_zero, play_zero, play_zero, ke hf, funext (me hf)]
  exact congrFun (map_add coeff _ _) a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag
