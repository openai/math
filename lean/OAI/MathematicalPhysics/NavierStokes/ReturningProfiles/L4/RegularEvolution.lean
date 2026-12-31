module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4.Spatial
import all OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4Flow
import OAI.MathematicalPhysics.NavierStokes.Kato.Persistence
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SobolevComparison

/-!
# L⁴ regular evolution, III

* Compactness in the linearized equation
* Agreement with other theories
* Conclusion
-/

open OAI.Analysis
open Fourier.WeightedSobolev HeatKernel VectorCalculus
open scoped NormEstimates

/-!
## Compactness of the linearized Duhamel remainder

At interior integration times, multiplication of the base velocity
by the linearized velocity is compact. First replace the base velocity
by a compactly supported field (using density, to handle tails). Then the product has
an L² kernel of finite-rank evaluation operators, by positive-time
regularization. The Duhamel integrand remains compact even in Bochner
integration in operator norm.
-/

public noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4
open Analysis.Volterra hiding Solves life
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

section

/-- Compactness criterion by approximating an operator-valued Lp function. -/
theorem compact_of_field
    {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {A : α → X →L[ℝ] Y} (ha : MemLp A p μ)
    {T : X → Lp Y p μ} (hT : ∀ x, T x =ᵐ[μ] (A · x)) :
    IsCompactOperator T := by
  let B := ((ContinuousLinearMap.apply ℝ (E := X) Y).compLpL₂ p μ).flip
  have hb a x : B a x =ᵐ[μ] fun i => a i x :=
    (ContinuousLinearMap.apply ℝ Y x).coeFn_compLpL a
  have h : T = B (ha.toLp A) := by
    funext x; apply Lp.ext
    refine (hT x).trans (EventuallyEq.trans ?_ (hb _ x).symm)
    filter_upwards [ha.coeFn_toLp] with i hi
    rw [hi]
  rw [h]
  apply Lp.induction hp (fun a => IsCompactOperator (B a))
  · intro c s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    have he : (B (indicatorConstLp p hs hμ.ne c) : X → Lp Y p μ) =
        indicatorConstLp p hs hμ.ne ∘ c := by
      funext x; apply Lp.ext
      refine (hb _ x).trans (EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm)
      filter_upwards [indicatorConstLp_coeFn (c := c) (p := p) (hs := hs) (hμs := hμ.ne)] with i hi
      rw [hi]
      by_cases h : i ∈ s <;> simp [h]
    rw [he]
    refine (isCompactOperator_id.comp_clm c).continuous_comp
      (LipschitzWith.continuous (K := ⟨μ.real s ^ (1 / p.toReal), by positivity⟩)
        (lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_))
    rw [dist_eq_norm, dist_eq_norm, indicatorConstLp_sub, mul_comm]
    exact norm_indicatorConstLp_le
  · intro _ _ _ _ _ hf hg
    rw [map_add]
    exact hf.add hg
  · exact isClosed_setOfPred_isCompactOperator.preimage B.continuous

variable [SpaceTheory] {f : E} {s t : ℝ}

private theorem eval_reg (hs : 0 < s) (h : s < life f) :
    ∃ A : R3 → E →L[ℝ] R3, Continuous A ∧
      ∀ v, (fderiv ℝ (S s) f v).val =ᵐ[volume] (A · v) := by
  let g (b : E) := (S s b).bcf
  let a (x : R3) (b : E) := g b x
  refine ⟨fun x => fderiv ℝ (a x) f, continuous_iff_continuousAt.mpr (fun x => ?_), fun v => ?_⟩
  · have hp : AnalyticAt ℝ (fun p : R3 × E => (s, p.2, p.1)) (x, f) :=
      analyticAt_const.prod (analyticAt_snd.prod analyticAt_fst)
    have ha : AnalyticAt ℝ (Function.uncurry a) (x, f) := by
      unfold Function.uncurry a g
      simpa only using (analytic_point hs h x).fun_comp_of_eq hp rfl
    exact (ha.contDiffAt.fderiv (g := fun _ => f) (m := 0) contDiffAt_const le_top).continuousAt
  · have hg : AnalyticAt ℝ g f :=
      (bcf_regular hs h).2.fun_comp (analyticAt_const.prod analyticAt_id)
    refine (fderiv_bcf_ae hs h v).trans (Eventually.of_forall fun x => ?_)
    let L := BoundedContinuousFunction.evalCLM (β := R3) ℝ x
    exact DFunLike.congr_fun (L.hasFDerivAt.comp f hg.differentiableAt.hasFDerivAt).fderiv.symm v

private theorem compact_mul (hs : 0 < s) (h : s < life f)
    {P : E →L[ℝ] E →L[ℝ] Tensor2} {B : R3 →L[ℝ] R3 →L[ℝ] Mat 3 3 ℝ}
    (hp : ∀ u v, P u v =ᵐ[volume] fun x => B (u.val x) (v.val x))
    (u : E) : IsCompactOperator ((P u).comp (fderiv ℝ (S s) f)) := by
  let L := fderiv ℝ (S s) f
  have hc : IsClosed {w | IsCompactOperator ((P w).comp L)} :=
    isClosed_setOfPred_isCompactOperator.preimage (P.continuous.clm_comp continuous_const)
  refine closure_minimal ?_ hc ((SpaceTheory.denseRange_incl.dense_image incl.continuous SpaceTheory.dense_test) u)
  rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
  obtain ⟨A, ha, he⟩ := eval_reg hs h
  let K x := (B (w.val x)).comp (A x)
  have hK : Continuous K := (B.continuous.comp hw.continuous).clm_comp ha
  have hK' : HasCompactSupport K := hw'.mono fun x hne heq =>
    hne (by simp [K, heq])
  refine compact_of_field (p := 2) (μ := volume) (by norm_num)
    (hK.memLp_of_hasCompactSupport hK') (fun v => ?_)
  refine (hp (incl w) (L v)).trans ?_
  filter_upwards [SpaceTheory.incl_ae w, he v] with x hx hx'
  change (L v).val x = _ at hx'
  rw [hx, hx']
  rfl

@[expose] def linearized (t : ℝ) (f : E) (s : ℝ) : E →L[ℝ] E :=
  (kernel t s).comp <|
    (outerE (S s f)).comp (fderiv ℝ (S s) f) +
    (outerE.flip (S s f)).comp (fderiv ℝ (S s) f)

theorem compact_linearized (hs : 0 < s) (h : s < life f) (t : ℝ) :
    IsCompactOperator (linearized t f s) :=
  ((compact_mul hs h (B := outerCLM ℝ) outerE_ae (S s f)).add
    (compact_mul hs h (P := outerE.flip) (B := (outerCLM ℝ).flip)
      (fun u v => outerE_ae v u) (S s f))).clm_comp (kernel t s)

omit [SpaceTheory] in
private theorem earlier (h : t < life f) (hs : s ∈ Ioo 0 t) : s < life f :=
  (EReal.coe_lt_coe_iff.mpr hs.2).trans h

private theorem measurable_lin (h : t < life f) :
    AEStronglyMeasurable (linearized t f) (volume.restrict (Ioo 0 t)) := by
  have hk : ContinuousOn (kernel t) (Ioo 0 t) :=
    (SpaceTheory.continuousOn_stokesE.comp (continuousOn_const.sub continuousOn_id)
      (fun _ hs => sub_pos.mpr hs.2)).neg
  have hd : ContinuousOn (fun s => fderiv ℝ (S s) f) (Ioo 0 t) := by
    intro s hs
    have ha : AnalyticAt ℝ (Function.uncurry S) (s, f) := analytic_joint hs.1 (earlier h hs)
    exact (ha.contDiffAt.fderiv (m := 0) (g := fun _ => f)
      contDiffAt_const le_top).continuousAt.continuousWithinAt
  have hc : ContinuousOn (S · f) (Ioo 0 t) := fun s hs =>
    (stability (earlier h hs)).1.comp (f := fun x => (x, f))
      (continuousAt_id.prodMk continuousAt_const) |>.continuousWithinAt
  exact (hk.clm_comp (((outerE.continuous.comp_continuousOn hc).clm_comp hd).add
    ((outerE.flip.continuous.comp_continuousOn hc).clm_comp hd))).aestronglyMeasurable
      measurableSet_Ioo

private def term (t : ℝ) (g : E) (s : ℝ) := kernel t s (flux s (S s g))

private theorem differentiates (h : t < life f) (hs : s ∈ Ioo 0 t) :
    HasFDerivAt (term t · s) (linearized t f s) f :=
  have hd := (analytic_S (earlier h hs)).differentiableAt.hasFDerivAt
  (kernel t s).hasFDerivAt.comp f (outerE.hasFDerivAt_of_bilinear hd hd)

private theorem integral_diff (ht : 0 ≤ t) (h : t < life f) :
    Integrable (linearized t f) (volume.restrict (Ioo 0 t)) ∧
      HasFDerivAt (fun g => ∫ s in Ioo 0 t, term t g s)
        (∫ s in Ioo 0 t, linearized t f s) f := by
  obtain ⟨M, hk⟩ := kernelOn t
  obtain ⟨-, ⟨C, u, hu, hC⟩, ⟨B, hB, hb⟩⟩ := stability h
  obtain ⟨L, hL⟩ := nonlinOn t B hB
  have hi (g : E) (hg : t < life g) : Integrable (term t g) (volume.restrict (Ioo 0 t)) :=
    ((formula hg).integrable ⟨ht, le_rfl⟩).1.mono_set Ioo_subset_Ioc_self
  have hae := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := t))
  refine hasFDerivAt_integral_of_dominated_loc_of_lip' (F := term t)
    (inter_mem hu hb)
    (fun g hg => (hi g hg.2.1).aestronglyMeasurable) (hi f h)
    (measurable_lin h) ?_
    (((Volterra.majorant_integrable hk.order M 0 t t).mul_const (L * C)).1.mono_set Ioo_subset_Ioc_self)
    (hae.mono fun _ => differentiates h)
  filter_upwards [hae] with s hs g hg
  unfold term
  rw [← map_sub, mul_assoc]
  refine (kernel t s).le_of_opNorm_le_of_le (hk.bound hs.1.le hs.2 le_rfl) ?_
  have hs' := Ioo_subset_Icc_self hs
  refine (hL.lip hs' (hg.2.2 hs') (hb.self_of_nhds.2 hs')).trans ?_
  rw [mul_assoc, ← dist_eq_norm, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left
    ((hC s hs.2.le).dist_le_mul g hg.1 f (mem_of_mem_nhds hu)) hL.nonneg

/-- The differentiated Duhamel formula, Bochner in operator norm. -/
theorem linearized_formula (ht : 0 ≤ t) (h : t < life f) :
    IntegrableOn (linearized t f) (Ioo 0 t) ∧
      fderiv ℝ (S t) f = heatE t + ∫ s in Ioo 0 t, linearized t f s := by
  obtain ⟨hi, hd⟩ := integral_diff ht h
  refine ⟨hi, (((heatE t).hasFDerivAt.add hd).congr_of_eventuallyEq (f₁ := S t) ?_).fderiv⟩
  filter_upwards [eventually_lt_life h] with g hg
  rw [Pi.add_apply, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  exact (formula hg).eqn ⟨ht, le_rfl⟩

theorem compact_fderiv (ht : 0 ≤ t) (h : t < life f) :
    IsCompactOperator (fderiv ℝ (S t) f - heatE t : E →L[ℝ] E) := by
  obtain ⟨hi, hd⟩ := linearized_formula ht h
  rw [hd, add_sub_cancel_left]
  refine integral_submodule (compactOperator (RingHom.id ℝ) E E)
    isClosed_setOfPred_isCompactOperator hi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact compact_linearized hs.1 (earlier h hs) t

end

/-!
## On the overlap with bounded data

A bounded mild solution carries L⁴ as long as it lives (Paper IV's
argument with one frozen L∞ factor). Conversely it lives at least as
long as the L⁴ solution, by positive-time regularity. This also
connects to H³ evolution, using the earlier agreement there with bounded
mild solutions.
-/

section

variable [SpaceTheory] {f : E} {T s t : ℝ}
variable {g : Leb ⊤ R3}

open BoundedMild.Mixed (LpSolves)

private theorem compare {u : ℝ → Leb 4 R3} (hu : BoundedMild.Mixed.LpSolves 2 1 f.val T u) :
    T < life f ∧ EqOn (fun t => (S t f).val) u (Icc 0 T) := by
  obtain ⟨_, hk⟩ := BoundedMild.Mixed.kernelOn zero_lt_one exponents power_mem.1
  have e (t) (ht : t ≤ T) (h : t < life f) :
      EqOn (fun s => (S s f).val) u (Icc 0 t) :=
    (full h).unique (hk t) (Volterra.quadraticOn 0 t (BoundedMild.outerLp 4 4 2 ℝ)) (hu.mono ht)
  suffices h : T < life f from ⟨h, e T le_rfl h⟩
  obtain ⟨B, hB⟩ := hu.bdd
  refine (localTheory f).continue_of_bound B (fun t ht hl => ?_)
  rw [← S_eq ht.1]
  change ‖(S t f).val‖ ≤ B
  rw [show (S t f).val = u t from e t ht.2.le hl ⟨ht.1, le_rfl⟩]
  exact hB ⟨ht.1, ht.2.le⟩

private theorem overlap (he : f.val =ᵐ[volume] g) (h : t < BoundedMild.lifespan 1 g) :
    t < life f ∧ (0 ≤ t → (S t f).val =ᵐ[volume] BoundedMild.solution 1 g t) := by
  obtain ⟨v, hv, eq, ae⟩ := NavierStokes.Kato.persist_general zero_lt_one
    (by norm_num) exponents holder (by norm_num [BoundedMild.Mixed.power, heatGain])
    (BoundedMild.solves zero_lt_one h) he
  obtain ⟨hl, hh⟩ := compare (show BoundedMild.Mixed.LpSolves 2 1 f.val t v from ⟨.of_continuousOn hv, eq⟩)
  refine ⟨hl, fun ht => ?_⟩
  rcases ht.eq_or_lt with heq | ht
  · subst t
    rwa [S_zero, BoundedMild.solution_zero zero_lt_one]
  · rw [show (S t f).val = _ from hh ⟨ht.le, le_rfl⟩]
    exact ae t ⟨ht, le_rfl⟩

theorem life_mild (he : f.val =ᵐ[volume] g) : life f = BoundedMild.lifespan 1 g := by
  refine life_ext fun T => ⟨fun h => ?_, fun hg => (overlap he hg).1⟩
  obtain ⟨s, hs, hs'⟩ := EReal.exists_between_coe_real (BoundedMild.lifespan_pos zero_lt_one g)
  have hc : ContinuousOn (fun t => (S t f).bcf) (Icc s T) := by
    intro t ht
    exact (bcf_regular ((EReal.coe_pos.mp hs).trans_le ht.1)
      ((EReal.coe_le_coe_iff.mpr ht.2).trans_lt h)).2.continuousAt.comp
      (f := fun x => (x, f)) (continuousAt_id.prodMk continuousAt_const)
      |>.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := (BoundedMild.solves zero_lt_one hs').bdd
  refine (BoundedMild.localData zero_lt_one g).continue_of_bound (max B C) (fun t ht hl => ?_)
  change ‖BoundedMild.solution 1 g t‖ ≤ _
  rcases le_or_gt t s with hts | hts
  · exact (hB ⟨ht.1, hts⟩).trans (le_max_left ..)
  obtain ⟨hf, eq⟩ := overlap he hl
  rw [← norm_eq_lpTop ((eq ht.1).symm.trans
    (bcf_regular ((EReal.coe_pos.mp hs).trans hts) hf).1)]
  exact (hC _ ⟨hts.le, ht.2.le⟩).trans (le_max_right ..)

theorem ae_mild (he : f.val =ᵐ[volume] g) (ht : 0 ≤ t) (h : t < life f) :
    (S t f).val =ᵐ[volume] BoundedMild.solution 1 g t :=
  (overlap he ((life_mild he) ▸ h)).2 ht

theorem bcf_mild (he : f.val =ᵐ[volume] g) (ht : 0 < t) (h : t < life f) :
    ((S t f).bcf : R3 → R3) = BoundedMild.velocity 1 g t :=
  DFunLike.coe_fn_eq.mpr (contRep_eq ((ae_mild he ht.le h).symm.trans (bcf_regular ht h).1)).symm

omit [SpaceTheory] in
private theorem good : SobolevSolution.Good (.polynomial 3) := SobolevSolution.good_polynomial (by decide)

private theorem incl_toLeb (f : H) : (incl f).val =ᵐ[volume] (f.val.toLp ⊤) :=
  (SpaceTheory.incl_ae f).trans (HartleySpace.toLp_ae good.1 le_top _).symm

theorem life_incl (f : H) : life (incl f) = SobolevSolution.lifespan 1 1 f.val :=
  (life_mild (incl_toLeb f)).trans (BoundedMild.lifespan_toLp good zero_lt_one _)

private theorem mk {v : E} (w : Sobolev 3 R3) (eq : v.val =ᵐ[volume] w.toLp ⊤) :
    ∃ g : H, g.val = w ∧ v = incl g := by
  have ae := eq.trans (HartleySpace.toLp_ae good.1 le_top w)
  let g : H := ⟨w, SpaceTheory.mem_Hsub.mpr (v.solenoidal.congr ae)⟩
  exact ⟨g, rfl, E.ext (ae.trans (SpaceTheory.incl_ae g).symm)⟩

theorem S_incl {f : H} (ht : 0 ≤ t) (h : t < SobolevSolution.lifespan 1 1 f.val) :
    ∃ g : H, g.val = SobolevSolution.solution 1 1 f.val t ∧ S t (incl f) = incl g := by
  have ae := ae_mild (incl_toLeb f) ht ((life_incl f).symm ▸ h)
  rw [BoundedMild.solution_toLp good zero_lt_one ht h] at ae
  exact mk _ ae

end

/-! ## Conclusion -/

theorem proof [SpaceTheory] : FlowTheory := {
  life_pos, solves, maximal, S_zero, life_S, lt_life_S_iff
  S_add f _ _ hs ht := S_add f hs ht
  eventually_lt_life, isOpen_lt_life
  continuousAt_S h := (stability h).1
  lipschitz_S h := (stability h).2.1
  analytic_S, analytic_joint, analytic_translate, backward_unique
  bcf_ae ht h := (bcf_regular ht h).1
  analytic_bcf ht h := (bcf_regular ht h).2
  analytic_point, analytic_spatialJet, spatialJet_apply, fderiv_bcf_ae
  compact_fderiv ht h := compact_fderiv ht.le h
  life_zero, S_zero_data
  life_translate z f := (translates z f).1
  life_rotate Q f := (rotates Q f).1
  lt_life_dilate hr := (dilates hr _ _).1
  S_translate z t f := (translates z f).2 t
  S_rotate Q t f := (rotates Q f).2 t
  S_dilate hr t f := (dilates hr t f).2
  life_mild
  bcf_mild he _ ht h := bcf_mild he ht h
  life_incl, S_incl
  bcf_incl ht h x := by
    obtain ⟨g, he, hg⟩ := S_incl ht h
    rw [hg, bcf_incl, he]
}

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4
