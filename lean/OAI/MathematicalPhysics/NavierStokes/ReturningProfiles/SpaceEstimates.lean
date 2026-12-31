module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.KernelCovariance
import all OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.VelocitySpaces
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.LocalTheory
import OAI.Analysis.VectorCalculus.CutStream
import OAI.Analysis.HeatKernel.SobolevEstimates
import OAI.Analysis.HeatKernel.LebesgueEstimates
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Proof of the spatial prerequisites for Paper V

* Dense inclusion H → E
* Similarity actions
* Heat estimates
-/

open OAI.Analysis
open Calculus.JetBounds Fourier.WeightedSobolev VectorCalculus
open scoped NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceProof

open _root_.MeasureTheory Filter Set
open Sim3
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open scoped ENNReal Topology BoundedContinuousFunction

/-!
## The H³ → L⁴ dense inclusion

Following “Realizing a triple”, extend Sobolev Leray projection to
L⁴ and identify its fixed points to obtain the density of compact
smooth solenoidal fields. As in §7, we use viscosity one.
-/

section Inclusion

local notation "A" => Sobolev 3 R3
local notation "X" => HeatKernel.Leb 4 R3

theorem mem_Hsub {f : A} : f ∈ Hsub ↔ Solenoidal f := (HartleySpace.solenoidal_iff f).symm

theorem mem_Esub {f : X} : f ∈ Esub ↔ Solenoidal f := HeatKernel.mem_closedSpan_solenoidal f

theorem eval_surjective (x : R3) : Function.Surjective (fun f : H => f.val x) := by
  intro v
  obtain ⟨u, hu, hc, hd, hv⟩ := cut_stream v (show 0 < ‖x‖ + 1 by positivity)
  obtain ⟨u, rfl⟩ := HartleySpace.Test.exists_sob ⟨hu, hc⟩ 3
  exact ⟨⟨u, SpaceProof.mem_Hsub.mpr ((solenoidal_iff_coordDivergence (hu.of_le (by simp))).mpr hd)⟩,
    hv x (by simp)⟩

theorem dense_test : Dense {f : H | f.IsTest} := by
  intro f
  rw [closure_subtype]
  refine closure_mono ?_ (HartleySpace.mem_closure_solenoidal 0 (SpaceProof.mem_Hsub.mp f.property))
  rintro g ⟨hs, hd, hc, -⟩
  exact ⟨⟨g, SpaceProof.mem_Hsub.mpr hs⟩, ⟨hd, hc⟩, rfl⟩

theorem order : 2 ≤ (Weight.polynomial 3).order := by decide

theorem exists_testSub : ∃ M : Submodule ℝ H, ∀ f : H, f ∈ M ↔ f.IsTest := by
  refine ⟨{ carrier := {f | f.IsTest}
            add_mem' := ?_
            zero_mem' := ?_
            smul_mem' := ?_ }, fun _ => Iff.rfl⟩
  · rintro f g ⟨hd, hc⟩ ⟨hd', hc'⟩
    change HartleySpace.Test (f.val + g.val : A)
    rw [funext (HartleySpace.add_apply order f.val g.val)]
    exact ⟨hd.add hd', hc.add hc'⟩
  · change HartleySpace.Test (0 : A)
    rw [funext (HartleySpace.zero_apply (E := R3) order)]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩
  · rintro c f ⟨hd, hc⟩
    change HartleySpace.Test (c • f.val : A)
    rw [funext (HartleySpace.smul_apply order c f.val)]
    exact ⟨hd.const_smul c, hc.smul_left (f := fun _ => c)⟩

/-! ### Ambient inclusion and restriction -/

def emb : A →L[ℝ] X := HartleySpace.toLp 4

theorem emb_ae (f : A) : emb f =ᵐ[volume] f := HartleySpace.toLp_ae order (by norm_num) f

theorem dense_emb : DenseRange emb := by
  refine (Lp.dense_hasCompactSupport_contDiff (by norm_num)).mono ?_
  rintro f ⟨g, h, hc, hd⟩
  obtain ⟨u, rfl⟩ := HartleySpace.Test.exists_sob ⟨hd, hc⟩ 3
  exact ⟨u, Lp.ext ((emb_ae u).trans h.symm)⟩

theorem incl_ae : ∀ f : H, (incl f).val =ᵐ[volume] f.val := by
  have h (f : H) : emb f.val ∈ Esub :=
    SpaceProof.mem_Esub.mpr ((SpaceProof.mem_Hsub.mp f.property).congr (emb_ae f.val).symm)
  exact HartleySpace.realizeFrom incl rfl ((emb.comp Hsub.subtypeL).codRestrict Esub h)
    fun f => emb_ae f.val

theorem incl_injective : Function.Injective incl := by
  intro f g h
  refine Subtype.ext (HartleySpace.ext_ae ((SpaceProof.incl_ae f).symm.trans ?_))
  rw [h]
  exact SpaceProof.incl_ae g

theorem bcf_incl (f : H) (x : R3) : (incl f).bcf x = f.val x := by
  have h : (incl f).bcf = f.val.toBoundedContinuous := by
    apply E.bcf_eq
    rw [funext (HartleySpace.toBoundedContinuous_apply order f.val)]
    exact SpaceProof.incl_ae f
  rw [h, HartleySpace.toBoundedContinuous_apply order]

theorem goodRep_incl (f : H) : GoodRep (incl f) := by
  rw [GoodRep, funext (SpaceProof.bcf_incl f)]
  exact SpaceProof.incl_ae f

/-! ### The L⁴ Leray projection -/

def lerayH : A →L[ℝ] H :=
  HartleySpace.leray.codRestrict Hsub fun f => HartleySpace.leray_leray f

def lerayE : X →L[ℝ] E :=
  (incl.comp lerayH).toLinearMap.extendOfNorm emb.toLinearMap

theorem incl_val (f : H) : (incl f).val = emb f.val :=
  Lp.ext ((SpaceProof.incl_ae f).trans (emb_ae _).symm)

theorem lerayE_emb (f : A) : lerayE (emb f) = incl (lerayH f) := by
  refine LinearMap.extendOfNorm_eq (f := (incl.comp lerayH).toLinearMap)
    (e := emb.toLinearMap) dense_emb ?_ f
  obtain ⟨C, hC, hb⟩ := HeatKernel.leray_lp ℝ (p := 4) (by norm_num) (by norm_num)
  refine ⟨C, fun u => ?_⟩
  change ‖(incl (lerayH u)).val‖ ≤ C * ‖emb u‖
  rw [incl_val, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul hC.le,
    ofReal_norm, ofReal_norm, Lp.enorm_def, Lp.enorm_def,
    eLpNorm_congr_ae (emb_ae _), eLpNorm_congr_ae (emb_ae u)]
  exact hb u

/-!
To pass "the complementary projection is curl-free" from H³ to L⁴,
use heat regularization.
-/

open Analysis.HeatKernel.KernelOperators

variable {t : ℝ}

theorem hp : 1 ≤ (4 : ℝ≥0∞) := Fact.out

theorem continuous_pds_heat (ht : 0 < t) (is : List (Fin 3)) (x : R3) :
    Continuous (fun u : X => iteratedPartialDeriv is (HeatKernel.heat t u) x) := by
  obtain ⟨r, hr⟩ := HeatKernel.YoungTriple.exists_left hp le_top
  have : Fact (1 ≤ r) := ⟨hr.le_left⟩
  refine (HeatKernel.convolutionPointLp (scale ℝ R3) hr.holder x (asLp r (iteratedPartialDeriv is (HeatKernel.gaussianKernel t)))).continuous.congr
    fun u => ?_
  rw [evolutionOperator_heat.iteratedPartialDeriv_eq ht hp (Lp.memLp u) is]
  exact eval_eq _ hr.holder (((solution_gaussianKernel _).solution_diff is).lp_ae ht) .rfl x

theorem continuous_curl_heat (ht : 0 < t) (x : R3) :
    Continuous (fun u : X => curl (HeatKernel.heat t u) x) := by
  simp_rw [curl_op.apply]
  exact continuous_finsetSum _ fun i _ => (curlCoeff i).continuous.comp
    (continuous_pds_heat ht [i] x)

theorem curl_heat_emb (ht : 0 < t) {f : A} (hf : HartleySpace.leray f = 0) :
    curl (HeatKernel.heat t (SpaceProof.emb f)) = 0 := by
  have h : BoundedContDiff 1 f := hartleySpace_bc (by decide) _
  have hc : curl f = 0 := by
    have hb : (Weight.polynomial 2).up 1 ≤ Weight.polynomial 3 := le_rfl
    ext1 x
    rw [← HartleySpace.curl_apply hb h.contDiff x, (HartleySpace.curl_eq_zero_iff hb f).mpr hf,
      HartleySpace.zero_apply le_rfl]
    rfl
  rw [HeatKernel.heat_congr ht (emb_ae f), HeatKernel.curl_heat_comm ht h, hc]
  simp [HeatKernel.heat, ht.ne']

theorem curl_heat_residual (ht : 0 < t) (f : X) :
    curl (HeatKernel.heat t (f - (lerayE f).val : X)) = 0 := by
  ext1 x
  induction f using dense_emb.induction_on with
  | hp =>
    exact isClosed_eq ((continuous_curl_heat ht x).comp
      (continuous_id.sub lerayE.continuous.subtype_val)) continuous_const
  | ih f =>
    rw [lerayE_emb, incl_val, ← map_sub, curl_heat_emb ht]
    change HartleySpace.leray (f - HartleySpace.leray f) = 0
    rw [map_sub, HartleySpace.leray_leray, sub_self]

/-!
For solenoidal data it follows that the residual's heat flow
is stationary. Since it tends to zero at infinity, the residual
is zero.
-/

theorem tendsto_heat_atTop (u : X) (x : R3) :
    Tendsto (fun t : ℝ => HeatKernel.heat t u x) atTop (𝓝 0) := by
  obtain ⟨C, -, hb⟩ := HeatKernel.norm_heatLp_le (p := 4) (d := 3) (𝕜 := ℝ) (E := R3) le_top 1
  have h : HeatKernel.heatGain 3 4 ⊤ < 0 := by norm_num [HeatKernel.heatGain]
  have hlim : Tendsto (fun t => C * t ^ HeatKernel.heatGain 3 4 ⊤ * ‖u‖) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (neg_pos.mpr h)).const_mul C).mul_const ‖u‖
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hc : Continuous (HeatKernel.heat t u) := (HeatKernel.contDiff_heat ht hp (Lp.memLp u)).continuous
  exact (HeatKernel.norm_le_lpTop (HeatKernel.heatLp_ae le_top ht u) hc x).trans
    ((HeatKernel.heatLp 4 ⊤ t).le_of_opNorm_le (hb ht (sector_ofReal (𝕜 := ℝ) ht.le)) u)

theorem zero_of_heat_curl_free (u : E)
    (hu : ∀ t : ℝ, 0 < t → curl (HeatKernel.heat t u.val) = 0) : u = 0 := by
  have hm := Lp.memLp u.val
  have hs := SpaceProof.mem_Esub.mp u.property
  have hd (x : R3) (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => HeatKernel.heat s u.val x) 0 t := by
    have ht' : 0 < RCLike.re t := ht
    have he := curl_curl ((HeatKernel.contDiff_heat ht' hp hm).contDiffAt (x := x) |>.of_le (by decide))
    rw [hu _ ht, HeatKernel.Solenoidal.coordDivergence_heat hs ht' hp hm, curl_op.zero, grad_op.zero, Pi.zero_apply] at he
    exact (evolutionOperator_heat.deriv ht' hp hm x).congr_deriv (sub_eq_zero.mp he.symm).symm
  have he (t : ℝ) (ht : 0 < t) : HeatKernel.heat t u.val = 0 := by
    ext1 x
    refine tendsto_nhds_unique tendsto_const_nhds ((tendsto_heat_atTop u.val x).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (hd x r hr).differentiableAt.differentiableWithinAt)
      (fun _ hr => (hd x _ hr).deriv) hs ht
  have hc : Tendsto (fun t : ℝ => HeatKernel.heatLp 4 4 t u.val) (𝓝[>] 0) (𝓝 u.val) := by
    have ha := (continuousOn_heatLp_apply (by norm_num) 1 u.val (0 : ℝ) (sector_ofReal (𝕜 := ℝ) le_rfl)).mono
      (show Ioi (0 : ℝ) ⊆ HeatKernel.heatSector 1 from fun _ ht => sector_ofReal (𝕜 := ℝ) (le_of_lt ht))
    simpa [ContinuousWithinAt, heatLp_zero] using ha
  refine Subtype.ext (tendsto_nhds_unique (hc.congr' ?_) tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change HeatKernel.heatLp 4 4 t u.val = 0
  refine Lp.ext ((HeatKernel.heatLp_ae le_rfl ht u.val).trans ?_)
  rw [he t ht]
  exact (Lp.coeFn_zero ..).symm

theorem lerayE_fixed (u : E) : lerayE u.val = u :=
  (sub_eq_zero.mp (zero_of_heat_curl_free (u - lerayE u.val)
    (fun _ ht => curl_heat_residual ht u.val))).symm

theorem denseRange_incl : DenseRange incl := by
  have h (f : X) : lerayE f ∈ closure (range incl) := by
    induction f using dense_emb.induction_on with
    | hp => exact isClosed_closure.preimage lerayE.continuous
    | ih f => rw [lerayE_emb]; exact subset_closure (mem_range_self _)
  intro u
  simpa only [lerayE_fixed] using h u.val

end Inclusion

/-!
## Velocity action of Euclidean similarities

We treat the three actions together, using triples `(r,Q,z)`
to send u(x) to r Q u(Q⁻¹ (rx + z)). This acts on L⁴ scaling
norm by |r|^(1/4), and is jointly continuous (even at r = 0).
It preserves solenoidality; by density we need only check this
for H³ data.

Also transport bounded continuous representatives (if they do not
exist, the zero fallback still transforms covariantly).
-/

section Similarity

local notation "X" => HeatKernel.Leb 4 R3

/-! ### Action on representatives -/

variable (p : Sim3) {u v : R3 → R3}

def rigid : R3 ≃ₜ R3 :=
  (Homeomorph.addRight p.2.2).trans p.2.1.symm.toHomeomorph

theorem rigid_volume : MeasurePreserving (rigid p) volume volume :=
  p.2.1.symm.measurePreserving.comp (measurePreserving_add_right volume p.2.2)

theorem act_rigid (x : R3) : act p u x = p.1 • p.2.1 (u (rigid p (p.1 • x))) := rfl

theorem act_add : act p (u + v) = act p u + act p v :=
  funext fun _ => by simp [act, smul_add]

theorem act_smul (c : ℝ) : act p (c • u) = c • act p u :=
  funext fun _ => by simp [act, smul_comm p.1 c]

theorem act_congr (h : u =ᵐ[volume] v) : act p u =ᵐ[volume] act p v := by
  by_cases hp : p.1 = 0
  · filter_upwards with x; simp [act, hp]
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume hp).ae
    ((rigid_volume p).quasiMeasurePreserving.ae h)] with x hx
  simp [act_rigid, hx]

theorem memLp_dilation (hu : MemLp u 4 volume) {r : ℝ} (hr : r ≠ 0) :
    MemLp (fun x => u (r • x)) 4 volume := by
  refine (integrable_norm_rpow_iff (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume hr)) (by norm_num) (by norm_num)).mp ?_
  exact (hu.integrable_norm_rpow (by norm_num) (by norm_num)).comp_smul hr

theorem memLp_act (hu : MemLp u 4 volume) : MemLp (act p u) 4 volume := by
  by_cases hp : p.1 = 0
  · have e : act p u = 0 := funext (fun _ => by simp [act, hp])
    rw [e]; exact MemLp.zero
  exact ((O3.op p.2.1).comp_memLp' (memLp_dilation
    (hu.comp_measurePreserving (rigid_volume p)) hp)).const_smul p.1

theorem integral_act :
    ∫ x, ‖act p u x‖ ^ 4 = |p.1| * ∫ x, ‖u x‖ ^ 4 := by
  have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  simp only [act_rigid, norm_smul, LinearIsometryEquiv.norm_map, mul_pow, Real.norm_eq_abs,
    integral_const_mul]
  rw [Measure.integral_comp_smul _ (fun x => ‖u (rigid p x)‖ ^ 4),
    (rigid_volume p).integral_comp (rigid p).measurableEmbedding (fun x => ‖u x‖ ^ 4),
    hfin, abs_inv, abs_pow, smul_eq_mul, ← mul_assoc]
  by_cases hp : p.1 = 0
  · simp [hp]
  field_simp

/-! ### Action on L⁴ -/

variable {f : X}

theorem norm_L4 (h : f =ᵐ[volume] u) :
    ‖f‖ = (∫ x, ‖u x‖ ^ 4) ^ (1/4 : ℝ) := by
  rw [Lp.norm_def, eLpNorm_congr_ae h,
    ((Lp.memLp f).ae_eq h).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

theorem integrable_L4 (h : f =ᵐ[volume] u) : Integrable (fun x => ‖u x‖ ^ 4) := by
  simpa using ((Lp.memLp f).ae_eq h).integrable_norm_rpow (by norm_num) (by norm_num)

def gain : ℝ := |p.1| ^ (1/4 : ℝ)

theorem gain_cont : Continuous gain :=
  continuous_fst.abs.rpow_const fun _ => .inr (by norm_num)

def actL : X →ₗ[ℝ] X where
  toFun f := (memLp_act p (Lp.memLp f)).toLp _
  map_add' f g := Eq.trans (MemLp.toLp_congr _ _ ((act_congr p (Lp.coeFn_add f g)).trans
    (.of_forall (congrFun (act_add p))))) (MemLp.toLp_add _ _)
  map_smul' c f := Eq.trans (MemLp.toLp_congr _ _ ((act_congr p (Lp.coeFn_smul c f)).trans
    (.of_forall (congrFun (act_smul p c))))) (MemLp.toLp_const_smul _ _)

theorem actL_rep (h : f =ᵐ[volume] u) : actL p f =ᵐ[volume] act p u :=
  ((memLp_act p (Lp.memLp f)).coeFn_toLp).trans (act_congr p h)

theorem norm_actL (f : X) : ‖actL p f‖ = gain p * ‖f‖ := by
  rw [norm_L4 (actL_rep p .rfl), integral_act, Real.mul_rpow (by positivity) (by positivity),
    norm_L4 (f := f) .rfl]
  rfl

def actCL : X →L[ℝ] X := (actL p).mkContinuous _ fun f => (norm_actL p f).le

/-! ### Restricting to the solenoidal subspace -/

theorem solenoidal_act (hu : ContDiff ℝ 1 u) (hs : Solenoidal u) :
    Solenoidal (act p u) := by
  rcases p with ⟨r, Q, z⟩
  let v (y : R3) := Q (u (Q⁻¹ y))
  change Solenoidal (fun x => r • v (r • x + z))
  rw [solenoidal_iff_coordDivergence (by dsimp [v]; fun_prop)]
  ext1 x
  rw [coordDivergence_op.const_smul, coordDivergence_op.comp_smul (fun y => v (y + z)), coordDivergence_op.comp_add_right,
    divg_rotate, (solenoidal_iff_coordDivergence hu).mp hs, Pi.zero_apply, smul_zero, smul_zero]
  rfl

theorem mem_actCL (f : E) : actCL p f.val ∈ Esub := by
  induction f using SpaceProof.denseRange_incl.induction_on with
  | hp => exact isClosed_Esub.preimage ((actCL p).continuous.comp continuous_subtype_val)
  | ih f =>
    exact SpaceProof.mem_Esub.mpr ((solenoidal_act p (HartleySpace.contDiff (k := 1) (by decide) _)
      (SpaceProof.mem_Hsub.mp f.property)).congr (actL_rep p (SpaceProof.incl_ae f)).symm)

theorem action_val (f : E) : (action p f).val = actCL p f.val := by
  have h : ∀ g : E, (action p g).val =ᵐ[volume] act p g.val := by
    exact HartleySpace.realizeFrom (action p) rfl
      (((actCL p).comp Esub.subtypeL).codRestrict Esub (mem_actCL p)) fun g => actL_rep p .rfl
  exact Lp.ext ((h f).trans (actL_rep p .rfl).symm)

theorem action_rep {f : E} (h : f.val =ᵐ[volume] u) :
    (action p f).val =ᵐ[volume] act p u := by
  rw [action_val]
  exact actL_rep p h

theorem norm_action (f : E) : ‖action p f‖ = gain p * ‖f‖ := by
  change ‖(action p f).val‖ = _
  rw [action_val]
  exact norm_actL p f.val

/-! ### Joint continuity -/

/-- On a field with continuous representative: test strong continuity
via distances to compact fields. For the fourth power of each distance
the only tail comes with an explicit scaling law. -/
theorem continuous_act (h : f =ᵐ[volume] u) (hu : Continuous u) :
    Continuous (fun p => actCL p f) := by
  refine continuous_iff_continuousAt.mpr fun p => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g, ⟨v, hv, hc, hd⟩, hp⟩ :=
    (Lp.dense_hasCompactSupport_contDiff (by norm_num)).exists_dist_lt (actCL p f) (half_pos hε)
  let err (p : Sim3) (x : R3) := ‖act p u x - v x‖ ^ 4 - ‖act p u x‖ ^ 4
  have he : Continuous (fun p => ∫ x, err p x) := by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support hc ?_ ?_
    · have := hd.continuous
      simp only [err, act]
      apply Continuous.continuousOn
      fun_prop
    intro q x _ hx
    simp [err, image_eq_zero_of_notMem_tsupport hx]
  have eq (q : Sim3) : dist (actCL q f) g =
      ((∫ x, err q x) + |q.1| * ∫ x, ‖u x‖ ^ 4) ^ (1/4 : ℝ) := by
    have hs : (actCL q f - g : X) =ᵐ[volume] fun x => act q u x - v x :=
      (Lp.coeFn_sub ..).trans ((actL_rep q h).sub hv)
    simp only [err]
    rw [integral_sub (integrable_L4 hs) (integrable_L4 (actL_rep q h)), integral_act,
      sub_add_cancel, dist_eq_norm, norm_L4 hs]
  have hdist : Continuous (fun q => dist (actCL q f) g) := by
    simp_rw [eq]
    exact (he.add (continuous_fst.abs.mul continuous_const)).rpow_const
      fun _ => .inr (by norm_num)
  filter_upwards [(hdist.tendsto p).eventually (gt_mem_nhds hp)] with q hq
  rw [← add_halves ε]
  exact (dist_triangle_right _ _ g).trans_lt (add_lt_add hq hp)

theorem continuous_action :
    Continuous (fun z : Sim3 × E => action z.1 z.2) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  simp only [Function.comp_def, action_val]
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨C, hC⟩ := ((gain_cont.comp continuous_fst).tendsto z).isBoundedUnder_le.eventually_le
  refine HartleySpace.tendsto_clm_dense (L := fun w : Sim3 × E => actCL w.1) (T := actCL z.1)
    C ?_ (Lp.dense_hasCompactSupport_contDiff (by norm_num)) ?_
    (continuous_snd.subtype_val.tendsto z)
  · exact hC.mono fun w hw x => (norm_actL w.1 x).trans_le
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  rintro f ⟨u, h, -, hd⟩
  exact ((continuous_act h hd.continuous).comp continuous_fst).tendsto z

/-! ### Bounded continuous representatives -/

theorem action_inv (hp : p.1 ≠ 0) (f : E) :
    action p.reverse (action p f) = f := by
  refine E.ext ((SpaceProof.action_rep _ (SpaceProof.action_rep p (f := f) .rfl)).trans ?_)
  filter_upwards with x
  simp [reverse, act, smul_add, hp]

def actBCF (u : R3 →ᵇ R3) : R3 →ᵇ R3 :=
  .ofNormedAddCommGroup (act p u)
    (by unfold act; fun_prop)
    (‖p.1‖ * ‖u‖) (fun x => by
      rw [act, norm_smul, p.2.1.norm_map]
      exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _))

theorem goodRep_action {f : E} (hf : GoodRep f) : GoodRep (action p f) :=
  goodRep_of_ae (u := actBCF p f.bcf) (SpaceProof.action_rep p hf)

theorem bcf_fail {f : E} (hf : ¬ GoodRep f) : f.bcf = 0 := by
  rw [E.bcf, HeatKernel.contRep, dite_eq_right]
  rintro ⟨u, hu⟩
  exact hf (goodRep_of_ae hu.symm)

theorem bcf_action (f : E) (x : R3) : (action p f).bcf x = act p f.bcf x := by
  by_cases hf : GoodRep f
  · rw [E.bcf_eq (u := actBCF p f.bcf) (SpaceProof.action_rep p hf)]
    rfl
  rw [bcf_fail hf]
  by_cases hp : p.1 = 0
  · have hz : (action p f).bcf = 0 := by
      refine E.bcf_eq ((SpaceProof.action_rep p .rfl).trans ?_)
      filter_upwards with y; simp [act, hp]
    simp [hz, act, hp]
  · have hh : ¬ GoodRep (action p f) := fun h => hf (by
      rw [← SpaceProof.action_inv p hp f]
      exact goodRep_action _ h)
    simp [bcf_fail hh, act]

end Similarity

/-!
## Concluding the spatial prerequisites

Transfer heat estimates and heat/Stokes covariance to solenoidal L⁴.
-/

section Heat

variable {t s : ℝ}
theorem le24 : (2 : ℝ≥0∞) ≤ 4 := by norm_num

theorem heatE_val (ht : 0 ≤ t) : ∀ f : E, (heatE t f).val = HeatKernel.heatLp 4 4 t f.val := by
  refine HartleySpace.realizing_spec (p := fun L : E →L[ℝ] E => ∀ f, (L f).val = HeatKernel.heatLp 4 4 t f.val)
    ⟨((HeatKernel.heatLp 4 4 t).comp Esub.subtypeL).codRestrict Esub ?_, fun _ => rfl⟩
  intro f
  change HeatKernel.heatLp 4 4 t f.val ∈ Esub
  rcases ht.eq_or_lt with rfl | ht
  · rw [HeatKernel.KernelOperators.heatLp_zero]
    exact f.property
  have hs := SpaceProof.mem_Esub.mp f.property
  exact SpaceProof.mem_Esub.mpr (HeatKernel.solenoidal_heatLp (hf := hs) le_rfl ht)

theorem stokesE_val (ht : 0 < t) : ∀ f : Tensor2, (stokesE t f).val = HeatKernel.stokesLp 2 4 t f := by
  refine HartleySpace.realizing_spec (p := fun L : Tensor2 →L[ℝ] E => ∀ f, (L f).val = HeatKernel.stokesLp 2 4 t f)
    ⟨(HeatKernel.stokesLp 2 4 t).codRestrict Esub ?_, fun _ => rfl⟩
  intro f
  exact SpaceProof.mem_Esub.mpr (HeatKernel.solenoidal_stokesLp le24 ht f)

theorem heatE_zero (f : E) : heatE 0 f = f := by
  apply Subtype.ext
  rw [SpaceProof.heatE_val le_rfl, HeatKernel.KernelOperators.heatLp_zero]
  rfl

theorem heatE_heatE (ht : 0 ≤ t) (hs : 0 ≤ s) (f : E) :
    heatE t (heatE s f) = heatE (t+s) f := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [SpaceProof.heatE_zero, zero_add]
  rcases hs.eq_or_lt with rfl | hs
  · rw [SpaceProof.heatE_zero, add_zero]
  apply Subtype.ext
  rw [SpaceProof.heatE_val ht.le, SpaceProof.heatE_val hs.le, SpaceProof.heatE_val (add_pos ht hs).le]
  exact HeatKernel.heatLp_heatLp le_rfl le_rfl ht hs _

theorem heatE_stokesE (ht : 0 ≤ t) (hs : 0 < s) (f : Tensor2) :
    heatE t (stokesE s f) = stokesE (t+s) f := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [SpaceProof.heatE_zero, zero_add]
  apply Subtype.ext
  rw [SpaceProof.heatE_val ht.le, SpaceProof.stokesE_val hs, SpaceProof.stokesE_val (add_pos ht hs)]
  exact HeatKernel.heatLp_stokesLp le24 le_rfl ht hs _

def post (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (X →L[ℝ] E) →ₗᵢ[ℝ] (X →L[ℝ] HeatKernel.Leb 4 R3) :=
  Esub.subtypeₗᵢ.postcomp

theorem heat_post (ht : 0 ≤ t) :
    post E (heatE t) = (HeatKernel.heatLp 4 4 t).comp Esub.subtypeL :=
  ContinuousLinearMap.ext (SpaceProof.heatE_val ht)

theorem stokes_post (ht : 0 < t) : post Tensor2 (stokesE t) = HeatKernel.stokesLp 2 4 t :=
  ContinuousLinearMap.ext (SpaceProof.stokesE_val ht)

theorem norm_heatE_le_one (ht : 0 ≤ t) : ‖heatE t‖ ≤ 1 := by
  rw [← (post E).norm_map, heat_post ht]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) (HeatKernel.KernelOperators.norm_heatLp_real_le (𝕜 := ℝ) 4 ht)).trans
      Esub.norm_subtypeL_le

theorem stokesE_bound : ∃ C > 0, ∀ t > 0, ‖stokesE t‖ ≤ C * t ^ (-7/8 : ℝ) := by
  obtain ⟨C, hC, h⟩ := HeatKernel.norm_stokesLp_le (𝕜 := ℝ) le24 1
  refine ⟨C, hC, fun t ht => ?_⟩
  rw [← (post Tensor2).norm_map, stokes_post ht,
    show -7/8 = HeatKernel.heatGain 3 2 4 - 1/2 by norm_num [HeatKernel.heatGain]]
  exact h ht (HeatKernel.KernelOperators.sector_ofReal (𝕜 := ℝ) ht.le)

theorem continuousOn_stokesE : ContinuousOn stokesE (Ioi 0) := by
  have h : ContinuousOn (HeatKernel.stokesLp (𝕜 := ℝ) 2 4) (Ioi 0) :=
    fun _ ht => (HeatKernel.differentiableAt_stokesLp le24 ht).continuousAt.continuousWithinAt
  exact (post Tensor2).isometry.comp_continuousOn_iff.mp (h.congr fun _ => stokes_post)

theorem continuousOn_heatE_apply (f : E) : ContinuousOn (fun t => heatE t f) (Ici 0) := by
  have hs : Ici (0 : ℝ) ⊆ HeatKernel.heatSector 1 := fun _ => HeatKernel.KernelOperators.sector_ofReal (𝕜 := ℝ)
  exact Esub.subtypeₗᵢ.isometry.comp_continuousOn_iff.mp
    (((HeatKernel.KernelOperators.continuousOn_heatLp_apply (by norm_num) 1 f.val).mono hs).congr
      fun _ ht => SpaceProof.heatE_val ht f)

/-! ### Transfer pointwise covariance -/

open Analysis.HeatKernel.KernelOperators

variable {f g : E} {u v : R3 → R3}

theorem Hrep (ht : 0 ≤ t) (h : f.val =ᵐ[volume] u) :
    (heatE t f).val =ᵐ[volume] HeatKernel.heat t u := by
  rcases ht.eq_or_lt with rfl | ht
  · rwa [SpaceProof.heatE_zero, HeatKernel.heat_zero]
  rw [SpaceProof.heatE_val ht.le]
  exact (evolutionOperator_heat.conv (z := t) ht).op_ae le_rfl h

theorem Srep (ht : 0 < t) (hf : f.val =ᵐ[volume] u) (hg : g.val =ᵐ[volume] v) :
    (stokesE t (outerE f g)).val =ᵐ[volume] HeatKernel.stokes t (fun x => outer (u x) (v x)) := by
  rw [SpaceProof.stokesE_val ht]
  refine ((evolutionOperator_stokes ℝ).conv (z := t) ht).op_ae le24 ((outerE_ae ..).trans ?_)
  filter_upwards [hf, hg] with x hx hx' using by rw [hx, hx']

theorem ext (hf : f.val =ᵐ[volume] u) (hg : g.val =ᵐ[volume] v) (h : u = v) : f = g :=
  E.ext ((h ▸ hf : f.val =ᵐ[volume] v).trans hg.symm)

theorem heatE_action {p : Sim3} (ht : 0 ≤ t) (hp : 0 < p.1) (f : E) :
    heatE t (action p f) = action p (heatE (p.1^2 * t) f) :=
  ext (Hrep ht (SpaceProof.action_rep p .rfl)) (SpaceProof.action_rep p (Hrep (by positivity) .rfl)) (heat_act ht hp _)

theorem smul_rep (c : ℝ) (hf : f.val =ᵐ[volume] u) :
    (c • f).val =ᵐ[volume] c • u :=
  (Lp.coeFn_smul c f.val).trans (hf.const_smul c)

theorem stokesE_action {p : Sim3} (ht : 0 < t) (hp : 0 < p.1) (f : E) :
    stokesE t (outerE (action p f) (action p f)) =
      p.1^2 • action p (stokesE (p.1^2 * t) (outerE f f)) :=
  ext (Srep ht (SpaceProof.action_rep p .rfl) (SpaceProof.action_rep p .rfl))
    (smul_rep _ (SpaceProof.action_rep p (Srep (by positivity) .rfl .rfl))) (stokes_act ht hp _)

end Heat

public theorem proof : SpaceTheory := {
  eval_surjective,
  mem_Hsub, mem_Esub, incl_ae, goodRep_incl, bcf_incl, incl_injective, denseRange_incl,
  dense_test, exists_testSub, action_rep, bcf_action, norm_action, continuous_action, action_inv,
  heatE_val, stokesE_val, heatE_zero, heatE_heatE, heatE_stokesE, norm_heatE_le_one,
  stokesE_bound, continuousOn_stokesE, continuousOn_heatE_apply, heatE_action,
  stokesE_action
}

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceProof
