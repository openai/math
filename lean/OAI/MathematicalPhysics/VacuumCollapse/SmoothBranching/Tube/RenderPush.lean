module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Directed smoothing

Compact kernels and their action on functions in Euclidean space.
Used both for local mollification and in support-preserving parametrices.
We consider also kernels with signed weights (later, moments yield the
symmetry and cancellation we need). The sign convention is that support
moves *forward* along the tube of velocities in the support of the kernel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions

open _root_.Filter Set MeasureTheory
open scoped Topology ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem integral_exists :
    ∃ g : (X → E) →ₗ[ℝ] E, ∀ (f), Integrable f μ → g f = ∫ x, f x ∂μ := by
  let S : Submodule ℝ (X → E) :=
    { carrier := {f | Integrable f μ}
      zero_mem' := integrable_zero ..
      add_mem' := fun hx hy => Integrable.add hx hy
      smul_mem' := fun r _ hx => Integrable.smul r hx }
  let L : S →ₗ[ℝ] E :=
    { toFun := fun f => ∫ x, f.1 x ∂μ
      map_add' := fun f g => integral_add f.2 g.2
      map_smul' := fun r f => integral_smul r f.1 }
  obtain ⟨g, hg⟩ := L.exists_extend
  exact ⟨g, fun f hf => LinearMap.congr_fun hg ⟨f,hf⟩⟩

/-- Linear extension. -/
def hamInt : (X → E) →ₗ[ℝ] E := (integral_exists μ).choose

theorem hamInt_of_integrable {f : X → E} (hf : Integrable f μ) :
    hamInt μ f = ∫ x, f x ∂μ :=
  (integral_exists μ).choose_spec f hf

end

section
variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X]
  [IsLocallyFiniteMeasure (volume : Measure X)]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {K : Set X} {m : ℕ∞ω} {F : Y × X → E}

attribute [local instance] Measure.Subtype.measureSpace
private def integralL [CompactSpace K] : C(K, E) →L[ℝ] E := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have : IsFiniteMeasure (volume : Measure K) :=
    ⟨(Measure.Subtype.volume_univ hk.measurableSet.nullMeasurableSet).trans_lt
      hk.measure_lt_top⟩
  have h (f : C(K, E)) : Integrable f volume :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(K, E) →ₗ[ℝ] E :=
    { toFun := fun f => ∫ x, f x
      map_add' := fun f g => integral_add (h f) (h g)
      map_smul' := fun r f => integral_smul r f }
  refine L.mkContinuous ((volume : Measure K).real univ) fun f => ?_
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)

theorem integral_smooth (hk : IsCompact K) (hf : ContDiff ℝ m F) (hm : m ≠ ω) :
    ContDiff ℝ m (fun y => ∫ x in K, F (y, x)) ∧
    (m ≠ 0 → ∀ y v, fderiv ℝ (fun y => ∫ x in K, F (y, x)) y v =
      ∫ x in K, fderiv ℝ (fun y => F (y,x)) y v) := by
  have := isCompact_iff_compactSpace.mp hk
  let γ : C(K, X) := ⟨_, continuous_subtype_val⟩
  let w := fun y => ContinuousMap.mkD (fun t => F (y, γ t)) 0
  have e (y) (x : K) : w y x = F (y,x) :=
    congrArg (fun f : C(K, E) => f x)
      (ContinuousMap.mkD_of_continuous
        (hf.continuous.comp (continuous_const.prodMk γ.continuous)))
  have e' : (fun y => ∫ x in K, F (y, x)) = integralL ∘ w := by
    funext y
    change _ = ∫ x : K, w y x
    simp only [e]
    exact (integral_subtype hk.measurableSet _).symm
  have hw : ContDiff ℝ m w :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_mkD (fun _ => hf.contDiffAt) hm
  rw [e']
  refine ⟨integralL.contDiff.comp hw, fun hn y v => ?_⟩
  have d := hw.differentiable hn y
  rw [fderiv_comp y integralL.differentiableAt d, ContinuousLinearMap.fderiv]
  change ∫ (x : K), fderiv ℝ w y v x = _
  have t (x : K) : fderiv ℝ w y v x = fderiv ℝ (fun y => F (y,x)) y v := by
    rw [show (fun y => F (y,x)) = (ContinuousMap.evalCLM ℝ x) ∘ w
          from funext fun y => (e y x).symm,
      fderiv_comp y (ContinuousMap.evalCLM ℝ x).differentiableAt d,
      ContinuousLinearMap.fderiv]
    rfl
  simp only [t]
  exact integral_subtype hk.measurableSet (fun x => fderiv ℝ (fun y => F (y,x)) y v)

end

/-! ## Weighted averages -/

structure Kernel (n : ℕ) where
  weight : V n → ℝ
  smooth : ContDiff ℝ ∞ weight
  compact : HasCompactSupport weight

namespace Kernel
variable (a : Kernel n)

def mass : ℝ := ∫ v, a.weight v

def variation : ℝ := ∫ v, |a.weight v|

theorem integrable : Integrable a.weight :=
  a.smooth.continuous.integrable_of_hasCompactSupport a.compact

def push (t : ℝ) : (V n → E) →ₗ[ℝ] (V n → E) where
  toFun f x := hamInt volume (fun v => a.weight v • f (x - t • v))
  map_add' f g := by
    funext
    rw [Pi.add_apply, ← map_add]
    congr 1
    funext
    rw [Pi.add_apply, Pi.add_apply, smul_add]
  map_smul' c f := by
    funext
    rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    funext
    rw [Pi.smul_apply, Pi.smul_apply, smul_comm]

variable {f : V n → E} {m : ℕ∞ω}

theorem prop {t : ℝ} {x : V n} (h : a.push t f x ≠ 0) :
    ∃ v, a.weight v ≠ 0 ∧ f (x - t • v) ≠ 0 := by
  contrapose! h
  have e : (fun v => a.weight v • f (x - t • v)) = 0 := by
    funext v
    by_cases hv : a.weight v = 0
    · exact by rw [hv, zero_smul]; rfl
    rw [h v hv, smul_zero]; rfl
  exact (congrArg (hamInt volume) e).trans (map_zero _)

theorem push_integrable (hf : Continuous f) (t : ℝ) (x) :
    Integrable (fun v => a.weight v • f (x - t • v)) :=
  have hg : Continuous (fun v => f (x - t • v)) := by fun_prop
  (a.smooth.continuous.smul hg).integrable_of_hasCompactSupport a.compact.smul_right

theorem push_eq (hf : Continuous f) (t : ℝ) (x) :
    a.push t f x = ∫ v, a.weight v • f (x - t • v) :=
  hamInt_of_integrable _ (a.push_integrable hf t x)

theorem bound (hf : Continuous f) {r : ℝ} (h : ∀ x, ‖f x‖ ≤ r) (t : ℝ) (x) :
    ‖a.push t f x‖ ≤ a.variation * r := by
  rw [a.push_eq hf, variation, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (a.integrable.abs.mul_const _) (.of_forall fun v => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem mass_eq [CompleteSpace E] (f : V n → E) :
    a.push 0 f = a.mass • f := by
  funext x
  change hamInt _ _ = _
  simp only [zero_smul, sub_zero]
  rw [hamInt_of_integrable _ (a.integrable.smul_const _), integral_smul_const]
  rfl

theorem smoothing (hf : Continuous f) {t : ℝ} (ht : t ≠ 0) :
    ContDiff ℝ ∞ (a.push t f) := by
  let g (x) := f (t • x)
  have hg : Continuous g := by unfold g; fun_prop
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := E)
  have c : ContDiff ℝ ∞ (convolution a.weight g L volume) :=
    a.compact.contDiff_convolution_left L a.smooth hg.locallyIntegrable
  have eq : a.push t f = (convolution a.weight g L volume) ∘ (fun x => t⁻¹ • x) := by
    funext x
    rw [a.push_eq hf, Function.comp_apply, convolution_def]
    simp only [g, smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rfl
  rw [eq]
  exact c.comp (by fun_prop)

/-- The averaging action is smooth jointly in $(t,x)$, to the order of the input.
This is convenient also for convergence as $t$ tends to zero. -/
theorem calculus (hf : ContDiff ℝ m f) (hm : m ≤ ∞) :
    ContDiff ℝ m (fun p : ℝ × V n => a.push p.1 f p.2) ∧
    (m ≠ 0 → ∀ p w, fderiv ℝ (fun q : ℝ × V n => a.push q.1 f q.2) p w =
      ∫ v, a.weight v • fderiv ℝ f (p.2 - p.1 • v) (w.2 - w.1 • v)) := by
  let K := tsupport a.weight
  let F (z : (ℝ × V n) × V n) := a.weight z.2 • f (z.1.2 - z.1.1 • z.2)
  have hF : ContDiff ℝ m F :=
    ((a.smooth.of_le hm).comp contDiff_snd).smul (hf.comp (by fun_prop))
  have e : (fun p : ℝ × V n => a.push p.1 f p.2) = fun p => ∫ v in K, F (p,v) := by
    funext p
    rw [a.push_eq hf.continuous]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]).symm
  obtain ⟨c, d⟩ := integral_smooth a.compact hF (ne_top_of_le_ne_top (by simp) hm)
  rw [e]
  refine ⟨c, fun h p w => ?_⟩
  rw [d h]
  have t (v) :
      fderiv ℝ (fun q => F (q,v)) p w =
        a.weight v • fderiv ℝ f (p.2 - p.1 • v) (w.2 - w.1 • v) := by
    let L : ℝ × V n →L[ℝ] V n :=
      ContinuousLinearMap.snd .. - (ContinuousLinearMap.fst ℝ ℝ (V n)).smulRight v
    change fderiv ℝ (fun q => a.weight v • (f ∘ L) q) p w = _
    have d := hf.differentiable h (L p)
    rw [fderiv_fun_const_smul (d.comp p L.differentiableAt) (a.weight v),
      fderiv_comp p d L.differentiableAt, L.fderiv]
    rfl
  simp only [t]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]

theorem joint (hf : ContDiff ℝ m f) (hm : m ≤ ∞) :
    ContDiff ℝ m (fun p : ℝ × V n => a.push p.1 f p.2) :=
  (a.calculus hf hm).1

theorem joint_cont (hf : Continuous f) :
    Continuous (fun p : ℝ × V n => a.push p.1 f p.2) :=
  (a.joint (contDiff_zero.mpr hf) (by simp)).continuous

variable [CompleteSpace E]

theorem tends (hm : m ≤ ∞) (hf : ContDiff ℝ m f) (ha : a.mass = 1) (x : V n) :
    TendsCAt m (𝓝 0) (fun t => a.push t f) f x := by
  have h : TendsCAt m (𝓝 0) (fun t => a.push t f) (a.push 0 f) x :=
    ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
      (a.joint hf hm).contDiffAt.tendsCAt
  rwa [a.mass_eq, ha, one_smul] at h

theorem error {k : ℕ} (hf : ContDiff ℝ k f) (ha : a.mass = 1)
    {K : Set (V n)} (hk : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 0, ∀ x ∈ K, jnorm k (a.push t f - f) x ≤ ε :=
  hk.eventually_all fun x _ =>
    ((a.tends (WithTop.coe_le_coe.mpr le_top) hf ha x).tendsto_jnorm_sub le_rfl).eventually_le_const hε

theorem exists_mass {U : Set (V n)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ a : Kernel n, a.mass = 1 ∧ tsupport a.weight ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨⟨_, b.contDiff_normed, b.hasCompactSupport_normed⟩, b.integral_normed, ?_⟩
  change tsupport (b.normed _) ⊆ U
  rw [b.tsupport_normed_eq]
  exact h

end Kernel

theorem Kernel.tsupp (a : Kernel n) {f : V n → E} (hf : HasCompactSupport f) {t : ℝ}
    {x : V n} (hx : x ∈ tsupport (a.push t f)) :
    ∃ y ∈ tsupport f, ∃ v ∈ tsupport a.weight, y + t • v = x := by
  let F (z : V n × V n) := z.1 + t • z.2
  have hs : tsupport (a.push t f) ⊆ F '' (tsupport f ×ˢ tsupport a.weight) := by
    refine closure_minimal ?_ ((IsCompact.prod hf a.compact).image (by unfold F; fun_prop)).isClosed
    intro z hz
    obtain ⟨v,hv,hy⟩ := a.prop hz
    exact ⟨(z - t • v,v), ⟨subset_closure hy, subset_closure hv⟩, sub_add_cancel ..⟩
  obtain ⟨⟨y,v⟩, ⟨hy,hv⟩, h⟩ := hs hx
  exact ⟨y,hy,v,hv,h⟩

theorem Kernel.tsupp_eventually (a : Kernel n) {f : V n → E} (hf : HasCompactSupport f)
    {U : Set (V n)} (ho : IsOpen U) (hs : tsupport f ⊆ U) :
    ∀ᶠ t in 𝓝 0, tsupport (a.push t f) ⊆ U := by
  suffices ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ tsupport f ×ˢ tsupport a.weight, z.1 + t • z.2 ∈ U by
    filter_upwards [this] with t ht x hx
    obtain ⟨y,hy,v,hv,rfl⟩ := a.tsupp hf hx
    exact ht (y,v) ⟨hy,hv⟩
  refine (IsCompact.prod hf a.compact).eventually_all fun z hz => ?_
  have c : Continuous (fun p : ℝ × V n × V n => p.2.1 + p.1 • p.2.2) := by fun_prop
  rw [← nhds_prod_eq]
  exact c.continuousAt.eventually (ho.eventually_mem (by simpa using hs hz.1))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube
