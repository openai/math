module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalSob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Operators with continuous kernels

Proof of `KernelAPI` (contract and definitions: `Caps.CapSys.Kernel`).
The arguments apply on either the cylinder or space (Page `d`).
See `buildKernel` at the end.

* `regular`: reconstruction from spectral data, action on L² representatives,
  composition including with matrix multiplication.
* `decay`: kernels with rapid decay at one scale.
* `cell`: kernel formula for one implanted torus left quantization.
* `step`: exponential displacement formula; also integral representation
  in terms of translations (space).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.KernelBuild

set_option autoImplicit false

public section
noncomputable section

section
open scoped Extensions.Matrix
open Micro MeasureTheory Filter Set
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section
variable {d : Page} {I J L H E : Type}
variable [Fintype I] [Fintype J] [Fintype L] [Fintype H]

/-! ## Integral helpers -/

theorem norm_dot (f g : Arr I) : ‖f ⬝ᵥ g‖ ≤ Fintype.card I * (‖f‖ * ‖g‖) := by
  simpa [dotProduct] using (norm_sum_le _ _).trans (Finset.sum_le_sum
    (s := Finset.univ) (f := fun i => ‖f i * g i‖) (g := fun _ => ‖f‖ * ‖g‖)
    (fun i _ => by rw [norm_mul]; gcongr <;> exact norm_le_pi_norm _ _))

theorem norm_mv (F : Matrix J I ℂ) (f : Arr I) :
    ‖F *ᵥ f‖ ≤ Fintype.card I * (‖F‖ * ‖f‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (norm_dot (F j) f).trans ?_
  gcongr; exact norm_le_pi_norm _ _

theorem norm_mm (F : Matrix J I ℂ) (G : Matrix I L ℂ) :
    ‖F * G‖ ≤ Fintype.card I * (‖F‖ * ‖G‖) := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun j i =>
    (norm_dot (F j) (fun r => G r i)).trans ?_
  gcongr
  · exact norm_le_pi_norm _ _
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ =>
      Matrix.norm_entry_le_entrywise_sup_norm _

section
variable {α : Type} [MeasurableSpace α] {ν : Measure α} {f : α → Arr I} {F : α → Matrix J I ℂ}

theorem eval_int (hf : Integrable f ν) (i) : (∫ x, f x ∂ν) i = ∫ x, f x i ∂ν :=
  ((ContinuousLinearMap.proj (R := ℂ) i).integral_comp_comm hf).symm

theorem dot_int (hf : Integrable f ν) (a : Arr I) :
    a ⬝ᵥ (∫ x, f x ∂ν) = ∫ x, a ⬝ᵥ f x ∂ν :=
  ((dotProductBilin ℂ ℂ a).toContinuousLinearMap.integral_comp_comm hf).symm

theorem star_dot_int (hf : Integrable f ν) (a : Arr I) :
    star (∫ x, f x ∂ν) ⬝ᵥ a = ∫ x, star (f x) ⬝ᵥ a ∂ν :=
  (((dotProductBilin ℝ ℝ).flip a).toContinuousLinearMap.comp
    (starL' ℝ).toContinuousLinearMap |>.integral_comp_comm hf).symm

theorem mv_int (hf : Integrable f ν) (M : Matrix J I ℂ) :
    M *ᵥ (∫ x, f x ∂ν) = ∫ x, M *ᵥ f x ∂ν :=
  (M.mulVecLin.toContinuousLinearMap.integral_comp_comm hf).symm

theorem int_mv (hf : Integrable F ν) (v) :
    (∫ x, F x ∂ν) *ᵥ v = ∫ x, F x *ᵥ v ∂ν :=
  (((Matrix.mulVecBilin ℂ ℂ).flip v).toContinuousLinearMap.integral_comp_comm hf).symm

end

theorem dominated {A X : Type} [TopologicalSpace A] [FirstCountableTopology A]
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure X}
    {F : A → X → E} {b : X → ℝ} (hb : Integrable b ν) (hl : ∀ a x, ‖F a x‖ ≤ b x)
    (hm : ∀ a, AEStronglyMeasurable (F a) ν) (hc : ∀ x, Continuous (F · x)) :
    Continuous (fun a => ∫ x, F a x ∂ν) ∧ ∀ a, Integrable (F a) ν :=
  ⟨continuous_of_dominated hm (fun a => .of_forall (hl a)) hb (.of_forall hc),
   fun a => hb.mono' (hm a) (.of_forall (hl a))⟩

section
omit [Fintype J] [Fintype L]
variable {α : Type} [MeasurableSpace α] {ν : Measure α}
  {F : α → Matrix J I ℂ} {G : α → Matrix I L ℂ} {u v : α → Arr I}

theorem meas₂ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (m : A → B → C) (hc : Continuous (Function.uncurry m))
    {f : α → A} {g : α → B} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun x => m (f x) (g x)) ν :=
  hc.comp_aestronglyMeasurable (hf.prodMk hg)

theorem meas_dot (hf : AEStronglyMeasurable u ν) (hg : AEStronglyMeasurable v ν) :
    AEStronglyMeasurable (fun x => u x ⬝ᵥ v x) ν :=
  meas₂ (· ⬝ᵥ ·) (continuous_fst.dotProduct continuous_snd) hf hg

theorem meas_mv (hf : AEStronglyMeasurable F ν) (hg : AEStronglyMeasurable u ν) :
    AEStronglyMeasurable (fun x => F x *ᵥ u x) ν :=
  meas₂ (· *ᵥ ·) (continuous_fst.matrix_mulVec continuous_snd) hf hg

theorem meas_mm (hf : AEStronglyMeasurable F ν) (hg : AEStronglyMeasurable G ν) :
    AEStronglyMeasurable (fun x => F x * G x) ν :=
  meas₂ (· * ·) (continuous_fst.matrix_mul continuous_snd) hf hg

end

variable [Period]
local notation "μ" => d.waves.μ

/-! ## Page geometry and analysis -/

omit [Period] in
scoped instance instSecond : SecondCountableTopology d.M := by
  cases d
  · exact inferInstanceAs (SecondCountableTopology S3)
  · exact inferInstanceAs (SecondCountableTopology ESU)

omit [Period] in
scoped instance instBorel : BorelSpace d.M := by
  cases d
  · exact inferInstanceAs (BorelSpace S3)
  · exact inferInstanceAs (BorelSpace ESU)

scoped instance instFinite : IsFiniteMeasure μ := by
  cases d
  · exact inferInstanceAs (IsFiniteMeasure area3)
  · exact inferInstanceAs (IsFiniteMeasure cylVol)

theorem per_wrap [BaseAPI] (g : d.M → E) :
    d.Per g ↔ ∀ x y, d.waves.wrap x = d.waves.wrap y → g x = g y := by
  cases d
  · exact ⟨fun _ _ _ => congrArg g, fun _ => trivial⟩
  · change Per g ↔ ∀ x y, cylWrap x = cylWrap y → _
    exact ⟨fun h x y e => by rw [← h.wrap x, ← h.wrap y, e], fun h x => h _ _ (cylWrap_per x)⟩

theorem per_iff [BaseAPI] [LocalGeoAPI] (d : Page) (g : d.M → E) :
    d.Per g ↔ ∀ x y, d.cdist x y = 0 → g x = g y := by
  have e (x y) : d.cdist x y = 0 ↔ d.waves.wrap x = d.waves.wrap y := by
    cases d
    · exact dist_eq_zero
    · exact cdist_zero_iff
  simpa only [e] using per_wrap g

variable [BaseAPI]

theorem wrap_compact (d : Page) :
    ∃ S : Set d.M, IsCompact S ∧ ∀ x, ∃ y ∈ S, d.waves.wrap y = d.waves.wrap x := by
  cases d
  · exact ⟨_, isCompact_univ (X := S3), fun x => ⟨x, trivial, rfl⟩⟩
  · refine ⟨Icc 0 (0 + Period.len) ×ˢ (univ : Set S3),
      isCompact_Icc.prod isCompact_univ, fun x => ⟨cylWrap x, ⟨?_, trivial⟩, cylWrap_per.wrap x⟩⟩
    exact Ioc_subset_Icc_self (toIocMod_mem_Ioc ..)

theorem mem [NormedAddCommGroup E] {f : d.M → E} (hf : Continuous f) (p) :
    MemLp f p μ := by
  cases d
  · exact memLp_area3 hf
  · exact memLp_cylVol hf

theorem integ [NormedAddCommGroup E] {f : d.M → E} (hf : Continuous f) :
    Integrable f μ := memLp_one_iff_integrable.mp (mem hf _)

omit [Fintype I] [Fintype J] in
theorem kernel_per (d : Page) (X : d.Op I J) :
    d.Per (kernel d X) ∧ ∀ x, d.Per (kernel d X x) := by
  refine ⟨(per_wrap _).mpr fun x y e => ?_, fun x => (per_wrap _).mpr fun y z e => ?_⟩
  · ext; simp only [kernel, Matrix.of_apply, d.waves.fn_wrap _ e]
  · ext; simp only [kernel, Matrix.of_apply, Modes.fn₀_def, e]

@[expose] def wave (q : d.Idx × I) (x : d.M) : Arr I := d.waves.mode q.1 x • unit q.2

theorem wave_cont (q : d.Idx × I) : Continuous (wave q) := by
  cases d
  · exact (cm_sWave q).continuous
  · exact (cm_cWave q).continuous

variable {u : d.Field I} {f : d.M → Arr I}

theorem rep_wave (q : d.Idx × I) :
    d.Rep (unit q) (wave q) := by
  cases d
  · exact SRep.wave q
  · exact CRep.wave q

theorem rep_to_fn (h : Fits 1 u) :
    d.Rep u (d.waves.fn u) := by
  cases d
  · exact SRep.to_fn h
  · exact CRep.to_fn h

theorem rep_of_continuous (hp : d.Per f) (hc : Continuous f) :
    d.Rep (d.waves.cf f) f := by
  cases d
  · exact SRep.of_continuous hc
  · exact CRep.of_continuous hp hc

theorem rep_pair_eq (h : d.Rep u f) {v g} (k : d.Rep v g) :
    pair u v = ∫ x, star (f x) ⬝ᵥ g x ∂μ := by
  cases d
  · exact SRep.pair_eq h k
  · exact CRep.pair_eq h k

theorem rep_toFn_eq (h : d.Rep u f) (hc : Continuous f) :
    d.waves.fn u = f := by
  cases d
  · exact SRep.stoFn_eq h hc
  · exact CRep.toFn_eq h hc

theorem rep_ball_iff (h : d.Rep u f) (A) :
    Ball 1 u A ↔ 0 ≤ A ∧ (∫ x, ∑ i, ‖f x i‖ ^ 2 ∂μ) ≤ A ^ 2 := by
  cases d
  · exact SRep.ball_iff h A
  · exact CRep.ball_iff h A

theorem rep_mat (h : d.Rep u f) {F : d.M → Matrix J I ℂ}
    (hp : d.Per F) (hf : MemLp F ⊤ μ) :
    d.Rep (d.waves.mop F u) (fun x => F x *ᵥ f x) := by
  cases d
  · exact SRep.mat h hf
  · exact CRep.mat h hp hf

omit [BaseAPI] in
theorem rep_coeff_eq (h : d.Rep u f) :
    d.waves.cf f = u := by
  cases d
  · exact SRep.coeff_eq h
  · exact CRep.coeff_eq h

omit [BaseAPI] in
theorem rep_memLp (h : d.Rep u f) :
    MemLp f 2 μ := by
  cases d
  · exact SRep.memLp h
  · exact CRep.memLp h

omit [BaseAPI] in
theorem rep_per (h : d.Rep u f) : d.Per f := by
  cases d
  · trivial
  · exact CRep.per h

omit [BaseAPI] in
theorem rep_int (h : d.Rep u f) : Integrable f μ :=
  (rep_memLp h).integrable (by norm_num)

theorem cf_apply (hf : Integrable f μ) (q) :
    d.waves.cf f q = ∫ x, conj (d.waves.mode q.1 x) * f x q.2 ∂μ := by
  cases d
  · exact scoeff_apply hf q
  · exact coeff_apply hf q

theorem cf₀_apply {f : d.M → ℂ} (hf : Continuous f) (k) :
    d.waves.cf₀ f k = ∫ x, conj (d.waves.mode k x) * f x ∂μ := by
  simpa only [Modes.cf_def] using cf_apply
    (f := fun x (_ : Unit) => f x) (integ (continuous_pi fun _ => hf)) (k,())

theorem inv₀ {f : d.M → ℂ} (hp : d.Per f) (hf : Continuous f) :
    d.waves.fn₀ (d.waves.cf₀ f) = f := by
  have hc : Continuous (fun x (_ : Unit) => f x) := continuous_pi fun _ => hf
  have hp' := (per_wrap _).mp hp
  funext x
  have h := congrFun (congrFun (rep_toFn_eq
    (rep_of_continuous ((per_wrap _).mpr fun _ _ e => funext fun _ => hp' _ _ e) hc) hc) x) ()
  rwa [Modes.fn_def, show pr () _ = d.waves.cf₀ f from funext fun k => d.waves.cf_def _ (k,())] at h

/-! ## Continuous kernels

A continuous periodic K (`Good`) corresponds to X = kernelOp K.
On each spectral wave we establish directly that synthesis after X
equals acting by K (`Good.col_fn`). Thus kernel X = K by
reconstruction in the second variable (`recover`). Then
adjointness (by Fubini) gives that X respects the action of K
on arbitrary L² inputs (`rep`). For formulas on composition etc.,
it will suffice to verify the action on waves (`via_col`). -/

structure Good (K : d.M → d.M → Matrix J I ℂ) : Prop where
  cont : Continuous (Function.uncurry K)
  left : ∀ x y, d.waves.wrap x = d.waves.wrap y → K x = K y
  right : ∀ x y z, d.waves.wrap y = d.waves.wrap z → K x y = K x z

@[expose] def act (K : d.M → d.M → Matrix J I ℂ) (f : d.M → Arr I) (x : d.M) : Arr J :=
  ∫ y, K x y *ᵥ f y ∂μ

variable {K : d.M → d.M → Matrix J I ℂ} {X : d.Op I J}

omit [Fintype I] [Fintype J] in
theorem reg_good (h : RegularKernel d X) : Good (kernel d X) :=
  ⟨h.cont, (per_wrap _).mp (kernel_per _ _).1,
    fun x => (per_wrap _).mp ((kernel_per _ _).2 x)⟩

namespace Good

theorem bound (h : Good K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖K x y‖ ≤ C := by
  obtain ⟨_, hc, hy⟩ := wrap_compact d
  obtain ⟨C, hC⟩ := (hc.prod hc).exists_bound_of_continuousOn h.cont.continuousOn
  refine ⟨max 0 C, le_max_left .., fun x y => ?_⟩
  obtain ⟨a, ha, ea⟩ := hy x
  obtain ⟨b, hb, eb⟩ := hy y
  rw [← h.left a x ea, ← h.right _ b y eb]
  exact (hC (a,b) ⟨ha,hb⟩).trans (le_max_right ..)

omit [Fintype I] [Fintype J] [BaseAPI] in
theorem cont' {α : Type} [TopologicalSpace α] (h : Good K)
    {x y : α → d.M} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => K (x a) (y a)) := h.cont.comp (hx.prodMk hy)

theorem acts (h : Good K) (hf : Integrable f μ) :
    Continuous (act K f) ∧ ∀ x, Integrable (fun y => K x y *ᵥ f y) μ := by
  obtain ⟨C, _, hc⟩ := h.bound
  refine dominated ((hf.norm.const_mul C).const_mul (Fintype.card I : ℝ))
    (fun x y => (norm_mv ..).trans ?_) ?_
    (fun _ => (h.cont' continuous_id continuous_const).matrix_mulVec continuous_const)
  · gcongr; exact hc _ _
  · exact fun _ => meas_mv (h.cont' continuous_const continuous_id).aestronglyMeasurable hf.1

theorem act_rep (h : Good K) (hf : Integrable f μ) :
    d.Rep (d.waves.cf (act K f)) (act K f) := by
  apply rep_of_continuous _ (h.acts hf).1
  exact (per_wrap _).mpr fun x y e => by rw [act, act, h.left x y e]

theorem wave_int (q : d.Idx × I) : Integrable (wave q) μ := integ (wave_cont q)

theorem wave_at (h : Good K) (q : d.Idx × I) (x : d.M) (j : J) :
    act K (wave q) x j = ∫ y, K x y j q.2 * d.waves.mode q.1 y ∂μ := by
  classical
  rw [act, eval_int ((h.acts (wave_int q)).2 _)]
  simp [wave, Matrix.mulVec, dotProduct, unit_apply]

theorem wave_cf (h : Good K) (q : d.Idx × I) (x : d.M) (j : J) :
    act K (wave q) x j = conj (d.waves.cf₀ (fun y => conj (K x y j q.2)) q.1) := by
  rw [h.wave_at, cf₀_apply, ← integral_conj]
  · simp only [map_mul, starRingEnd_self_apply, mul_comm]
  · exact ((h.cont' continuous_const continuous_id).matrix_elem ..).star

theorem col (h : Good K) (q : d.Idx × I) :
    (kernelOp d K).col q = d.waves.cf (act K (wave q)) := by
  funext p
  simp only [Modes.cf_def, h.wave_cf, kernelOp]; rfl

theorem col_rep (h : Good K) (q : d.Idx × I) :
    d.Rep ((kernelOp d K).col q) (act K (wave q)) := by
  rw [h.col]; exact h.act_rep (wave_int q)

theorem col_fn (h : Good K) (q : d.Idx × I) :
    d.waves.fn ((kernelOp d K).col q) = act K (wave q) :=
  rep_toFn_eq (h.col_rep q) (h.acts (wave_int q)).1

/-- Recovery of continuous periodic kernels by successive synthesis. -/
theorem recover (h : Good K) : kernel d (kernelOp d K) = K := by
  ext x y j i
  simp only [kernel, Matrix.of_apply, h.col_fn, h.wave_cf, starRingEnd_self_apply]
  rw [inv₀, starRingEnd_self_apply]
  · exact (per_wrap _).mpr fun _ _ e => by rw [h.right _ _ _ e]
  · exact ((h.cont' continuous_const continuous_id).matrix_elem ..).star

theorem realize (h : Good K) (e : kernelOp d K = X) :
    RegularKernel d X ∧ kernel d X = K := by
  subst X
  exact ⟨⟨by rw [h.recover]; exact h.cont, by rw [h.recover]⟩, h.recover⟩

theorem via_col (h : Good K) (e : ∀ q, d.Rep (X.col q) (act K (wave q))) :
    RegularKernel d X ∧ kernel d X = K :=
  h.realize (MatOp.ext fun p q => congrFun ((h.col q).trans (rep_coeff_eq (e q))) p)

/-! ## Duality -/

@[expose] def adjK (K : d.M → d.M → Matrix J I ℂ) (x y : d.M) : Matrix I J ℂ := (K y x)ᴴ

omit [BaseAPI] [Fintype I] [Fintype J] in
theorem adj (h : Good K) : Good (adjK K) where
  cont := (h.cont' continuous_snd continuous_fst).matrix_conjTranspose
  left _ _ e := funext fun _ => by rw [adjK, adjK, h.right _ _ _ e]
  right _ _ _ e := by rw [adjK, adjK, h.left _ _ e]

@[expose] def cost (I J : Type) [Fintype I] [Fintype J] : ℝ :=
  Fintype.card J * (Fintype.card I : ℝ)

omit [Period] [BaseAPI] in
theorem cost_bound (f : Arr I) (M : Matrix J I ℂ) (g : Arr J) :
    ‖star g ⬝ᵥ (M *ᵥ f)‖ ≤ cost I J * (‖g‖ * ‖f‖ * ‖M‖) :=
  (norm_dot ..).trans (by rw [norm_star]; grw [norm_mv]; unfold cost; exact le_of_eq (by ring))

variable {g : d.M → Arr J}

theorem int_span (h : Good K) (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun p => star (g p.1) ⬝ᵥ (K p.1 p.2 *ᵥ f p.2)) ((μ).prod μ) := by
  obtain ⟨C, _, hc⟩ := h.bound
  refine (((hg.norm.mul_prod hf.norm).mul_const C).const_mul (cost I J)).mono' ?_
    (.of_forall fun p => (cost_bound ..).trans ?_)
  · exact meas_dot hg.1.comp_fst.star (meas_mv h.cont.aestronglyMeasurable hf.1.comp_snd)
  · unfold cost; gcongr; exact hc _ _

theorem dual (h : Good K) (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, star (g x) ⬝ᵥ act K f x ∂μ) =
    ∫ y, star (act (adjK K) g y) ⬝ᵥ f y ∂μ := by
  simp only [act, dot_int ((h.acts hf).2 _), star_dot_int ((h.adj.acts hg).2 _)]
  simp only [adjK, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [integral_integral_swap (h.int_span hf hg)]
  simp only [Matrix.dotProduct_mulVec]

theorem dag (h : Good K) : kernelOp d (adjK K) = (kernelOp d K)† := by
  refine MatOp.ext fun p q => ?_
  have e := h.dual (wave_int p) (wave_int q)
  rw [← rep_pair_eq (rep_wave q) (h.col_rep p),
      ← rep_pair_eq (h.adj.col_rep q) (rep_wave p),
      pair_unit_left, pair_unit_right] at e
  rw [MatOp.dag_get, ← MatOp.col_apply (kernelOp d K), e, starRingEnd_self_apply]; rfl

/-- The spectral matrix realizes physical kernel integration on representatives.
The key point is testing against waves via Fubini and Parseval. -/
theorem rep (h : Good K) (hf : d.Rep u f) : d.Rep (kernelOp d K u) (act K f) := by
  have g := h.act_rep (rep_int hf)
  have e : kernelOp d K u = d.waves.cf (act K f) := by
    funext q
    rw [MatOp.ap_eq, ← h.dag, rep_pair_eq (h.adj.col_rep q) hf,
        ← h.dual (rep_int hf) (wave_int q), ← rep_pair_eq (rep_wave q) g, pair_unit_left]
  exact e.symm ▸ g

end Good

theorem reg_rep (h : RegularKernel d X) (hf : d.Rep u f) :
    d.Rep (X u) (act (kernel d X) f) := by
  simpa only [h.eq] using (reg_good h).rep hf

theorem eval_fn (h : RegularKernel d X) (hf : d.Rep u f) :
    d.waves.fn (X u) = act (kernel d X) f :=
  rep_toFn_eq (reg_rep h hf) ((reg_good h).acts (rep_int hf)).1

/-! ## Schur bound

With equal row and column integral bounds, test the bound on a pairing
of output against unit vectors and split by AM-GM.
-/

theorem row_integral (hf : d.Rep u f) (hu : Ball 1 u 1)
    {m : d.M → d.M → ℝ} (hc : Continuous (Function.uncurry m))
    {C} (hm : ∀ x y, ‖m x y‖ ≤ C)
    {A} (hA : 0 ≤ A) (hr : ∀ x, (∫ y, m x y ∂μ) ≤ A) :
    Integrable (fun p => ‖f p.1‖ ^ 2 * m p.1 p.2) ((μ).prod μ) ∧
    (∫ p, ‖f p.1‖ ^ 2 * m p.1 p.2 ∂((μ).prod μ)) ≤ A := by
  have hf' : MemLp f (↑(2 : ℕ)) μ := by norm_num; exact rep_memLp hf
  have hf2 := hf'.integrable_norm_pow (by decide)
  have hb : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ 1 := by
    have he := ((rep_ball_iff hf _).mp hu).2
    rw [one_pow] at he
    refine le_trans (integral_mono hf2 (integrable_finsetSum _ fun i _ =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp_memLp' hf').integrable_norm_pow (by decide))
      (fun x => ?_)) he
    change ‖f x‖ ^ 2 ≤ ∑ i, ‖f x i‖ ^ 2
    rw [← Real.le_sqrt (by positivity) (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      Real.le_sqrt_of_sq_le
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖f x j‖) (Finset.mem_univ i))
  have hi : Integrable (fun p => ‖f p.1‖ ^ 2 * m p.1 p.2) ((μ).prod μ) :=
    (hf2.mul_prod (integrable_const C)).mono'
      (hf2.1.comp_fst.mul hc.aestronglyMeasurable)
      (.of_forall fun p => by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        gcongr; exact hm _ _)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (hf2.mul_const A) (fun x => ?_)).trans ?_
  · dsimp; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hr x) (sq_nonneg _)
  · rw [integral_mul_const]; exact mul_le_of_le_one_left hA hb

namespace Good

theorem schur (h : Good K)
    {A} (hA : 0 ≤ A) (hr : ∀ x, (∫ y, ‖K x y‖ ∂μ) ≤ A)
    (hc : ∀ y, (∫ x, ‖K x y‖ ∂μ) ≤ A) :
    MBd 1 1 (kernelOp d K) (cost I J * A) := by
  apply MBd.of_pair
  intro u v _ _ hu hv
  rw [inv_one] at hv
  let f := d.waves.fn u
  let g := d.waves.fn v
  have hf : d.Rep u f := rep_to_fn hu.fits
  have hg : d.Rep v g := rep_to_fn hv.fits
  rw [rep_pair_eq hg (h.rep hf)]
  simp only [act, dot_int ((h.acts (rep_int hf)).2 _)]
  rw [← integral_prod _ (h.int_span (rep_int hf) (rep_int hg))]
  obtain ⟨C, _, hm⟩ := h.bound
  have hb x y : ‖‖K x y‖‖ ≤ C := by rw [norm_norm]; exact hm x y
  obtain ⟨i₁, h₁⟩ := row_integral hg hv (m := fun x y => ‖K x y‖) h.cont.norm hb hA hr
  obtain ⟨i₂, h₂⟩ := row_integral hf hu (m := fun y x => ‖K x y‖)
    (h.cont' continuous_snd continuous_fst).norm (fun _ _ => hb _ _) hA hc
  rw [← integral_prod_swap] at h₂
  have hcost : 0 ≤ cost I J := by unfold cost; positivity
  refine (norm_integral_le_of_norm_le
    (((i₁.add i₂.swap).div_const 2).const_mul (cost I J))
    (.of_forall fun p => (cost_bound ..).trans (mul_le_mul_of_nonneg_left ?_ hcost))).trans ?_
  · dsimp
    linarith only [mul_nonneg (sq_nonneg (‖g p.1‖ - ‖f p.2‖)) (norm_nonneg (K p.1 p.2))]
  · rw [integral_const_mul, integral_div, integral_add' i₁ i₂.swap]
    exact mul_le_mul_of_nonneg_left ((add_le_add h₁ h₂).trans_eq
      (two_mul A).symm |> (div_le_iff₀' (by norm_num)).mpr) hcost

end Good

theorem mmaps (h : RegularKernel d X) : MMaps 1 1 X := by
  obtain ⟨C, hC, hb⟩ := (reg_good h).bound
  have hn : 0 ≤ ∫ _ : d.M, C ∂μ := integral_nonneg fun _ => hC
  rw [← h.eq]
  refine ((reg_good h).schur hn (fun x => ?_) (fun y => ?_)).maps
  · exact integral_mono (integ ((reg_good h).cont' continuous_const continuous_id).norm)
      (integrable_const C) (hb x)
  · exact integral_mono (integ ((reg_good h).cont' continuous_id continuous_const).norm)
      (integrable_const C) (fun x => hb x y)

/-! ## Composition -/

def Has (X : d.Op I J) (K : d.M → d.M → Matrix J I ℂ) : Prop :=
  RegularKernel d X ∧ kernel d X = K

omit [BaseAPI] [Fintype I] [Fintype J] in
theorem Has.at_xy (h : Has X K) (x y) : kernel d X x y = K x y := by rw [h.2]

theorem dag (h : RegularKernel d X) : Has X† (fun x y => (kernel d X y x)ᴴ) :=
  (reg_good h).adj.realize (by rw [(reg_good h).dag, h.eq])

theorem col_rep (h : RegularKernel d X) (q) :
    d.Rep (X.col q) (act (kernel d X) (wave q)) := by
  rw [← X.ap_unit]; exact reg_rep h (rep_wave _)

theorem right (h : RegularKernel d X) {F : d.M → Matrix I L ℂ}
    (hp : d.Per F) (hc : Continuous F) :
    Has (X ⊚ d.waves.mop F) (fun x y => kernel d X x y * F y) := by
  refine Good.via_col ⟨h.cont.matrix_mul (hc.comp continuous_snd), ?_, ?_⟩ ?_
  · exact fun x y e => by rw [(reg_good h).left x y e]
  · exact fun _ y z e => by rw [(reg_good h).right _ y z e, (per_wrap _).mp hp _ _ e]
  intro q
  rw [MatOp.mul_col, ← MatOp.ap_unit]
  unfold act
  simp only [← Matrix.mulVec_mulVec]
  exact reg_rep h (rep_mat (rep_wave q) hp (mem hc _))

theorem left (h : RegularKernel d X) {F : d.M → Matrix L J ℂ}
    (hp : d.Per F) (hc : Continuous F) :
    Has (d.waves.mop F ⊚ X) (fun x y => F x * kernel d X x y) := by
  refine Good.via_col ⟨(hc.comp continuous_fst).matrix_mul h.cont, ?_, ?_⟩ ?_
  · exact fun x y e => by rw [(reg_good h).left x y e, (per_wrap _).mp hp _ _ e]
  · exact fun _ y z e => by rw [(reg_good h).right _ y z e]
  intro q
  rw [MatOp.mul_col]
  unfold act
  simp only [← Matrix.mulVec_mulVec, ← mv_int (((reg_good h).acts (Good.wave_int q)).2 _)]
  exact rep_mat (col_rep h q) hp (mem hc _)

section

variable {F : d.M → Matrix I L ℂ} {S : d.M → d.M → Matrix L H ℂ} {Z : d.Op H L}

def sandwichK (K : d.M → d.M → Matrix J I ℂ) (F : d.M → Matrix I L ℂ)
    (S : d.M → d.M → Matrix L H ℂ) (x y : d.M) : Matrix J H ℂ :=
  ∫ z, K x z * F z * S z y ∂μ

theorem sand_cont (h : Good K) (g : Good S) (hf : Integrable F μ) :
    Continuous (Function.uncurry (sandwichK K F S)) ∧
      ∀ p : d.M × d.M, Integrable (fun z => K p.1 z * F z * S z p.2) μ := by
  obtain ⟨A, hA, ha⟩ := h.bound
  obtain ⟨B, hB, hb⟩ := g.bound
  refine dominated ((((hf.norm.const_mul A).const_mul (Fintype.card I : ℝ)).mul_const B).const_mul
    (Fintype.card L : ℝ)) ?_ ?_ ?_
  · intro p z
    grw [norm_mm, norm_mm, ha, hb]
  · intro p
    exact meas_mm (meas_mm (h.cont' continuous_const continuous_id).aestronglyMeasurable hf.1)
      (g.cont' continuous_id continuous_const).aestronglyMeasurable
  · exact fun _ => ((h.cont' continuous_fst continuous_const).matrix_mul continuous_const)
      |>.matrix_mul (g.cont' continuous_const continuous_snd)

theorem sand_act (h : Good K) (g : Good S) (hf : Integrable F μ)
    {u : d.M → Arr H} (hu : Integrable u μ) :
    act (sandwichK K F S) u = act K (fun z => F z *ᵥ act S u z) := by
  funext x
  have hi y : Integrable (fun z => K x z * F z * S z y) μ := (sand_cont h g hf).2 (x,y)
  simp only [act, sandwichK, int_mv (hi _), Matrix.mulVec_mulVec]
  simp only [mv_int ((g.acts hu).2 _), Matrix.mulVec_mulVec]
  symm
  refine integral_integral_swap ?_
  obtain ⟨A, hA, ha⟩ := h.bound
  obtain ⟨B, hB, hb⟩ := g.bound
  have hb' := ((((hf.norm.const_mul A).const_mul (Fintype.card I : ℝ)).mul_const B).const_mul
    (Fintype.card L : ℝ))
  refine ((hb'.mul_prod hu.norm).const_mul (Fintype.card H : ℝ)).mono' ?_
    (.of_forall fun p => ?_)
  · exact meas_mv (meas_mm
      (meas_mm (h.cont' continuous_const continuous_fst).aestronglyMeasurable hf.1.comp_fst)
      g.cont.aestronglyMeasurable) hu.1.comp_snd
  · simp only [Function.uncurry]
    grw [norm_mv, norm_mm, norm_mm, ha, hb]

theorem sandwich (h : RegularKernel d X) (g : RegularKernel d Z)
    (hp : d.Per F) (hf : MemLp F ⊤ μ) :
    Has (X ⊚ d.waves.mop F ⊚ Z)
      (fun x y => ∫ z, kernel d X x z * F z * kernel d Z z y ∂μ) := by
  change Has _ (sandwichK (kernel d X) F (kernel d Z))
  have hi := hf.integrable le_top
  refine Good.via_col ⟨(sand_cont (reg_good h) (reg_good g) hi).1, ?_, ?_⟩ ?_
  · exact fun x y e => funext fun _ => by simp only [sandwichK, (reg_good h).left x y e]
  · exact fun _ y z e => by simp only [sandwichK, (reg_good g).right _ y z e]
  intro q
  rw [sand_act (reg_good h) (reg_good g) hi (Good.wave_int _),
      MatOp.mul_col, MatOp.mul_col]
  exact reg_rep h (rep_mat (col_rep g q) hp hf)

end

theorem mul (h : RegularKernel d X) {Y : d.Op L I} (g : RegularKernel d Y) :
    Has (X ⊚ Y) (fun x y => ∫ z, kernel d X x z * kernel d Y z y ∂μ) := by
  classical
  let F : d.M → Matrix I I ℂ := fun _ => 1
  have e : d.waves.mop F = 1 := by
    unfold F
    clear h g
    cases d
    · exact smatrixOp_one
    · exact matrixOp_one
  have p : d.Per F := (per_wrap _).mpr fun _ _ _ => rfl
  have hh := sandwich h g p (mem continuous_const _)
  rw [e] at hh
  simpa only [F, Matrix.mul_one, MatOp.one_mul] using hh

/-! ## Spatial symmetries -/

variable {T : SOp I J}

omit [Fintype I] [Fintype J] in
theorem good (hc : Continuous (Function.uncurry K)) (hp : d.Per K)
    (hp' : ∀ x, d.Per (K x)) : Good K :=
  ⟨hc, (per_wrap _).mp hp, fun x => (per_wrap _).mp (hp' x)⟩

theorem sbar (h : RegularKernel .space T) :
    Has (d := .space) (sbarMat T) (fun x y => (kernel .space T x y).map conj) := by
  refine Good.via_col (good (continuous_matrix fun i j => (h.cont.matrix_elem i j).star)
    trivial (fun _ => trivial)) ?_
  intro q
  have hi := SRep.bar (rep_wave q)
  have ok := MatOp.AppOK.of_mmaps (mmaps h) hi.fits
  have hz := SRep.bar (reg_rep h hi)
  rw [← sbarMat_ap_sbarOp ok, sbarOp_sbarOp, MatOp.ap_unit] at hz
  change SRep _ _
  refine Eq.mp (congrArg (SRep _) (funext fun x => ?_)) hz
  simp only [act]
  refine ((starL' ℝ).integral_comp_comm _).symm.trans ?_
  refine integral_congr_ae (.of_forall fun y => ?_)
  change star (_ *ᵥ _) = _
  rw [Matrix.star_mulVec, star_star]
  exact Matrix.vecMul_transpose _ _

omit [Period] in
theorem refl_rep {u : SField I} {f : S3 → Arr I} (hf : SRep u f) (r : Reflection) :
    SRep (sreflectOp r u) (fun x => f (r.space x)) := by
  cases r
  · exact hf.mirror
  · rw [sreflectOp, soppositeOp, MatOp.diag_mul_ap, ← soppositeOp]
    have e x : S3.mirror (-x) = x⁻¹ := by
      have h : (-x)⁻¹ = -(x⁻¹) := Subtype.ext (conjQ_neg x.1)
      rw [S3.mirror, h]
      exact Subtype.ext (neg_neg _)
    simpa only [Reflection.space, e] using hf.mirror.opposite

theorem reflect (h : RegularKernel .space T) (r : Reflection) :
    Has (d := .space) (sreflectOp r ⊚ T ⊚ sreflectOp r)
      (fun x y => kernel .space T (r.space x) (r.space y)) := by
  have hc : Continuous r.space := by
    have cv : Continuous (fun x : S3 => conjQ x.1) :=
      conjQL.continuous_of_finiteDimensional.comp continuous_subtype_val
    cases r
    · exact cv.neg.subtype_mk _
    · exact cv.subtype_mk _
  have hm : MeasurePreserving r.space area3 area3 := by
    cases r
    · exact S3.area_mp_mirror
    · exact S3.area_mp_inv
  have hr (q) : r.space (r.space q) = q := by
    cases r
    · exact S3.mirror_mirror q
    · exact inv_inv q
  have he := hc.measurableEmbedding (Function.Involutive.injective hr)
  refine Good.via_col (good ((reg_good h).cont' (hc.comp continuous_fst) (hc.comp continuous_snd))
    trivial (fun _ => trivial)) ?_
  intro q
  rw [MatOp.mul_col, MatOp.mul_col, ← MatOp.ap_unit]
  change SRep _ _
  refine Eq.mp (congrArg (SRep _) (funext fun x => ?_))
    (refl_rep (reg_rep h (refl_rep (rep_wave q) r)) r)
  simp only [act]
  refine (hm.integral_comp he _).symm.trans ?_
  simp only [hr]
  rfl

omit [Period] in
theorem regular [LocalGeoAPI] : KernelAPI.Regular where
  per_iff d := per_iff d
  kernel_per d := kernel_per d
  kernel_kernelOp hc hp hq := (good hc hp hq).recover
  regularKernel_kernelOp hc hp hq := ((good hc hp hq).realize rfl).1
  exists_mbd := mmaps
  toFn_continuous h hu := by
    rw [eval_fn h (rep_to_fn hu)]
    exact ((reg_good h).acts (rep_int (rep_to_fn hu))).1
  eval h hu := congrFun (eval_fn h (rep_to_fn hu))
  eval_rep h hu := congrFun (eval_fn h hu)
  col_eval h k i x j := by
    rw [← MatOp.ap_unit, eval_fn h (rep_wave _)]
    exact (reg_good h).wave_at (k,i) x j
  get_eq h q r := by
    rw [← MatOp.col_apply, ← rep_coeff_eq (col_rep h r), cf_apply (rep_int (col_rep h r))]
    simp only [(reg_good h).wave_at]
  dag h := (dag h).1
  kernel_dag h := (dag h).at_xy
  mul h g := (mul h g).1
  kernel_mul h g := (mul h g).at_xy
  mul_mop h _ hp hc := (right h hp hc).1
  kernel_mul_mop h _ hp hc := (right h hp hc).at_xy
  mop_mul h _ hp hc := (left h hp hc).1
  kernel_mop_mul h _ hp hc := (left h hp hc).at_xy
  sandwich h g _ hp hf := (sandwich h g hp hf).1
  kernel_sandwich h g _ hp hf := (sandwich h g hp hf).at_xy
  sbar h := (sbar h).1
  kernel_sbar h := (sbar h).at_xy
  reflect h r := (reflect h r).1
  kernel_reflect h r := (reflect h r).at_xy

end

section
open Ultra

/-! ## Single-scale decay -/

variable [LocalGeoAPI] {d : Page}

theorem vol (d : Page) : ∃ C : ℝ, ∀ [Period] (x : d.M) (r : ℝ), 0 ≤ r →
    d.waves.μ.real {y | d.cdist x y ≤ r} ≤ C * r ^ d.dim := by
  cases d
  · obtain ⟨C, h⟩ := SPatch.vol_le
    exact ⟨C, fun x => h x⟩
  · exact Patch.vol_le

section
variable [Period]

def tail (n : ℕ) (p : ℝ) (x y : d.M) : ℝ :=
  p ^ d.dim / (1 + p * d.cdist x y) ^ n

local notation "μ" => d.waves.μ

theorem c_nonneg (x y : d.M) : 0 ≤ d.cdist x y := by
  cases d
  · exact dist_nonneg
  · exact cdist_nonneg ..

theorem c_le (x y : d.M) : d.cdist x y ≤ dist x y := by
  cases d
  · exact le_rfl
  · exact cdist_le_dist ..

theorem c_tri (x y z : d.M) : d.cdist x z ≤ d.cdist x y + d.cdist y z := by
  cases d
  · exact dist_triangle ..
  · exact cdist_triangle ..

theorem c_symm (x y : d.M) : d.cdist x y = d.cdist y x := by
  cases d
  · exact dist_comm ..
  · exact cdist_comm ..

theorem c_cont (x : d.M) : Continuous (d.cdist x) := by
  cases d
  · exact continuous_const.dist continuous_id
  · exact continuous_cdist.comp (continuous_const.prodMk continuous_id)

variable {p : ℝ} {n : ℕ}

theorem tail_pos (hp : 0 < p) (x y : d.M) : 0 < tail n p x y := by
  have := c_nonneg x y
  unfold tail; positivity

theorem tail_symm (x y : d.M) : tail n p x y = tail n p y x := by rw [tail, tail, c_symm]

theorem tail_int [BaseAPI] (hp : 0 < p) (x : d.M) : Integrable (tail n p x) μ :=
  integ (continuous_const.div
    ((continuous_const.add (continuous_const.mul (c_cont _))).pow _)
    (fun y => by have := c_nonneg x y; positivity))

theorem c_bound [BaseAPI] (x : d.M) : ∃ C, ∀ y, d.cdist x y ≤ C := by
  cases d
  · obtain ⟨C, h⟩ := (isCompact_univ (X := S3)).exists_bound_of_continuousOn
      (c_cont (d := .space) x).continuousOn
    exact ⟨C, fun y => (le_abs_self _).trans (h y trivial)⟩
  · obtain ⟨C, h⟩ := (per_cdist x).exists_bound (c_cont (d := .cyl) x)
    exact ⟨C, fun y => (le_abs_self _).trans (h y)⟩
end

variable [BaseAPI]

/-- L¹ control, uniform in the period. Sum dyadic annuli. -/
theorem tail_est (d : Page) {n : ℕ} (hn : 5 ≤ n) :
    ∃ B : ℝ, ∀ [Period] (x : d.M) {p}, 0 < p →
      (∫ y, tail n p x y ∂d.waves.μ) ≤ B := by
  obtain ⟨C, hc⟩ := vol d
  let M := max C 0
  have hM : 0 ≤ M := le_max_right ..
  refine ⟨M * 2^d.dim * 2, ?_⟩
  intro _ x p hp
  obtain ⟨D, hd⟩ := c_bound x
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 + p * D) one_lt_two
  let r (j : ℕ) := 2^j * 2 / p
  let S j := {y | d.cdist x y ≤ r j}
  let f j := (S j).indicator (fun _ => p^d.dim / (2^j)^(d.dim+1))
  have hm j : MeasurableSet (S j) := measurableSet_le (c_cont x).measurable measurable_const
  have hi j : Integrable (f j) d.waves.μ := (integrable_const _).indicator (hm j)
  have hnn : d.dim + 1 ≤ n := le_trans (by cases d <;> decide) hn
  calc
    _ ≤ ∫ y, ∑ j ∈ Finset.range N, f j y ∂d.waves.μ := by
      refine integral_mono (tail_int hp x) (integrable_finsetSum _ fun _ _ => hi _) (fun y => ?_)
      have hy := c_nonneg x y
      obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near
        (le_add_of_nonneg_right (mul_nonneg hp.le hy)) one_lt_two
      have hj : j < N := (pow_lt_pow_iff_right₀ (M₀ := ℝ) one_lt_two).mp
        (hlo.trans_lt (lt_of_le_of_lt (by gcongr; exact hd _) hN))
      have hmem : y ∈ S j := (le_div_iff₀' hp).mpr (by rw [← pow_succ]; linarith only [hhi])
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => f j y)
        (fun _ _ => indicator_nonneg (by intros; positivity) _) (Finset.mem_range.mpr hj))
      simp only [tail, f, indicator_of_mem hmem]
      gcongr 1
      exact (pow_le_pow_right₀ (one_le_pow₀ one_le_two) hnn).trans (by gcongr)
    _ ≤ M * 2^d.dim * ∑ j ∈ Finset.range N, (1/2 : ℝ)^j := by
      rw [integral_finsetSum _ (fun _ _ => hi _), Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [integral_indicator (hm _), setIntegral_const, smul_eq_mul]
      have hr : 0 ≤ r j := by unfold r; positivity
      grw [hc x _ hr, show C ≤ M from le_max_left ..]
      rw [div_pow, div_pow, one_pow]
      apply le_of_eq
      field_simp
      ring
    _ ≤ _ := by
      gcongr; rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
      linarith only [show 0 ≤ (1/2 : ℝ)^N by positivity]

omit [BaseAPI] in
theorem tail_product [Period] {p : ℝ} (n) (hp : 0 < p) (x y z : d.M) :
    tail n p x z * tail n p y z ≤
      2^n * tail n p x y * (tail n p x z + tail n p y z) := by
  have h (x y : d.M) (e : d.cdist x z ≤ d.cdist y z) :
      tail n p y z ≤ 2^n * tail n p x y := by
    have he : d.cdist x y ≤ 2 * d.cdist y z := by
      grw [c_tri x z y, e]
      rw [two_mul, c_symm y z]
    have := c_nonneg y z
    have := c_nonneg x y
    unfold tail
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
        mul_comm (2^n), mul_assoc, ← mul_pow]
    gcongr
    grw [he]; linarith
  have := tail_pos (n := n) hp x y
  have hx := tail_pos (n := n) hp x z
  have hy := tail_pos (n := n) hp y z
  rw [mul_add]
  rcases le_total (d.cdist x z) (d.cdist y z) with e|e
  · rw [mul_comm (tail n p x z)]
    grw [h _ _ e]
    exact le_add_of_nonneg_right (by positivity)
  · grw [h _ _ e, tail_symm y x]
    exact le_add_of_nonneg_left (by positivity)

omit [BaseAPI] [LocalGeoAPI] in
scoped instance : Nonempty d.M := by
  cases d
  · exact inferInstanceAs (Nonempty S3)
  · exact inferInstanceAs (Nonempty ESU)

variable [HPeriod] {n : ℕ} {p A B : Hy ℝ} {b : Budget}

theorem tail_bound (x : Hy d.M) (hp : Ev (0 < p)) (hn : 5 ≤ n) :
    (∫ y, tail n p x y ∂d.waves.μ) ≲ 1 := by
  obtain ⟨D, hd⟩ := tail_est d hn
  refine bound_one_iff.mpr ⟨D, hp.mono fun h => ?_⟩
  rw [abs_of_nonneg (integral_nonneg (fun y => (tail_pos h _ y).le))]
  exact hd _ h

theorem conv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : Hy d.M} {f : Hy (d.M → E)} (hp : Ev (0 < p)) (hn : 5 ≤ n)
    (hf : ∀ z : Hy d.M, ‖f z‖ ≲[b] A * tail n p x z * tail n p z y) :
    ‖∫ z, f z ∂d.waves.μ‖ ≲[b] A * tail n p x y := by
  obtain ⟨C, hc, hpos, hf⟩ := b.uniform (fun _ => True) (fun z => ‖f z‖)
    (fun z => A * tail n p x z * tail n p z y) (fun z _ => hf z)
  obtain ⟨D, hd⟩ := tail_est d hn
  refine b.of_at (b.mul hc (b.const (2^n * (D+D)))) ?_
  filter_upwards [hp, hpos, hf] with _ h hc hf
  have ht := tail_pos (n := n) h x y
  have ix := tail_int (n := n) h x
  have iy := tail_int (n := n) h y
  rw [abs_mul A, abs_of_pos ht, abs_norm]
  refine (norm_integral_le_of_norm_le
    ((((ix.add iy).const_mul (2^n * tail n p x y)).const_mul |A|).const_mul C)
    (.of_forall fun z => ?_)).trans ?_
  · specialize hf z trivial
    rw [abs_norm, tail_symm z y, mul_assoc, abs_mul,
      abs_of_pos (mul_pos (tail_pos h x z) (tail_pos h y z))] at hf
    grw [hf, tail_product _ h]
    exact le_rfl
  · rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_add' ix iy]
    grw [hd _ h, hd _ h]
    exact le_of_eq (by ring)

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {X X' : Hy (d.Op I J)}

section
omit [LocalGeoAPI] [BaseAPI]

omit [HPeriod] in
theorem via_eq {x y z : Hy ℝ} (h : y ≲[b] z) (e : Ev (x = y)) : x ≲[b] z :=
  .trans (.of_ev_eq e) h

theorem swift (r : Ev (RegularKernel d X))
    (h : ∀ x y : Hy d.M, ‖kernel d X x y‖ ≲[b] A * tail n p x y) :
    Swift d b A p n X :=
  ⟨r, by simpa only [tail, ← mul_div_assoc] using h⟩

theorem bound (h : Swift d b A p n X) (x y : Hy d.M) :
    ‖kernel d X x y‖ ≲[b] A * tail n p x y := by
  simpa only [tail, ← mul_div_assoc] using h.bound x y

theorem add (h : Swift d b A p n X) (g : Swift d b A p n X') :
    Swift d b A p n (X + X') := by
  refine swift ?_ (fun x y => ?_)
  · filter_upwards [h.reg, g.reg] with _ h g using h.add g
  · simp only [kernel_add, Pi.add_apply]
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
      ((bound h x y).add (bound g x y))

theorem neg (h : Swift d b A p n X) : Swift d b A p n (-X) :=
  swift (h.reg.mono fun h => h.neg)
    fun x y => by simpa only [kernel_neg, Pi.neg_apply, norm_neg] using bound h x y

end

omit [BaseAPI] in
theorem rescale {q : Hy ℝ} (h : Swift d b A p n X) (hp : Ev (0 < p)) (hq : Ev (0 < q))
    (e : p ≐[b] q) : Swift d b A q n X := by
  refine swift h.reg (fun x y => (bound h x y).trans (.mul .rfl ?_))
  have hc : Ev (0 ≤ d.cdist x y) := .of_forall (c_nonneg ..)
  have hs : 1 + q * d.cdist x y ≲[b] 1 + p * d.cdist x y := by
    refine .add (.of_le (.of_forall zero_le_one) ?_) ((e.2.mul .rfl).trans (.of_le ?_ ?_))
    · filter_upwards [hp, hc] with _ h g using le_add_of_nonneg_right (mul_nonneg h.le g)
    · filter_upwards [hp, hc] with _ h g using mul_nonneg h.le g
    · exact .of_forall (le_add_of_nonneg_left zero_le_one)
  simp only [tail, div_eq_mul_inv]
  refine (e.1.pow _).mul ?_
  obtain ⟨D, hd, _, he⟩ := hs.pow n
  refine b.of_at hd ?_
  filter_upwards [hp, hq, hc, he] with _ hp hq hc he
  rw [abs_inv, abs_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_comm _ D]
  exact he

theorem swift_mul {Y : Hy (d.Op L I)} (h : Swift d b A p n X) (g : Swift d b B p n Y)
    (hp : Ev (0 < p)) (hn : 5 ≤ n) : Swift d b (A*B) p n (X ⊚ Y) := by
  refine swift ?_ (fun x y => ?_)
  · filter_upwards [h.reg, g.reg] with _ h g using (mul h g).1
  refine via_eq (conv (f := fun z => kernel d X x z * kernel d Y z y) hp hn ?_) ?_
  · intro z
    refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_mm ..))) ?_
    exact .mul_left (.const _) (((bound h x z).mul (bound g z y)).trans
      (.of_ev_eq (.of_forall (by intro; ring))))
  · filter_upwards [h.reg, g.reg] with _ h g
    rw [(mul h g).2]

omit [BaseAPI] [LocalGeoAPI] [HPeriod] in
theorem major {f g : Hy (d.M → d.M → ℝ)}
    (hf : ∀ x y : Hy d.M, f x y ≲[b] A * g x y)
    (hg : Ev (∀ x y, 0 ≤ g x y)) :
    ∃ C : Hy ℝ, C ≲[b] A ∧ Ev (0 ≤ C) ∧ Ev (∀ x y, f x y ≤ C * g x y) := by
  obtain ⟨D, hd, hpos, hb⟩ := b.uniform (α := d.M × d.M) (fun _ => True)
    (fun p => f p.1 p.2) (fun p => A * g p.1 p.2) (fun _ _ => hf _ _)
  refine ⟨D * |A|, (b.bound_one.mpr hd).mul_left (.abs .rfl),
    hpos.mono (fun h => mul_nonneg h.le (abs_nonneg _)), ?_⟩
  filter_upwards [hb, hg] with _ hb hg
  intro x y
  grw [le_abs_self (f x y), hb (x,y) trivial]
  rw [abs_mul, abs_of_nonneg (hg x y), mul_assoc]

theorem omb (h : Swift d b A p n X) (hp : Ev (0 < p)) (hn : 5 ≤ n) :
    OMB b 1 1 X A := by
  obtain ⟨C, hc, hpos, hb⟩ := major (f := fun x y => ‖kernel d X x y‖)
    (g := tail n p) (bound h) (hp.mono fun h _ _ => (tail_pos h ..).le)
  obtain ⟨D, hd⟩ := tail_est d hn
  refine ⟨Good.cost I J * (C * |D|), ?_, .mul_left (.const _) (hc.mul_right (.const _))⟩
  change Ev (MBd 1 1 X (Good.cost I J * (C * |D|)))
  filter_upwards [hp, hpos, hb, h.reg] with _ hp hpos hb hr
  have hh x : (∫ y, C * tail n p x y ∂d.waves.μ) ≤ C * |D| := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((hd x hp).trans (le_abs_self _)) hpos
  rw [← hr.eq]
  refine (reg_good hr).schur (by positivity)
    (fun x => (integral_mono ?_ ((tail_int hp x).const_mul C) (hb x)).trans (hh x))
    (fun y => (integral_mono ?_ ((tail_int hp y).const_mul C) ?_).trans (hh y))
  · exact integ ((reg_good hr).cont' continuous_const continuous_id).norm
  · exact integ ((reg_good hr).cont' continuous_id continuous_const).norm
  · exact fun x => by dsimp; grw [hb, tail_symm x y]

omit [HPeriod] in
theorem comm [Period] {T : d.Op I J} (h : RegularKernel d T)
    {f : d.M → ℂ} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ x y, ‖f x - f y‖ ≤ C * d.cdist x y) :
    Has (d.waves.sop f ⊚ T - T ⊚ d.waves.sop f)
      (fun x y => (f x - f y) • kernel d T x y) := by
  classical
  have hcont : LipschitzWith ⟨C, hc⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm]; exact (hf x y).trans (mul_le_mul_of_nonneg_left (c_le ..) hc)
  have hp (L : Type) : d.Per (fun x => scalarMat (I := L) (f x)) := by
    refine (per_iff _ _).mpr fun x y e => congrArg _ ?_
    simpa [e, sub_eq_zero] using hf x y
  have hg (L : Type) : Continuous (fun x => scalarMat (I := L) (f x)) :=
    continuous_matrix fun _ _ => hcont.continuous.mul continuous_const
  rw [Modes.sop_eq, Modes.sop_eq]
  have l := left h (hp J) (hg J)
  have r := right h (hp I) (hg I)
  refine ⟨l.1.sub r.1, ?_⟩
  rw [kernel_sub, l.2, r.2]
  funext x y
  simp [scalarMat_eq, sub_smul]

theorem comm_scalar (h : Swift d b A p (n+1) X) {f : Hy (d.M → ℂ)} (hp : Ev (0 < p))
    (hf : ∀ x y : Hy d.M, ‖f x - f y‖ ≲[b] B * d.cdist x y) :
    Swift d b (A * (B / p)) p n (d.waves.sop f ⊚ X - X ⊚ d.waves.sop f) := by
  obtain ⟨_, -, hc, hb⟩ := major (f := fun x y => ‖f x - f y‖)
    (g := d.cdist) hf (.of_forall (c_nonneg (d := d)))
  refine swift ?_ (fun x y => ?_)
  · filter_upwards [h.reg, hc, hb] with _ h hc hb using (comm h hc hb).1
  · refine via_eq (((hf x y).mul (bound h x y)).trans (.of_abs_le ?_)) ?_
    · filter_upwards [hp] with _ hp
      rw [show B * _ * _ =
          A * (B / p) * tail n p x y * ((p * d.cdist x y) / (1 + p * d.cdist x y)) from by
        dsimp [tail]; rw [pow_succ]; field_simp]
      have := c_nonneg x y
      rw [abs_mul, abs_of_nonneg (a := _ / (1 + _)) (by positivity)]
      exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))
    · filter_upwards [h.reg, hc, hb] with _ h hc hb
      rw [(comm h hc hb).2, norm_smul]

omit [BaseAPI] in
theorem lower (h : Swift d b A p n X) (hp : Ev (0 < p)) {m} (hm : m ≤ n) :
    Swift d b A p m X := by
  refine swift h.reg (fun x y => (bound h x y).trans (.mul .rfl (.of_abs_le ?_)))
  filter_upwards [hp] with _ hp
  rw [abs_of_pos (tail_pos hp x y), abs_of_pos (tail_pos hp x y)]
  have he := le_add_of_nonneg_right (a := (1:ℝ)) (mul_nonneg hp.le (c_nonneg x y))
  unfold tail; gcongr

omit [HPeriod] in
theorem decay : KernelAPI.Decay where
  integral_tail _ := tail_bound
  integrable_tail d := by
    intro p x hp n
    exact hp.mono (fun hp => tail_int hp x)
  tail_conv d := by
    intros
    simp only [mul_div_assoc]
    exact conv ‹_› ‹_› ‹_›
  mono h e := swift h.reg fun x y => (bound h x y).trans (e.mul .rfl)
  mono_budget h e := swift h.reg fun x y => (bound h x y).mono e
  congr h e := by
    refine swift ?_ (fun x y => via_eq (bound h x y) ?_)
    · filter_upwards [h.reg, e] with _ h e; rwa [← e]
    · filter_upwards [e] with _ e; rw [e]
  lower h hp := lower h hp
  rescale := rescale
  zero := swift (.of_forall .zero)
    fun _ _ => by simp only [kernel_zero, Pi.zero_apply, norm_zero]; exact .zero
  add := add
  neg := neg
  sub h g := by simpa only [sub_eq_add_neg] using add h (neg g)
  smul h _ hc := swift (h.reg.mono fun h => h.smul _)
    fun x y => by
      simp only [kernel_smul, Pi.smul_apply, norm_smul, mul_assoc]
      exact hc.mul (bound h x y)
  dag h := swift (h.reg.mono fun h => (dag h).1)
    fun x y => by
      refine via_eq ((bound h y x).trans (.of_ev_eq ?_)) ?_
      · exact .of_forall (by intro; rw [tail_symm y x])
      · filter_upwards [h.reg] with _ h
        rw [(dag h).2, Matrix.norm_conjTranspose]
  mul := swift_mul
  comm_scalar := comm_scalar
  omb := omb

end

variable {d : Page} {I J L H E : Type}
variable [Fintype I] [Fintype J] [Fintype L] [Fintype H]
variable {n : ℕ}

/-! ## Cell

For the cell formula, we test on a spectral wave at a time. Consider its
pullback to the torus with the input cutoff. We can express each of its
Fourier coefficients as an integral against the wave, using the pushforward
of an exponential (see `pull_col`). The rest is the formula for the torus
left quantization acting on a coefficient sequence, plus summation and
continuity justifications.
-/

namespace Cell
open scoped Topology

/-! ### Torus quantization, acting on a single-fiber column -/

def basis (a : MSym n I J) (k : Λ n) (z : V n) : Matrix J I ℂ :=
  osc k z • a (z, freq k)

omit [Fintype I] [Fintype J] in
theorem tor_get (a : MSym n I J) (k : Λ n) (i) (q) :
    (torLeft a).get q (k,i) = analyze (fun z => basis a k z q.2 i) q.1 := by
  simp only [basis, Matrix.smul_apply, smul_eq_mul, analyze_osc_mul]
  unfold torLeft
  change xhat a (q.1 - k) (qtCenter 0 q.1 k) q.2 i = _
  simp [qtCenter, xhat, manalyze_apply]

theorem int_sum {α : Type} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {F : Λ n → α → ℂ} {f : α → ℂ}
    (hc : ∀ k, Continuous (F k)) {u : Λ n → ℝ} (hu : Summable u)
    (hb : ∀ k y, ‖F k y‖ ≤ u k) (hs : ∀ y, HasSum (fun k => F k y) (f y)) :
    HasSum (fun k => ∫ y, F k y ∂ν) (∫ y, f y ∂ν) :=
  hasSum_integral_of_dominated_convergence (fun k _ => u k)
    (fun k => (hc k).aestronglyMeasurable)
    (fun k => .of_forall (hb k)) (.of_forall fun _ => hu)
    (integrable_const _) (.of_forall hs)

structure SeriesOK (a : MSym n I J) : Prop where
  per (k) : TPer (basis a k)
  cont (k) : Continuous (basis a k)
  major : ∃ c : Λ n → ℝ, Summable c ∧ ∀ k z, ‖basis a k z‖ ≤ c k

theorem tor_rep {a : MSym n I J} (h : SeriesOK a)
    (w : FSeq n I) (i : I) (hw : ∀ k j, j ≠ i → w (k,j) = 0)
    (hb : ∃ D, ∀ k, ‖w (k,i)‖ ≤ D) :
    TorRep (torLeft a w)
      (fun z j => ∑' k, basis a k z j i * w (k,i)) := by
  obtain ⟨D, hd⟩ := hb
  obtain ⟨c, hc, hm⟩ := h.major
  have ht j k := (h.cont k).matrix_elem j i
  have hf j k z : ‖basis a k z j i * w (k,i)‖ ≤ c k * D := by
    rw [norm_mul]
    apply mul_le_mul _ (hd k) (norm_nonneg _) ((norm_nonneg _).trans (hm k z))
    exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans (hm k z)
  have cm j := continuous_tsum (fun k => (ht j k).mul continuous_const)
    (hc.mul_right D) (hf j)
  simp only [Pi.mul_apply] at cm
  refine ⟨fun z l => funext fun j => by simp only [h.per _ z l],
    memLp_tvol (continuous_pi cm) _, funext fun q => ?_⟩
  rw [MatOp.ap_eq, pair_def, vanalyze_apply, analyze_eq (integrable_tvol (cm q.2))]
  suffices ∀ {b : ℂ} {F : FSeq n I}, HasSum F b → b = hsum F by
    apply this
    have hi : Function.Injective (fun k : Λ n => (k,i)) := fun _ _ e => congrArg Prod.fst e
    refine (hi.hasSum_iff ?_).mp ?_
    · rintro ⟨k,j⟩ hj
      rw [hw k j (by rintro rfl; exact hj ⟨k,rfl⟩), mul_zero]
    refine (int_sum (F := fun k z => osc (-q.1) z * (basis a k z q.2 i * w (k,i)))
      (fun k => (continuous_osc _).mul ((ht q.2 k).mul continuous_const))
      (hc.mul_right D) ?_ ?_).congr_fun ?_
    · intro k z
      rw [norm_mul, norm_osc, one_mul]
      exact hf q.2 k z
    · intro z
      exact ((hc.mul_right D).of_norm_bounded fun k => hf q.2 k z).hasSum.mul_left _
    · intro k
      rw [Function.comp_apply, MatOp.col_apply, MatOp.dag_get, starRingEnd_self_apply,
        tor_get, analyze_eq (integrable_tvol (ht q.2 k)), ← integral_mul_const]
      simp only [mul_assoc]
  intro _ _ hs
  rw [hsum_eq hs.summable, hs.tsum_eq]

/-! ### Chart frequency change -/

variable (s : d.Chart) [LocalGeoAPI]

theorem pt_cont : Continuous (d.pt s) := by
  cases d
  · exact (SPatch.cd_pt s).continuous
  · exact (Patch.cd_pt s).continuous

theorem freq_cont : Continuous (d.freq s) := by
  cases d
  · exact (SPatch.contDiff_freq s).continuous
  · exact (Patch.contDiff_freq s).continuous

theorem cot : ∃ c : d.Vec → Mat d.dim d.dim,
    Continuous c ∧ ∀ u, c u * d.freq s u = 1 := by
  cases d
  · exact ⟨_, (SPatch.contDiff_cot s).continuous, SPatch.cot_freq s⟩
  · exact ⟨_, (Patch.contDiff_cot s).continuous, Patch.cot_freq s⟩

theorem freq_inverse {S : Set d.Vec} (hs : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ S, ∀ ξ, brk ξ ≤ C * (1 + ‖d.freq s u *ᵥ ξ‖) := by
  obtain ⟨c, hc, he⟩ := cot s
  let mv : Mat d.dim d.dim →ₗ[ℝ] d.Vec →L[ℝ] d.Vec :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)
  obtain ⟨D, hd⟩ := hs.exists_bound_of_continuousOn
    (mv.continuous_of_finiteDimensional.comp hc).continuousOn
  refine ⟨1 + Fintype.card (Fin d.dim) * |D|, by positivity, fun u hu ξ => ?_⟩
  have hh : ‖c u *ᵥ (d.freq s u *ᵥ ξ)‖ ≤ |D| * ‖d.freq s u *ᵥ ξ‖ :=
    ((mv (c u)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hd u hu).trans (le_abs_self D)) (norm_nonneg _))
  rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec] at hh
  grw [brk_le, hh]
  linarith only [norm_nonneg (d.freq s u *ᵥ ξ),
    show 0 ≤ Fintype.card (Fin d.dim) * |D| by positivity]

variable [Period] {a : d.Sym I J}

theorem major (ha : CellDecay d a) {S : Set d.Vec} (hs : IsCompact S) :
    ∃ c : Λ d.dim → ℝ, Summable c ∧
      ∀ k x, ∀ u ∈ S, ‖a x (d.freq s u *ᵥ freq k)‖ ≤ c k := by
  obtain ⟨D, hd, hb⟩ := freq_inverse s hs
  obtain ⟨C, hc⟩ := ha.decay
  have h5 : -(5 : ℝ) < -d.dim := by cases d <;> norm_num [Page.dim]
  refine ⟨_, (summable_sob h5).mul_left (|C| * D ^ 5), fun k x u hu => (hc _ _).trans ?_⟩
  rw [sob_apply, Real.rpow_neg (brk_nonneg _), Real.rpow_ofNat, ← div_eq_mul_inv]

  have := brk_pos (freq k)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · exact hb u hu _

theorem summable (ha : CellDecay d a) (x : d.M) (u z : d.Vec) :
    Summable (fun k => osc k z • a x (d.freq s u *ᵥ freq k)) := by
  obtain ⟨c, hc, hb⟩ := major s ha (isCompact_singleton (x := u))
  exact hc.of_norm_bounded fun k => by
    rw [norm_smul, norm_osc, one_mul]
    exact hb k x u rfl

variable {g h χ : d.Vec → ℝ}

omit [Period] in
theorem cont_fold [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : CubeCut χ) {f : d.Vec → E} (hf : Continuous f) :
    Continuous (fun z => χ (intoCube z) • f (intoCube z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : ‖intoCube z‖ < 1/2
  · have hi : ContinuousAt intoCube z :=
      ((continuous_id.sub continuous_const).add continuous_const).continuousAt.congr
        ((eventually_intoCube hz).mono fun _ e => e.symm)
    exact (hc.continuous.smul hf).continuousAt.comp hi
  · apply (continuousAt_const (y := (0 : E))).congr
    filter_upwards [continuous_norm_intoCube.continuousAt.eventually
      (lt_mem_nhds (show 25/64 < ‖intoCube z‖ by linarith))] with y hy
    rw [hc.supp _ hy, zero_smul]

omit [Fintype I] [Fintype J] [LocalGeoAPI] [Period] in
theorem toTor (u ξ) :
    d.toTor s χ a (u, ξ) = χ (intoCube u) •
      a (d.pt s (intoCube u)) (d.freq s (intoCube u) *ᵥ ξ) := by
  cases d <;> rfl

theorem series (ha : CellDecay d a) (hc : CubeCut χ) : SeriesOK (d.toTor s χ a) where
  per k z l := by rw [basis, basis, tper_osc _ _ _, toTor, toTor, intoCube_add]
  cont k := by
    unfold basis; simp only [toTor]
    apply (continuous_osc k).smul
    exact cont_fold hc (ha.cont.comp
      ((pt_cont s).prodMk ((freq_cont s).matrix_mulVec continuous_const)))
  major := by
    have hs := isCompact_closedBall (0 : d.Vec) (1/2)
    obtain ⟨c, hsum, hb⟩ := major s ha hs
    obtain ⟨D, hd⟩ := hs.exists_bound_of_continuousOn hc.continuous.continuousOn
    refine ⟨_, hsum.mul_left D, fun k z => ?_⟩
    rw [basis, toTor, norm_smul, norm_osc, one_mul, norm_smul]
    have hz := mem_closedBall_zero_iff.mpr (norm_intoCube z)
    exact mul_le_mul (hd _ hz) (hb k _ _ hz) (norm_nonneg _)
      ((norm_nonneg _).trans (hd _ hz))

/-! ### Pullback and pushforward -/

def pull : (e : Page) → e.Chart → (e.Vec → ℝ) → MatOp (e.Idx × I) (Λ e.dim × I)
  | .space => SPatch.pull
  | .cyl => Patch.pull

omit [Fintype I] [Fintype J] [LocalGeoAPI] in
theorem implant (T : MatOp (Λ d.dim × I) (Λ d.dim × J)) :
    d.implant s g h T = (pull d s g)† ⊚ T ⊚ pull d s h := by cases d <;> rfl

def rate (g : d.Vec → ℝ) (x : d.M) : ℝ := d.weight s g x / d.half s (d.focus s x)

def push [SMul ℝ E] (g : d.Vec → ℝ) (f : d.Vec → E) (x : d.M) : E :=
  rate s g x • f (d.focus s x)

omit [LocalGeoAPI] in
theorem space_push [NormedAddCommGroup E] [NormedSpace ℝ E] (s : SPatch) (g : V 3 → ℝ)
    (f : V 3 → E) : push (d := .space) s g f = s.pushFn g f := by
  funext x
  simp only [push, rate, Page.weight, Page.half, Page.focus, SPatch.weight, SPatch.pushFn]
  split
  · rfl
  · rw [zero_div, zero_smul]

omit [LocalGeoAPI] in
theorem cyl_push [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Patch) (g : V 4 → ℝ)
    (f : V 4 → E) : push (d := .cyl) s g f = s.pushFn g f := by
  funext x
  simp only [push, rate, Page.weight, Page.half, Page.focus, Patch.weight, Patch.pushFn]
  split
  · rfl
  · rw [zero_div, zero_smul]

theorem push_cont [NormedAddCommGroup E] [NormedSpace ℝ E] (hg : CubeCut g)
    {f : d.Vec → E} (hf : Continuous f) : Continuous (push s g f) := by
  have cf : ContDiff ℝ 0 f := contDiff_zero.mpr hf
  have cg : ContDiff ℝ 0 g := contDiff_zero.mpr hg.continuous
  cases d
  · rw [space_push]
    exact (SPatch.cm_pushFn s hg.supp (by simp) cg (fun _ _ => cf.contDiffAt)).continuous
  · rw [cyl_push]
    exact (Patch.cm_pushFn s hg.supp (by simp) cg (fun _ _ => cf.contDiffAt)).continuous

theorem push_per [NormedAddCommGroup E] [NormedSpace ℝ E] (f : d.Vec → E) :
    d.Per (push s g f) := by
  cases d
  · trivial
  · rw [cyl_push]
    exact Patch.per_pushFn s g f

omit [LocalGeoAPI] in
theorem rep_push [LocalSobAPI] (hg : CubeCut g) {u : FSeq d.dim I} {f} (hf : TorRep u f) :
    d.Rep ((pull d s g)† u) (push s g f) := by
  cases d
  · rw [space_push]
    exact SPatch.rep_push s hg hf
  · rw [cyl_push]
    exact Patch.rep_push s hg hf

omit [LocalGeoAPI] in
theorem rate_mul (x : d.M) :
    rate s (g * χ) x = rate s g x * χ (d.focus s x) := by
  cases d <;>
    simp only [rate, Page.weight, SPatch.weight, Patch.weight, Page.focus, Pi.mul_apply] <;>
    split <;> ring

theorem rate_support (hg : CubeCut g) {x} (hx : rate s g x ≠ 0) :
    intoCube (d.focus s x) = d.focus s x ∧ d.cdist (d.pt s (d.focus s x)) x = 0 := by
  have hw : d.weight s g x ≠ 0 := fun e => hx (by rw [rate, e, zero_div])
  have h : g (d.focus s x) ≠ 0 ∧ d.cdist (d.pt s (d.focus s x)) x = 0 := by
    cases d
    · simp only [Page.weight, SPatch.weight] at hw
      split at hw
      · exact ⟨hw, dist_eq_zero.mpr (SPatch.pt_loc s ‹_›)⟩
      · exact (hw rfl).elim
    · simp only [Page.weight, Patch.weight] at hw
      split at hw
      · exact ⟨hw, Patch.pt_focus s ‹_›⟩
      · exact (hw rfl).elim
  refine ⟨intoCube_eq ?_, h.2⟩
  by_contra! he
  exact h.1 (hg.supp _ (lt_of_lt_of_le (by norm_num) he))

variable [BaseAPI]

theorem pushed_basis (ha : CellDecay d a) (hg : CubeCut g) (k) (x : d.M) :
    push s g (basis (d.toTor s χ a) k) x =
      rate s (g * χ) x • osc k (d.focus s x) • a x (d.freq s (d.focus s x) *ᵥ freq k) := by
  rw [push, basis, toTor, rate_mul, mul_smul]
  by_cases hx : rate s g x = 0
  · rw [hx, zero_smul, zero_smul]
  obtain ⟨hu, he⟩ := rate_support s hg hx
  rw [hu, (per_iff _ _).mp ha.per _ _ he, smul_comm (osc ..)]

omit [LocalGeoAPI] in
theorem per_bound [NormedAddCommGroup E] {f : d.M → E} (hp : d.Per f)
    (hc : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨_, hs, hw⟩ := wrap_compact d
  obtain ⟨C, h⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|, abs_nonneg _, fun x => ?_⟩
  obtain ⟨y, hy, e⟩ := hw x
  rw [← (per_wrap _).mp hp _ _ e]
  exact (h y hy).trans (le_abs_self _)

theorem rate_bound (hg : CubeCut g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖rate s g x‖ ≤ C := by
  obtain ⟨C, hc, h⟩ := per_bound (push_per s (fun _ => (1 : ℝ)))
    (push_cont s hg continuous_const)
  refine ⟨C, hc, fun x => ?_⟩
  simpa only [push, smul_eq_mul, mul_one] using h x

omit [LocalGeoAPI] in
theorem mode_ok (k : d.Idx) :
    Continuous (d.waves.mode k) ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖d.waves.mode k x‖ ≤ D := by
  have e : d.waves.mode k = fun x => wave (k,()) x () := by
    funext x
    simp [wave]
  rw [e]
  have hc := (continuous_apply ()).comp (wave_cont (k,()))
  refine ⟨hc, per_bound ((per_wrap _).mpr fun x y h => ?_) hc⟩
  exact congrFun ((per_wrap _).mp (rep_per (rep_wave _)) x y h) ()

omit [BaseAPI] [LocalGeoAPI] in
theorem osc_norm (k : Λ d.dim) (y : d.M) :
    ‖conj (push s h (osc k) y)‖ = ‖rate s h y‖ := by
  simp [push]

omit [LocalGeoAPI] in
theorem pull_col [LocalSobAPI] (hh : CubeCut h) (q : d.Idx × I) (k) :
    (pull d s h).col q (k,q.2) =
      ∫ y, conj (push s h (osc k) y) * d.waves.mode q.1 y ∂d.waves.μ := by
  have hr := rep_push s hh (TorRep.rep_unit (k,q.2))
  rw [MatOp.ap_unit] at hr
  have e := congrFun (rep_coeff_eq hr) q
  rw [cf_apply (rep_int hr), MatOp.col_apply, MatOp.dag_get] at e
  rw [MatOp.col_apply, ← starRingEnd_self_apply (R := ℂ) ((pull d s h).get (k,q.2) q),
      ← e, ← integral_conj]
  simp [push, mul_comm]

omit [LocalGeoAPI] [BaseAPI] [Fintype I] in
theorem pull_zero (q : d.Idx × I) (k) (i) (hi : i ≠ q.2) :
    (pull d s h).col q (k,i) = 0 := by
  classical
  cases d <;>
    simp only [MatOp.col_apply, pull, SPatch.pull, Patch.pull, unit_apply, hi, ↓reduceIte, mul_zero]

theorem pull_bdd [LocalSobAPI] (hh : CubeCut h) (q : d.Idx × I) :
    ∃ D, ∀ k, ‖(pull d s h).col q (k,q.2)‖ ≤ D := by
  obtain ⟨C, hc, hb⟩ := rate_bound s hh
  obtain ⟨M, _, hm⟩ := (mode_ok q.1).2
  refine ⟨∫ _ : d.M, C * M ∂d.waves.μ, fun k => ?_⟩
  rw [pull_col s hh]
  refine norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun y => ?_)
  rw [norm_mul, osc_norm]
  exact mul_le_mul (hb y) (hm y) (norm_nonneg _) hc

/-! ### Implanted operator -/

variable {b : MSym d.dim I J}

def termK (g h : d.Vec → ℝ) (b : MSym d.dim I J)
    (k : Λ d.dim) (x y : d.M) : Matrix J I ℂ :=
  conj (push s h (osc k) y) • push s g (basis b k) x

def kernelK (g h : d.Vec → ℝ) (b : MSym d.dim I J)
    (x y : d.M) : Matrix J I ℂ :=
  ∑' k, termK s g h b k x y

omit [BaseAPI] in
theorem term_cont (hg : CubeCut g) (hh : CubeCut h) (hb : SeriesOK b) (k) :
    Continuous (Function.uncurry (termK s g h b k)) :=
  ((push_cont s hh (continuous_osc k)).star.comp continuous_snd).smul
    ((push_cont s hg (hb.cont k)).comp continuous_fst)

theorem term_bound (hg : CubeCut g) (hh : CubeCut h) (hb : SeriesOK b) :
    ∃ c : Λ d.dim → ℝ, Summable c ∧ ∀ k x y, ‖termK s g h b k x y‖ ≤ c k := by
  obtain ⟨G, _, hg⟩ := rate_bound s hg
  obtain ⟨H, hH, hh⟩ := rate_bound s hh
  obtain ⟨c, hc, hm⟩ := hb.major
  refine ⟨_, (hc.mul_left G).mul_left H, fun k x y => ?_⟩
  rw [termK, norm_smul, osc_norm, push, norm_smul]
  grw [hh y, hm k, hg x]
  exact (norm_nonneg _).trans (hm k 0)

theorem goodK (hg : CubeCut g) (hh : CubeCut h) (hb : SeriesOK b) :
    Good (kernelK s g h b) where
  cont := by
    obtain ⟨c, hc, hm⟩ := term_bound s hg hh hb
    exact continuous_tsum (term_cont s hg hh hb) hc (fun k z => hm k z.1 z.2)
  left _ _ e := by
    funext y
    simp only [kernelK, termK, (per_wrap _).mp (push_per s (g := g) (basis b _)) _ _ e]
  right _ _ _ e := by
    simp only [kernelK, termK, (per_wrap _).mp (push_per s (g := h) (osc _)) _ _ e]

theorem actK [LocalSobAPI] (hg : CubeCut g) (hh : CubeCut h) (hb : SeriesOK b)
    (q : d.Idx × I) (x : d.M) (j) :
    act (kernelK s g h b) (wave q) x j =
      ∑' k, push s g (basis b k) x j q.2 * (pull d s h).col q (k,q.2) := by
  obtain ⟨c, hc, hm⟩ := term_bound s hg hh hb
  obtain ⟨hc', D, _, hd⟩ := mode_ok q.1
  rw [(goodK s hg hh hb).wave_at]
  refine (HasSum.tsum_eq ((int_sum
    (F := fun k y => termK s g h b k x y j q.2 * d.waves.mode q.1 y)
    (fun k => (((term_cont s hg hh hb k).comp (continuous_const.prodMk continuous_id)).matrix_elem
      j q.2).mul hc') (hc.mul_right D) ?_ ?_).congr_fun ?_)).symm
  · intro k y
    rw [norm_mul]
    have he := (Matrix.norm_entry_le_entrywise_sup_norm _ (i := j) (j := q.2)).trans (hm k x y)
    exact mul_le_mul he (hd y) (norm_nonneg _) ((norm_nonneg _).trans he)
  · intro y
    have hs : HasSum (fun k => termK s g h b k x y) (kernelK s g h b x y) :=
      (hc.of_norm_bounded fun k => hm k x y).hasSum
    refine HasSum.mul_right _ ?_
    let π : Matrix J I ℂ →+ ℂ := ⟨⟨fun M => M j q.2, rfl⟩, fun _ _ => rfl⟩
    exact hs.map π (continuous_id.matrix_elem j q.2)
  · intro k
    rw [pull_col s hh, ← integral_const_mul]
    simp only [termK, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
    congr 1; funext; ring

theorem realize [LocalSobAPI] (hg : CubeCut g) (hh : CubeCut h) (hb : SeriesOK b) :
    let T := d.implant s g h (torLeft b)
    RegularKernel d T ∧ kernel d T = kernelK s g h b := by
  refine (goodK s hg hh hb).via_col (fun q => ?_)
  rw [implant, MatOp.mul_col, MatOp.mul_col]
  have r := tor_rep hb ((pull d s h).col q) q.2 (pull_zero s q) (pull_bdd s hh q)
  refine Eq.mp (congrArg (d.Rep _) (funext fun x => funext fun j => ?_)) (rep_push s hg r)
  rw [actK s hg hh hb, push, Pi.smul_apply, ← tsum_const_smul'']
  refine tsum_congr fun k => ?_
  rw [push, Matrix.smul_apply, smul_mul_assoc]

theorem kernelK_eq (ha : CellDecay d a) (hg : CubeCut g) :
    kernelK s g h (d.toTor s χ a) = cellKernel d s (g * χ) h a := by
  funext x y
  rw [kernelK, cellKernel, ← tsum_const_smul'']
  refine tsum_congr fun k => ?_
  rw [termK, pushed_basis s ha hg, push, sub_eq_add_neg, osc_at_add, osc_at_neg, ← conj_osc]
  ext j i
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, map_mul,
    Complex.conj_ofReal, Complex.ofReal_mul, rate]
  ring

end Cell

theorem cell [LocalGeoAPI] [LocalSobAPI] [BaseAPI] : KernelAPI.Cell where
  summable s := Cell.summable s
  kernel_implant := by
    intro _ d I J _ _ s g h χ a hg hh hχ cg ch cχ ha
    obtain ⟨r, e⟩ := Cell.realize s ⟨hg,cg⟩ ⟨hh,ch⟩ (Cell.series s ha ⟨hχ,cχ⟩)
    exact ⟨r, e.trans (Cell.kernelK_eq s ha ⟨hg,cg⟩)⟩

/-! ## Steps

* `change_pos`: pull back to displacement via the exponential and
  translation, including a change of time cell in the cylinder case.
  No measurability assumption on the bare composition outside the displacement
  domain; we include the density (zero there) in the integrand.
* After scaling, this gives `rep`. In space, take coefficients and
  exchange integrals; for joint integrability we exploit that varying
  the base point at fixed displacement preserves volume. -/

namespace Step

variable {p : ℝ} {X : d.Op I J}

theorem sp_cont : Continuous Page.spatialDensity := by
  refine ((Real.continuous_sinc.comp (continuous_rad.min (continuous_const (y := Real.pi)))).pow
    2).congr (fun v => ?_)
  simp only [Pi.pow_apply, Function.comp_apply, Page.spatialDensity]
  split_ifs with h
  · rw [min_eq_left h.le]
  · rw [min_eq_right (not_lt.mp h), Real.sinc_of_ne_zero Real.pi_pos.ne', Real.sin_pi]
    simp

theorem space_cont : Continuous (space : V 4 → V 3) :=
  continuous_pi fun _ => continuous_apply _

theorem exp_cont : Continuous S3.exp := (S3.cd_exp (k := 0)).continuous

theorem step_cont {α : Type} [TopologicalSpace α] {x : α → d.M} {z : α → d.Vec}
    (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun i => d.step (-(p⁻¹ • z i)) (x i)) := by
  have v := (hz.const_smul p⁻¹).neg
  let : ContinuousMul S3 := ⟨(S3.cd_mul (k := 0)).continuous⟩
  cases d
  · exact (exp_cont.comp v).mul hx
  · exact (hx.fst.add ((continuous_apply 0).comp v)).prodMk
      ((exp_cont.comp (space_cont.comp v)).mul hx.snd)

section
variable [Period]

omit [Fintype I] [Fintype J] in
theorem cont (h : RegularKernel d X) (p) (z) : Continuous (stepKernel d p X · z) := by
  simp only [stepKernel]
  exact Continuous.smul (continuous_const (y := d.density (-(p⁻¹ • z)) / p ^ d.dim))
    (h.cont.comp (continuous_id.prodMk (step_cont continuous_id continuous_const)))

theorem meas (h : RegularKernel d X) (p) :
    StronglyMeasurable (Function.uncurry (stepKernel d p X)) := by
  have hd : Measurable d.density := by
    cases d
    · exact sp_cont.measurable
    · exact Measurable.ite (measurableSet_lt (measurable_pi_apply _).norm measurable_const)
        (sp_cont.comp space_cont).measurable measurable_const
  unfold Function.uncurry stepKernel
  exact ((hd.comp (continuous_snd.const_smul p⁻¹).neg.measurable).div_const _).stronglyMeasurable.smul
    (h.cont.comp (continuous_fst.prodMk (step_cont continuous_fst continuous_snd))).stronglyMeasurable

omit [Fintype I] [Fintype J] in
theorem spatial {T : SOp I J} (h : RegularKernel .space T) (p) :
    Continuous (Function.uncurry (stepKernel .space p T)) := by
  unfold Function.uncurry stepKernel
  exact ((sp_cont.comp (continuous_snd.const_smul p⁻¹).neg).div_const _).smul
    (h.cont.comp (continuous_fst.prodMk (step_cont continuous_fst continuous_snd)))

omit [Fintype I] [Fintype J] in
theorem per [BaseAPI] (X : d.Op I J) (p) : d.Per (stepKernel d p X) := by
  cases d with
  | space => trivial
  | cyl =>
    have e v x : Page.cyl.step v (ESU.shift Period.len x) =
        ESU.shift Period.len (Page.cyl.step v x) :=
      Prod.ext (add_right_comm ..) rfl
    obtain ⟨ha, hb⟩ := kernel_per _ X
    intro x
    funext z
    rw [stepKernel, stepKernel, e, ha x, hb x _]

end

/- Change from input position to displacement. -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def HasInt {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → E) (e : E) : Prop :=
  Integrable f μ ∧ (∫ a, f a ∂μ) = e

theorem HasInt.mp {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : β → E} {e} (h : HasInt ν f e) {g : α → β} (hg : MeasurePreserving g μ ν) :
    HasInt μ (fun a => f (g a)) e := by
  refine ⟨(hg.integrable_comp h.1.1).2 h.1, ?_⟩
  rw [← integral_map hg.measurable.aemeasurable, hg.map_eq, h.2]
  rw [hg.map_eq]; exact h.1.1

theorem change_of {α β : Type} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} {ν : Measure β} {s : Set α} {g : α → β} {r : α → ℝ}
    (hc : Change μ s g r ν) {f : β → E} {e} (h : HasInt ν f e)
    {F} (he : ∀ a, F a = s.indicator (fun a => r a • f (g a)) a) :
    HasInt μ F e := by
  rw [funext he, HasInt, integrable_indicator_iff hc.ms, integral_indicator hc.ms]
  exact ⟨(hc.integrable f).mp h.1, (hc.integral f).symm.trans h.2⟩

variable [Period]
local notation "D" => (Period.len / 2)

def shiftBy (x : ESU) (y : ESU) : ESU := (x.1 + y.1, y.2 * x.2)

theorem shift_mp (x : ESU) :
    MeasurePreserving (shiftBy x) (volESU.restrict (Ioo (-D) (D) ×ˢ univ)) (cellVol (x.1 - D)) := by
  let s := x.1 - D
  have mp : MeasurePreserving (shiftBy x) volESU volESU :=
    (measurePreserving_add_left volume x.1).prod (S3.area_mp_mul_right x.2)
  have eq : shiftBy x ⁻¹' (Ioc s (s + Period.len) ×ˢ univ) = Ioc (-D) (D) ×ˢ univ := by
    ext y
    simp only [mem_preimage, mem_prod, mem_Ioc, mem_univ, and_true, shiftBy, s]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [volESU, ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.prod_restrict, ← eq]
  exact mp.restrict_preimage (measurableSet_Ioc.prod MeasurableSet.univ)

variable [BaseAPI]

theorem change_pos {f : d.M → E} {e} (hp : d.Per f) (h : HasInt d.waves.μ f e) (x : d.M) :
    HasInt volume (fun v => d.density v • f (d.step v x)) e := by
  cases d with
  | space =>
    refine change_of S3.change_exp (h.mp (S3.area_mp_mul_right x)) ?_
    intro a
    simp only [Page.density, Page.spatialDensity, indicator_apply, mem_ofPred_eq, Page.step]
    split <;> simp
  | cyl =>
    change Per f at hp
    have ht (t : ℝ) : HasInt (cellVol t) f e :=
      ⟨memLp_one_iff_integrable.mp (hp.memLp_cell (memLp_one_iff_integrable.mpr h.1) t),
        (hp.integral_cell h.1 t).trans h.2⟩
    refine change_of (ESU.change_exp.cut (measurableSet_Ioo.prod MeasurableSet.univ))
      ((ht _).mp (shift_mp x)) ?_
    intro a
    classical
    simp only [Page.density, Page.spatialDensity, indicator_apply, mem_inter_iff, mem_preimage,
      mem_prod, mem_ofPred_eq, mem_Ioo, mem_univ, and_true, shiftBy, ESU.exp, ← abs_lt, Page.step]
    by_cases r : rad (space a) < Real.pi <;> by_cases t : |a 0| < D <;> simp [r,t]

omit [Period] [BaseAPI] in
theorem scale {g : d.Vec → E} {e} (h : HasInt volume g e) (hp : 0 < p) :
    HasInt volume (fun z => (p ^ d.dim)⁻¹ • g (-p⁻¹ • z)) e := by
  refine ⟨(h.1.comp_smul (neg_ne_zero.mpr (inv_ne_zero hp.ne'))).smul _, ?_⟩
  have hd : Module.finrank ℝ d.Vec = d.dim :=
    (Module.finrank_fintype_fun_eq_card _).trans (Fintype.card_fin _)
  rw [integral_smul, Measure.integral_comp_smul, hd, h.2, abs_inv, abs_pow, abs_neg, abs_inv,
    abs_of_pos hp, inv_pow, inv_inv, inv_smul_smul₀ (pow_ne_zero _ hp.ne')]

theorem rep (h : RegularKernel d X) {u f} (hu : d.Rep u f) (hp : 0 < p) (x) :
    HasInt volume (fun z => stepKernel d p X x z *ᵥ f (d.step (-(p⁻¹ • z)) x))
      (d.waves.fn (X u) x) := by
  have hper : d.Per (fun y => kernel d X x y *ᵥ f y) := by
    refine (per_wrap _).mpr (fun _ _ e => ?_)
    rw [(reg_good h).right x _ _ e, (per_wrap _).mp (rep_per hu) _ _ e]
  rw [eval_fn h hu]
  simpa only [act, neg_smul, smul_smul, stepKernel, Matrix.smul_mulVec, div_eq_inv_mul] using
    (scale (change_pos hper ⟨((reg_good h).acts (rep_int hu)).2 x, rfl⟩ x) hp)

/-- Take Fourier coefficients through an integral representation; joint integrability
allows Fubini. -/
theorem coeff_integrate {α : Type} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {f : d.M → Arr I} {g : α → d.M → Arr I} {u} {v : α → d.Field I}
    (h : d.Rep u f) (hg : ∀ z, d.Rep (v z) (g z))
    (hi : Integrable (Function.uncurry g) (ν.prod d.waves.μ))
    (he : ∀ x, HasInt ν (g · x) (f x)) (q) :
    HasInt ν (fun z => v z q) (u q) := by
  obtain ⟨hc, C, _, hb⟩ := Cell.mode_ok q.1
  let a x := conj (d.waves.mode q.1 x)
  let r z x := a x * g z x q.2
  have hr : Integrable (Function.uncurry r) (ν.prod d.waves.μ) := by
    let L : Arr I →L[ℝ] ℂ := ContinuousLinearMap.proj q.2
    exact (L.integrable_comp hi).bdd_mul
      ((hc.star.measurable.comp measurable_snd).aestronglyMeasurable)
      (.of_forall fun t => le_trans (norm_star _).le (hb t.2))
  have eq z : v z q = ∫ x, r z x ∂d.waves.μ :=
    (congrFun (rep_coeff_eq (hg z)) q).symm.trans (cf_apply (rep_int (hg z)) q)
  simp_rw [eq]
  refine ⟨hr.integral_prod_left, ?_⟩
  rw [integral_integral_swap hr, ← rep_coeff_eq h, cf_apply (rep_int h)]
  simp_rw [r, a, integral_const_mul, ← eval_int (he _).1, (he _).2]

local notation "S" => Page.space
variable {T : SOp I J}

theorem joint (h : RegularKernel S T) {f : S3 → Arr I} (hf : Integrable f area3) (hp : 0 < p) :
    Integrable (fun w => stepKernel S p T w.2 w.1 *ᵥ f ((S).step (-(p⁻¹ • w.1)) w.2))
      (volume.prod area3) := by
  let g z := (S).step (-(p⁻¹ • z))
  have gc : Continuous (Function.uncurry g) := step_cont continuous_snd continuous_fst
  have mp := (MeasurePreserving.id volume).skew_product gc.measurable
    (.of_forall fun _ => (S3.area_mp_mul_left _).map_eq)
  let r z := (S).density (-(p⁻¹ • z)) / p ^ (S).dim
  have ri : Integrable r := by
    simpa only [r, neg_smul, smul_eq_mul, mul_one, div_eq_inv_mul] using
      (scale (change_pos (d := S) trivial ⟨integrable_const (μ := area3) (1 : ℝ), rfl⟩ (1 : S3)) hp).1
  let a (w : V 3 × S3) := r w.1 • f (g w.1 w.2)
  have ai : Integrable a (volume.prod area3) :=
    (mp.integrable_comp (ri.smul_prod hf).1).mpr (ri.smul_prod hf)
  obtain ⟨C, _, hb⟩ := (reg_good h).bound
  simp only [stepKernel, Matrix.smul_mulVec, ← Matrix.mulVec_smul]
  refine ((ai.norm.const_mul C).const_mul (Fintype.card I : ℝ)).mono'
    (meas_mv (h.cont.comp (continuous_snd.prodMk gc)).aestronglyMeasurable ai.1)
    (.of_forall fun w => (norm_mv ..).trans ?_)
  gcongr
  exact hb _ _

theorem apply_int [TranslateAPI] (h : RegularKernel S T) {v : SField I}
    (hv : Fits 1 v) (hp : 0 < p) (q) :
    HasInt volume (fun z => smatrixOp (stepKernel S p T · z)
      (leftShift (S3.exp (-(p⁻¹ • z))) v) q) (T v q) := by
  have hf := rep_to_fn (d := S) hv
  refine coeff_integrate (g := fun z x =>
      stepKernel S p T x z *ᵥ (S).waves.fn v ((S).step (-(p⁻¹ • z)) x))
    (reg_rep h hf) (fun z => ?_)
    (joint h (rep_int hf) hp) (fun x => ?_) q
  · exact SRep.mat (SRep.left_shift hf _) (mem (cont h p z) _)
  · rw [← eval_fn h hf]; exact rep h hf hp x

end Step

theorem step [BaseAPI] [TranslateAPI] : KernelAPI.Step where
  stepKernel_measurable := Step.meas
  stepKernel_continuous := Step.cont
  stepKernel_continuous_space := Step.spatial
  stepKernel_per _ := Step.per _
  step_rep h hu hp x := (Step.rep h hu hp x).2.symm
  integrable_step_rep h hu hp x := (Step.rep h hu hp x).1
  step_apply h _ hv hp q := (Step.apply_int h hv hp q).2.symm
  integrable_step_apply h _ hv hp q := (Step.apply_int h hv hp q).1

theorem buildKernel [BaseAPI] [TranslateAPI] [LocalGeoAPI] [LocalSobAPI] : KernelAPI :=
  ⟨regular, step, cell, decay⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.KernelBuild.buildKernel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.KernelBuild
