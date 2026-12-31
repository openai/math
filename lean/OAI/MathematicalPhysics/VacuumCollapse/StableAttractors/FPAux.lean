module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Fixed point theorems

We first prove a smooth finite-dimensional Brouwer fixed point theorem.
The key step is extending a change-of-variables integral identity by polynomial
interpolation in a homotopy parameter.

Then we use it to find a point in a convex set in the convex hull of values
at active indices of a finite open cover. We give Schauder and Kakutani
theorems via this principle.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FPAux

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

section Brouwer
open Set Filter MeasureTheory Metric
open scoped Topology NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem lipschitz_indicator {K : ℝ≥0} {D : H → H} {R : ℝ}
    (h : LipschitzOnWith K D (closedBall 0 R)) (hz : ∀ x, ‖x‖ = R → D x = 0) :
    LipschitzWith K ((closedBall 0 R).indicator D) := by
  have step {x y : H} (hx : x ∈ closedBall 0 R) (hy : y ∉ closedBall 0 R) :
      dist (D x) 0 ≤ K * dist x y := by
    obtain ⟨z, hz', hzr⟩ := (convex_closedBall x (dist x y)).isPreconnected.intermediate_value
      (mem_closedBall_self dist_nonneg)
      (mem_closedBall.mpr (dist_comm y x).le) continuous_norm.continuousOn
      (show R ∈ Icc ‖x‖ ‖y‖ from ⟨mem_closedBall_zero_iff.mp hx,
        (lt_of_not_ge (hy <| mem_closedBall_zero_iff.mpr ·)).le⟩)
    rw [← hz z hzr]
    exact (h.dist_le_mul x hx z (mem_closedBall_zero_iff.mpr hzr.le)).trans
      (mul_le_mul_of_nonneg_left (by rw [dist_comm x]; exact hz') K.2)
  refine .of_dist_le_mul fun x y => ?_
  by_cases hx : x ∈ closedBall 0 R <;> by_cases hy : y ∈ closedBall 0 R <;>
    simp only [hx, hy, indicator_of_mem, indicator_of_notMem, not_false_eq_true]
  · exact h.dist_le_mul x hx y hy
  · exact step hx hy
  · rw [dist_comm, dist_comm x]; exact step hy hx
  · rw [dist_self]; positivity

section
variable [FiniteDimensional ℝ H] [Nontrivial H] {D : H → H} {R : ℝ}

/-- Small parameters give a bijection: extending by identity outside the ball
we have a Lipschitz-small perturbation of identity. -/
private theorem eventually_bijOn (h : ContDiff ℝ 1 D)
    (hz : ∀ x, ‖x‖ = R → D x = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, BijOn (fun x => x - t • D x) (closedBall 0 R) (closedBall 0 R) := by
  let B : Set H := closedBall 0 R
  let F := B.indicator D
  obtain ⟨K, hK⟩ := h.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  have hF : LipschitzWith K F := lipschitz_indicator hK hz
  filter_upwards [(continuous_nnnorm.mul continuous_const).continuousAt.eventually
    (gt_mem_nhds (by simp : ‖(0 : ℝ)‖₊ * K < 1))] with t ht
  let g := fun x => x - t • F x
  have hg : ApproximatesLinearOn g
      (ContinuousLinearEquiv.refl ℝ H).toContinuousLinearMap univ (‖t‖₊ * K) := by
    intro x _ y _
    change ‖x - t • F x - (y - t • F y) - (x - y)‖ ≤ _
    rw [show x - t • F x - (y - t • F y) - (x - y) = -(t • (F x - F y)) by rw [smul_sub]; abel,
      norm_neg, norm_smul, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.norm_sub_le x y) (norm_nonneg t)
  have e : Function.Bijective g :=
    (hg.toHomeomorph g (.inr (by
      change _ < ‖ContinuousLinearMap.id ℝ H‖₊⁻¹
      rwa [ContinuousLinearMap.nnnorm_id, inv_one]))).bijective
  have gc : BijOn g Bᶜ Bᶜ := (bijOn_id _).congr fun x hx => by
    simp [g, F, indicator_of_notMem (show x ∉ B from hx)]
  have gb := gc.compl e
  rw [compl_compl] at gb
  exact gb.congr fun x hx => by simp [g, F, indicator_of_mem hx]

variable [MeasurableSpace H] [BorelSpace H]

private theorem eventually_integral_det (h : ContDiff ℝ 1 D)
    (hz : ∀ x, ‖x‖ = R → D x = 0) :
    ∀ᶠ t : ℝ in 𝓝 0,
      ∫ x in closedBall (0 : H) R, (1 - t • fderiv ℝ D x).det =
      ∫ _ in closedBall (0 : H) R, (1 : ℝ) := by
  let J := fun t : ℝ => fun x => 1 - t • fderiv ℝ D x
  let B : Set H := closedBall 0 R
  have jc : Continuous fun p : ℝ × H => (J p.1 p.2).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.sub (continuous_fst.smul
      ((h.continuous_fderiv one_ne_zero).comp continuous_snd)))
  have jp : ∀ᶠ t in 𝓝 0, ∀ x ∈ B, 0 < (J t x).det := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x _ => ?_
    exact (isOpen_lt continuous_const jc).mem_nhds (by simp [J, ContinuousLinearMap.det])
  filter_upwards [jp, eventually_bijOn h hz] with t ht he
  have hd (x : H) (_ : x ∈ B) :
      HasFDerivWithinAt (fun x => x - t • D x) (J t x) B x :=
    ((hasFDerivAt_id x).sub
      ((h.differentiable one_ne_zero x).hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_closedBall hd he.injOn (fun _ => (1 : ℝ))
  rw [he.image_eq] at e
  rw [e]
  refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
  rw [smul_eq_mul, mul_one, abs_of_pos (ht _ hx)]

open Polynomial

omit [Nontrivial H] in
private theorem integral_expansion (A : H → H →L[ℝ] H) (hA : Continuous A)
    (s : Finset ℕ) (v : ℕ → ℝ) (hv : InjOn v s) (hn : Module.finrank ℝ H < s.card) (R u : ℝ) :
    ∫ x in closedBall (0 : H) R, (u • 1 - A x).det =
      ∑ i ∈ s, (∫ x in closedBall (0 : H) R, (v i • 1 - A x).det) *
        (Lagrange.basis s v i).eval u := by
  have e (x : H) : (u • 1 - A x).det =
      ∑ i ∈ s, (v i • 1 - A x).det * (Lagrange.basis s v i).eval u := by
    let T := (A x).toLinearMap
    have hdeg : T.charpoly.degree < s.card := degree_le_natDegree.trans_lt (by
      rw [LinearMap.charpoly_natDegree]; exact_mod_cast hn)
    have h := congrArg (Polynomial.eval u) (Lagrange.eq_interpolate hv hdeg)
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
      LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one] at h
    exact h
  simp_rw [e]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const]
  intro i _
  exact ((ContinuousLinearMap.continuous_det.comp (continuous_const.sub hA)).mul
    continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)

/-- For small t the change-of-variables formula shows the determinant of
id − tD' integrates to the volume of the ball. By scaling and Lagrange
interpolation of the characteristic polynomial so does the determinant
of id − D'. -/
private theorem integral_det (h : ContDiff ℝ 1 D) (hz : ∀ x, ‖x‖ = R → D x = 0) :
    ∫ x in closedBall (0 : H) R, (1 - fderiv ℝ D x).det =
      ∫ _ in closedBall (0 : H) R, (1 : ℝ) := by
  let B : Set H := closedBall 0 R
  let I (A : H → H →L[ℝ] H) (u : ℝ) := ∫ x in B, (u • 1 - A x).det
  have step (A : H → H →L[ℝ] H) (u : ℝ) (hu : 0 < u) :
      I A u = u ^ Module.finrank ℝ H * ∫ x in B, (1 - u⁻¹ • A x).det := by
    rw [← integral_const_mul]
    unfold I
    refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
    rw [show u • 1 - A x = u • (1 - u⁻¹ • A x) by rw [smul_sub, smul_inv_smul₀ hu.ne']]
    exact LinearMap.det_smul u (1 - u⁻¹ • A x).toLinearMap
  have he : ∀ᶠ u in atTop, I (fderiv ℝ D) u = I (fun _ => 0) u := by
    filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually
      (eventually_integral_det h hz)] with u hu hi
    rw [step _ u hu, step (fun _ => 0) u hu, hi]
    simp [B, ContinuousLinearMap.det]
  obtain ⟨a, ha⟩ := eventually_atTop.1 he
  let s := Finset.range (Module.finrank ℝ H + 1)
  let v (i : ℕ) := a + i
  have hv : InjOn v s := by intro i _ j _; simp [v]
  have eq : I (fderiv ℝ D) 1 = I (fun _ => 0) 1 := by
    have ns : Module.finrank ℝ H < s.card := by simp [s]
    unfold I
    rw [integral_expansion _ (h.continuous_fderiv one_ne_zero) s v hv ns,
      integral_expansion _ continuous_const s v hv ns]
    refine Finset.sum_congr rfl fun i _ => congrArg (· * _) (ha (v i) (by simp [v]))
  simpa [I, ContinuousLinearMap.det] using eq

end
variable [FiniteDimensional ℝ H]

private theorem no_retraction [Nontrivial H] {g : H → H} (hg : ContDiff ℝ 1 g)
    {R : ℝ} (hr : 0 < R) (hn : ∀ x, ‖g x‖ = R) (hid : ∀ x, ‖x‖ = R → g x = x) : False := by
  borelize H
  have e := integral_det (D := id - g) (contDiff_id.sub hg)
    (fun x hx => sub_eq_zero.mpr (hid x hx).symm)
  have dz (x : H) : (1 - fderiv ℝ (id - g) x).det = 0 := by
    have hd := ((hg.differentiable one_ne_zero) x).hasFDerivAt
    rw [((hasFDerivAt_id x).sub hd).fderiv, show ContinuousLinearMap.id ℝ H = 1 from rfl,
      sub_sub_cancel]
    by_contra h
    obtain ⟨y, hy⟩ := ((fderiv ℝ g x).toLinearMap.equivOfDetNeZero h).surjective (g x)
    change fderiv ℝ g x y = g x at hy
    have hn' := hd.norm_sq
    simp_rw [hn] at hn'
    have t := DFunLike.congr_fun (hn'.unique (hasFDerivAt_const _ _)) y
    simp [hy, hn, hr.ne'] at t
  have : 0 < volume.real (closedBall (0 : H) R) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 hr).ne' measure_closedBall_lt_top.ne
  exact this.ne (by simpa [dz] using e)

theorem smooth_fixed {f : H → H} (hf : ContDiff ℝ 1 f)
    {r : ℝ} (hr : 0 < r) (hb : ∀ x, ‖f x‖ ≤ r) :
    ∃ x, f x = x := by
  nontriviality H
  by_contra! h
  let R := r + 1
  have hR : 0 < R := add_pos hr one_pos
  let χ : ContDiffBump (0 : H) := ⟨r, R, hr, lt_add_one _⟩
  let y := fun x => x - χ x • f x
  have hy : ContDiff ℝ 1 y := contDiff_id.sub ((χ.contDiff (n := 1)).smul hf)
  have hy0 (x : H) : y x ≠ 0 := by
    intro he
    obtain e := sub_eq_zero.mp he
    have : ‖x‖ ≤ r := by
      rw [e, norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hb _)
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr this), one_smul] at e
    exact h _ e.symm
  have hg : ContDiff ℝ 1 fun x => (R / ‖y x‖) • y x :=
    (contDiff_const.div (hy.norm ℝ hy0) (fun x => norm_ne_zero_iff.mpr (hy0 x))).smul hy
  apply no_retraction hg hR
  · intro x
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hy0 x))]
  · intro x hx
    have hχ : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right, hx])
    simp [y, hχ, hx, hR.ne']

end Brouwer

open Set Filter
open scoped Topology

section Cover
variable {ι : Type*} [Fintype ι]

/-- The finite simplex in coordinates, with the topology inherited from the ambient space. -/
private def simplexWeights (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private theorem compact_simplexWeights (ι : Type*) [Fintype ι] :
    IsCompact (simplexWeights ι) := by
  have h : simplexWeights ι =
      range (fun t ↦ t.weights : Convexity.StdSimplex ℝ ι → ι → ℝ) := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    ext
    simp [simplexWeights]
  rw [h]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

private theorem simplex_cover (V : ι → Set (ι → ℝ)) (ho : ∀ i, IsOpen (V i))
    (hc : ∀ w, ∃ i, w ∈ V i) :
    ∃ w ∈ simplexWeights ι, ∀ i, w i ≠ 0 → w ∈ V i := by
  choose p hp hd hb using fun i => (ho i).exists_contDiff_support_eq (n := 1)
  have hp0 i w : 0 ≤ p i w := (hb i (mem_range_self _)).1
  let s w := ∑ i, p i w
  have hs w : 0 < s w := by
    obtain ⟨i, hi⟩ := hc w
    rw [← hp] at hi
    exact Finset.sum_pos' (fun j _ => hp0 j w) ⟨i, Finset.mem_univ _, lt_of_le_of_ne
      (hp0 i w) (Ne.symm hi)⟩
  let f w i := p i w / s w
  have sd : ContDiff ℝ 1 s := ContDiff.sum (fun i _ => hd i)
  have fd : ContDiff ℝ 1 f := contDiff_pi.mpr fun i =>
    (hd i).div sd fun w => (hs w).ne'
  have fm w : f w ∈ simplexWeights ι :=
    ⟨fun i => div_nonneg (hp0 i w) (hs w).le, by
      unfold f; rw [← Finset.sum_div]; exact div_self (hs w).ne'⟩
  let e := EuclideanSpace.equiv ι ℝ
  obtain ⟨C, hC⟩ := (compact_simplexWeights ι).exists_bound_of_continuousOn
    e.symm.continuous.continuousOn
  obtain ⟨x, hx⟩ := smooth_fixed (e.symm.contDiff.comp (fd.comp e.contDiff))
    (lt_of_lt_of_le one_pos (le_max_right C 1)) (fun x => (hC _ (fm _)).trans (le_max_left _ _))
  have hx' : f (e x) = e x := by simpa using congrArg e hx
  refine ⟨f (e x), fm _, fun i hi => ?_⟩
  rw [hx', ← hp]
  change p i (e x) ≠ 0
  exact fun h => hi (by simp [f, h])

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {s : Set E}

/-- Some point belongs to the convex hull of values at active indices
of a finite open cover. -/
private theorem convex_cover (hne : s.Nonempty) (hv : Convex ℝ s)
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x ∈ s, ∃ i, x ∈ U i)
    (y : ι → E) (hy : ∀ i, y i ∈ s) :
    ∃ x ∈ s, ∀ t : Set E, Convex ℝ t → (∀ i, x ∈ U i → y i ∈ t) → x ∈ t := by
  classical
  let b (w : ι → ℝ) := ∑ i, w i • y i
  have cb : Continuous b := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).smul continuous_const
  have bm : MapsTo b (simplexWeights ι) s := fun w hw =>
    hv.sum_mem (fun i _ => hw.1 i) hw.2 (fun i _ => hy i)
  let V i := b ⁻¹' U i ∪ (simplexWeights ι)ᶜ
  have cV w : ∃ i, w ∈ V i := by
    by_cases hw : w ∈ simplexWeights ι
    · obtain ⟨i, hi⟩ := hc _ (bm hw); exact ⟨i, .inl hi⟩
    obtain ⟨i, -⟩ := hc _ hne.some_mem
    exact ⟨i, .inr hw⟩
  obtain ⟨w, hw, hs⟩ := simplex_cover V
    (fun i => ((ho i).preimage cb).union ((compact_simplexWeights ι).isClosed).isOpen_compl) cV
  refine ⟨b w, bm hw, fun t ht h => ?_⟩
  let z := Finset.univ.filter (fun i => w i ≠ 0)
  have wz : ∑ i ∈ z, w i = 1 := (Finset.sum_filter_ne_zero _).trans hw.2
  have bz : ∑ i ∈ z, w i • y i = b w :=
    Finset.sum_subset (Finset.filter_subset ..) (by
      intro i _ hi
      have : w i = 0 := not_not.mp (fun h => hi (by simp [z, h]))
      rw [this, zero_smul])
  rw [← bz]
  exact ht.sum_mem (fun i _ => hw.1 i) wz fun i hi =>
    h i ((hs i (Finset.mem_filter.mp hi).2).resolve_right (not_not.mpr hw))

variable [LocallyConvexSpace ℝ E]

theorem kakutani_aux {F : E → Set E}
    (hne : s.Nonempty) (hc : IsCompact s) (hcv : Convex ℝ s)
    (hF : ∀ x ∈ s, (F x).Nonempty ∧ F x ⊆ s ∧ Convex ℝ (F x))
    (hgraph : IsClosed {p : E × E | p.1 ∈ s ∧ p.2 ∈ F p.1}) :
    ∃ x ∈ s, x ∈ F x := by
  classical
  by_contra! h
  -- Near each x, one convex set excludes the point and contains
  -- the whole value of the correspondence.
  have step (x : s) : ∃ T, Convex ℝ T ∧
      ∀ᶠ z in 𝓝 x.val, z ∉ T ∧ (z ∈ s → F z ⊆ T) := by
    have cl : IsClosed (F x) := by
      simpa [preimage, x.property] using hgraph.preimage
        ((continuous_const (y := x.val)).prodMk continuous_id)
    obtain ⟨f, r, hx, hfx⟩ := geometric_hahn_banach_point_closed
      (hF _ x.property).2.2 cl (h _ x.property)
    have upper : ∀ᶠ z in 𝓝 x.val, ∀ y ∈ s, (z ∈ s ∧ y ∈ F z) → r < f y := by
      refine hc.eventually_forall_of_forall_eventually fun y _ => ?_
      simp only [imp_iff_not_or]
      exact (hgraph.isOpen_compl.union
        (isOpen_lt continuous_const (f.continuous.comp continuous_snd))).mem_nhds
          (imp_iff_not_or.mp (fun hp => hfx _ hp.2))
    refine ⟨_, convex_halfSpace_gt f.isLinear r, ?_⟩
    filter_upwards [upper, (f.continuous.tendsto _).eventually (eventually_lt_nhds hx)] with z hu hz
    exact ⟨hz.le.not_gt, fun hs y hy => hu y ((hF _ hs).2.1 hy) ⟨hs, hy⟩⟩
  choose T hT hs using step
  -- By Lebesgue's lemma such a convex set works on each V-ball.
  let := IsTopologicalAddGroup.rightUniformSpace E
  obtain ⟨V, ⟨mem, op⟩, hball⟩ :=
    uniformity_hasBasis_open.lebesgue_number_lemma_nhds' hc (fun x hx => hs ⟨x, hx⟩)
  let U (z : s) := {x | z.val ∈ UniformSpace.ball x V}
  have ho z : IsOpen (U z) := op.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨n, hn⟩ := hc.elim_finite_subcover U ho fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, UniformSpace.mem_ball_self x mem⟩
  have cov x (hx : x ∈ s) : ∃ i : n, x ∈ U i := by
    obtain ⟨z, hz, h⟩ := Set.mem_iUnion₂.mp (hn hx)
    exact ⟨⟨z, hz⟩, h⟩
  choose y hy using fun i : n => (hF _ i.val.property).1
  obtain ⟨x, hx, fp⟩ := convex_cover hne hcv (fun i : n => U i) (fun i => ho i) cov y
    (fun i => (hF _ i.val.property).2.1 (hy i))
  obtain ⟨j, hj⟩ := hball x hx
  exact (hj (UniformSpace.mem_ball_self x mem)).1 (fp _ (hT j) fun i hi =>
    (hj hi).2 i.val.property (hy i))

end Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

open Metric in
theorem schauder_aux {f : E → E} (hne : s.Nonempty) (hcl : IsClosed s) (hcv : Convex ℝ s)
    (hmap : MapsTo f s s) (hf : ContinuousOn f s)
    (hc : IsCompact (closure (f '' s))) : ∃ x ∈ s, f x = x := by
  classical
  let K := closure (f '' s)
  have ks : K ⊆ s := closure_minimal hmap.image_subset hcl
  have fk : MapsTo f s K := fun _ hx => subset_closure ⟨_, hx, rfl⟩
  have approx (r : ℝ) (hr : 0 < r) : ∃ x ∈ s, dist (f x) x < r := by
    obtain ⟨n, hn⟩ := hc.elim_finite_subcover (fun i : K => ball i.val r)
      (fun _ => isOpen_ball) fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hr⟩
    let y (i : n) := i.val.val
    let U i := {x | x ∈ s ∧ r ≤ dist (f x) (y i)}ᶜ
    have ho i : IsOpen (U i) := (hcl.isClosed_le continuousOn_const
      ((continuous_id.dist continuous_const).comp_continuousOn hf)).isOpen_compl
    have cov x (hx : x ∈ s) : ∃ i, x ∈ U i := by
      obtain ⟨i, hi, hb⟩ := mem_iUnion₂.mp (hn (fk hx))
      exact ⟨⟨i, hi⟩, fun h => (mem_ball.mp hb).not_ge h.2⟩
    obtain ⟨x, hx, fp⟩ := convex_cover hne hcv U ho cov y (fun i => ks i.val.property)
    have hb := fp _ (convex_ball (f x) r) fun i hi =>
      mem_ball'.mpr (lt_of_not_ge fun h => hi ⟨hx, h⟩)
    exact ⟨x, hx, mem_ball'.mp hb⟩
  obtain ⟨r, -, rp, rl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x hx hd using fun i => approx _ (rp i)
  obtain ⟨a, ha, p, pmono, hp⟩ := hc.tendsto_subseq fun i => fk (hx i)
  have xl : Tendsto (x ∘ p) atTop (𝓝 a) := hp.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (hd _).le) (rl.comp pmono.tendsto_atTop))
  have fl := (hf a (ks ha)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨xl, Eventually.of_forall (fun i => hx (p i))⟩)
  exact ⟨a, ks ha, tendsto_nhds_unique fl hp⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FPAux
