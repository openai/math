module

public import OAI.NumberTheory.Langlands.BlochKato.Canopy.Velocity

/-!
# Gradients for a single phase-space slot

Embed a field of polygons in velocity space just as in SW:B:global
(use tent functions instead of summation by parts).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Canopy

open MeasureTheory Filter Set
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev Slot (μ : Measure Ω) := Lp ℝ 2 μ

variable {μ : Measure Ω} {M : Mesh}

/-- The phase integral for testing the gradient against `v`. -/
def test (F : Ω → Curve M) (v : Velocity (Slot μ)) (w : Ω) : ℝ :=
  ∑ i, (F w).curv i * path v i.val w

structure Gradient (F : Ω → Curve M) (g : Velocity (Slot μ)) : Prop where
  eval (s : ℝ) (hs : 0 ≤ s) : (path g s : Slot μ) =ᵐ[μ] fun w => (F w).eval s
  test_int (v : Velocity (Slot μ)) : Integrable (test F v) μ
  inner_eq (v : Velocity (Slot μ)) : ⟪g, v⟫ = ∫ w, test F v w ∂μ

variable {F : Ω → Curve M}

lemma gradient_exists (hF : MemLp F 2 μ) : ∃ g : Velocity (Slot μ), Gradient F g := by
  -- curvature fields k_i
  have carriers (i : M.Index) : ∃ k : Slot μ, k =ᵐ[μ] fun w => (F w).curv i := by
    let L : Curve M →L[ℝ] ℝ :=
      ((LinearMap.proj i).comp Curve.linearEquiv.toLinearMap).toContinuousLinearMap
    refine ⟨L.compLpL _ _ (hF.toLp _), ?_⟩
    exact (L.coeFn_compLpL _).trans (hF.coeFn_toLp.mono fun _ h => congrArg L h)
  choose k hk using carriers
  let summand (v : Velocity (Slot μ)) (i : M.Index) (w : Ω) :=
    ⟪k i w, path v i.val w⟫
  have hs_int (v i) : Integrable (summand v i) μ :=
    L2.integrable_inner _ _
  have ht (v : Velocity (Slot μ)) :
      (fun w => ∑ i, summand v i w) =ᵐ[μ] test F v := by
    filter_upwards [ae_all_iff.mpr hk] with w hw
    exact Finset.sum_congr rfl fun i _ => by simp only [summand, hw, Real.inner_apply]
  refine ⟨∑ i, step i.val (k i), ?_, ?_, ?_⟩
  · intro s hs
    rw [path_sum]
    refine (Lp.coeFn_finsetSum ..).trans ?_
    have he (i : M.Index) :
        (path (step i.val (k i)) s : Slot μ) =ᵐ[μ] fun w => (F w).curv i * min i.val s := by
      rw [path_step i.pos.le hs]
      refine (Lp.coeFn_smul ..).trans ?_
      filter_upwards [hk i] with w hw
      simp only [Pi.smul_apply, smul_eq_mul, hw]
      exact mul_comm ..
    filter_upwards [ae_all_iff.mpr he] with w hw
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => hw i)
  · intro v
    exact (integrable_finsetSum _ (fun i _ => hs_int v i)).congr (ht v)
  · intro v
    rw [← integral_congr_ae (ht v),
      integral_finsetSum _ (fun i _ => hs_int v i), sum_inner]
    exact Finset.sum_congr rfl (fun i _ => (inner_step v _ _).trans (L2.inner_def ..))

variable {g : Velocity (Slot μ)}

private lemma Gradient.self (h : Gradient F g) : test F g =ᵐ[μ] fun w => ‖F w‖ ^ 2 := by
  filter_upwards [ae_all_iff.mpr (fun i : M.Index => h.eval i.val i.pos.le)] with w hw
  rw [← Curve.pair_self]
  exact Finset.sum_congr rfl fun i _ => by rw [hw]

lemma Gradient.integrable (h : Gradient F g) : Integrable (fun w => ‖F w‖ ^ 2) μ :=
  (h.test_int g).congr h.self

lemma Gradient.norm_sq (h : Gradient F g) :
    ‖g‖ ^ 2 = ∫ w, ‖F w‖ ^ 2 ∂μ :=
  (real_inner_self_eq_norm_sq _).symm.trans ((h.inner_eq g).trans (integral_congr_ae h.self))

lemma Gradient.support (h : Gradient F g) (v : Velocity (Slot μ))
    (hy : ∀ i : M.Index, ∀ᵐ w ∂μ,
      (F w).curv i * (F w).eval i.val ≤ (F w).curv i * path v i.val w) :
    ‖g‖ ^ 2 ≤ ⟪g, v⟫ := by
  rw [h.norm_sq, h.inner_eq]
  refine integral_mono_ae h.integrable (h.test_int v) ?_
  filter_upwards [ae_all_iff.mpr hy] with w hw
  rw [← Curve.pair_self]
  exact Finset.sum_le_sum fun i _ => hw i

/-! ## Cauchy convergence along the mesh net -/

open scoped Topology

abbrev Batch := Finset (Ioi (0 : ℝ))

def mesh (b : Batch) : Mesh where
  rays := b.image Subtype.val
  pos _ hx := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact i.property

lemma mesh_finally {s : ℝ} (hs : 0 < s) :
    ∀ᶠ b in atTop, s ∈ (mesh b).rays := by
  let i : Ioi (0 : ℝ) := ⟨s, hs⟩
  filter_upwards [eventually_ge_atTop ({i} : Batch)] with b hb
  exact Finset.mem_image_of_mem _ (hb (Finset.mem_singleton_self i))

private lemma limit_aux {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (x : Batch → V)
    (h : ∀ i j, i ≤ j → ‖x i‖ ^ 2 ≤ ⟪x i, x j⟫)
    {B : ℝ} (hb : ∀ i, ‖x i‖ ^ 2 ≤ B) :
    ∃ y, Tendsto x atTop (𝓝 y) := by
  let f i := ‖x i‖ ^ 2
  have hbd : BddAbove (range f) := ⟨_, forall_mem_range.mpr hb⟩
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup
    (show (⨆ i, f i) - ε^2 < ⨆ i, f i from sub_lt_self _ (pow_pos hε _))
  refine ⟨i, fun j hj => (sq_lt_sq₀ dist_nonneg hε.le).1 ?_⟩
  rw [dist_comm, dist_eq_norm, norm_sub_sq_real]
  have hj' : ‖x j‖ ^ 2 - ‖x i‖ ^ 2 < ε ^ 2 := by
    change f j - f i < _
    linarith [le_ciSup hbd j]
  linarith [h i j hj]

variable {t : ∀ M, Ω → Curve M}

/-- Strong convergence of the finite gradients. -/
def Tracks (t : ∀ M, Ω → Curve M) (g : Velocity (Slot μ)) : Prop :=
  ∃ x, (∀ b, Gradient (t (mesh b)) (x b)) ∧ Tendsto x atTop (𝓝 g)

lemma tracks {D : Ω → ℝ} (hD : Integrable D μ)
    (hmeas : ∀ M, AEStronglyMeasurable (t M) μ)
    (hb : ∀ M, ∀ᵐ w ∂μ, ‖t M w‖ ^ 2 ≤ D w)
    (support : ∀ M N (i : M.Index), i.val ∈ N.rays → ∀ w,
      (t M w).curv i * (t M w).eval i.val ≤ (t M w).curv i * (t N w).eval i.val) :
    ∃ g : Velocity (Slot μ), Tracks t g := by
  have hF (M) : MemLp (t M) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm (hmeas M)).2
      (hD.mono' ((hmeas M).norm.pow 2) ?_)
    simpa only [Real.norm_eq_abs, abs_sq] using hb M
  choose x hx using (fun b => gradient_exists (hF (mesh b)))
  have hs (a b) (hab : a ≤ b) : ‖x a‖ ^ 2 ≤ ⟪x a, x b⟫ := by
    refine (hx a).support _ (fun i => ?_)
    filter_upwards [(hx b).eval _ i.pos.le] with w hw
    rw [hw]
    exact support _ _ i (Finset.image_subset_image hab i.property) w
  have hd (a) : ‖x a‖ ^ 2 ≤ ∫ w, D w ∂μ := by
    rw [(hx a).norm_sq]
    exact integral_mono_ae (hx a).integrable hD (hb _)
  obtain ⟨g, hg⟩ := limit_aux x hs hd
  exact ⟨g, x, hx, hg⟩

lemma Tracks.cost (h : Tracks t g) :
    (∀ b, Integrable (fun w => ‖t (mesh b) w‖ ^ 2) μ) ∧
    Tendsto (fun a => ∫ w, ‖t (mesh a) w‖ ^ 2 ∂μ) atTop (𝓝 (‖g‖ ^ 2)) := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨fun b => (hx b).integrable,
    (h.norm.pow 2).congr (fun a => (hx a).norm_sq)⟩

end OAI.NumberTheory.Langlands.BlochKato.Canopy
