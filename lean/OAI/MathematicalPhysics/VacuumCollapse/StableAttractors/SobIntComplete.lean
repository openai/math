module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure -- internal
import Mathlib.MeasureTheory.Function.L2Space

-- internal

/-!
# Completeness and lower semicontinuity

On arbitrary domains.

For finite-dimensional fibers, bounded sequences admit a strongly
convergent sequence of tail convex combinations (`memH_convex_limit`).
In place of weak convergence and Mazur's lemma, we give an elementary
argument: after changing to an equivalent Hilbert norm, approximately
minimize squared norm on the convex hull of each tail. By testing against
the midpoint and using the parallelogram law, we see the approximate
minimizers are Cauchy. This is all done in the seminormed space of raw
fields. We still get sharp bounds in the given norm by convexity.

Thus if we already have an a.e. limit, it's a Sobolev field with control
of its Sobolev norm (`memH_fatou`): the tail convex combinations have the
same limit; strong convergence implies a.e. convergence on a subsequence.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t : Set (X d)} {f g f' g' : X d → E} {i : Fin d}
  {n : ℕ} {u : ℕ → X d → E} {r : ℝ} {b : ℕ → ℝ}

lemma MemH.ae_sub [CompleteSpace E] (hf : MemH n f s) (hg : MemH n g s)
    {w : List (Fin d)} (hw : w.length ≤ n) :
    wpds s w (f-g) =ᵐ[volIn s] wpds s w f - wpds s w g := /-impl-/ by
  suffices wpds s w f =ᵐ[volIn s] wpds s w (f-g) + wpds s w g from
    this.mono fun _ hx => (sub_eq_of_eq_add hx).symm
  simpa only [sub_add_cancel] using ((hf.sub hg).jet_add hg).ae hw

lemma wtest_limit {φ} (ht : WTest s φ)
    (hu : ∀ j, MemLp (u j) 2 (volIn s)) (hf : MemLp f 2 (volIn s))
    (h : Tendsto (fun j => lpNorm (u j - f) 2 (volIn s)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, φ x • u j x) atTop (𝓝 (∫ x, φ x • f x)) := /-impl-/ by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm := h.const_mul (lpNorm φ 2 volume)
  rw [mul_zero] at hm
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hm
  rw [← integral_sub (ht.integrable_lp (hu j)) (ht.integrable_lp hf)]
  simpa only [Pi.sub_apply, smul_sub] using ht.bound ((hu j).sub hf)

/-- Weak differentiation is closed on L². -/
lemma IsWpd.limit {v : ℕ → X d → E} (hd : ∀ j, IsWpd s i (u j) (v j))
    (hu : ∀ j, MemLp (u j) 2 (volIn s))
    (hf : MemLp f 2 (volIn s)) (hg : MemLp g 2 (volIn s))
    (h : Tendsto (fun j => lpNorm (u j - f) 2 (volIn s)) atTop (𝓝 0))
    (h' : Tendsto (fun j => lpNorm (v j - g) 2 (volIn s)) atTop (𝓝 0)) :
    IsWpd s i f g := /-impl-/
  .of_wtest hg fun _ ht =>
    tendsto_nhds_unique_of_eventuallyEq (wtest_limit ht (fun j => (hd j).lp) hg h')
      (wtest_limit (ht.pder i) hu hf h).neg (.of_forall fun j => (hd j).test ht)

lemma lp_complete {α G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] [CompleteSpace G] {u : ℕ → α → G}
    (hu : ∀ j, MemLp (u j) 2 μ)
    (hc : ∀ ε > (0 : ℝ), ∃ N, ∀ i ≥ N, ∀ j ≥ N, lpNorm (u i - u j) 2 μ < ε) :
    ∃ f, MemLp f 2 μ ∧ Tendsto (fun j => lpNorm (u j - f) 2 μ) atTop (𝓝 0) := /-impl-/ by
  have h : CauchySeq (fun j => (hu j).toLp _) := by
    rw [Metric.cauchySeq_iff]
    simpa only [dist_eq_norm, ← MemLp.toLp_sub, norm_toLp] using hc
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨f, Lp.memLp f, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf
  refine hf.congr (fun j => ?_)
  rw [norm_Lp]
  exact mae_lp ((Lp.coeFn_sub _ _).trans ((hu j).coeFn_toLp.sub .rfl))

lemma memH_complete [CompleteSpace E] (hu : ∀ j, MemH n (u j) s)
    (hc : ∀ ε > (0 : ℝ), ∃ N, ∀ i ≥ N, ∀ j ≥ N, hNorm n (u i - u j) s < ε) :
    ∃ f, MemH n f s ∧ Tendsto (fun j => hNorm n (u j - f) s) atTop (𝓝 0) := /-impl-/ by
  classical
  have hex (w : List (Fin d)) (hw : w.length ≤ n) :
      ∃ g, MemLp g 2 (volIn s) ∧ Tendsto (fun j =>
        lpNorm (wpds s w (u j) - g) 2 (volIn s)) atTop (𝓝 0) := by
    refine lp_complete (fun j => (hu j).lp_wpds hw) fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [← mae_lp ((hu i).ae_sub (hu j) hw)]
    exact (lpNorm_wpds_le _ _ hw).trans_lt (hN i hi j hj)
  choose! g hg hgt using hex
  have hj : WJet n s (g []) g :=
    ⟨.rfl, hg [] (by simp), fun w hw i =>
      .limit (fun j => (hu j).deriv w hw i) (fun j => (hu j).lp_wpds hw.le)
        (hg w hw.le) (hg (i::w) hw) (hgt w hw.le) (hgt (i::w) hw)⟩
  refine ⟨_, hj.mem, ?_⟩
  have ht' (w) (hw : w.length ≤ n) := (hgt w hw).congr fun j =>
    mae_lp (((hu j).ae_sub hj.mem hw).trans
      (EventuallyEq.rfl.sub (hj.ae hw))).symm
  simpa [hNorm] using (tendsto_finsetSum _ (fun w hw =>
    (ht' w (mem_hWords.mp hw)).pow 2)).sqrt

instance [CompleteSpace E] : (memHSpace n s E).Complete :=
  ⟨fun hu hc => memH_complete hu hc⟩

lemma lpNorm_subseq_ae {α G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] {u : ℕ → α → G} {f : α → G}
    (hu : ∀ j, MemLp (u j) 2 μ) (hf : MemLp f 2 μ)
    (ht : Tendsto (fun j => lpNorm (u j - f) 2 μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun j => u (φ j) x) atTop (𝓝 (f x)) := /-impl-/ by
  refine (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    ?_).exists_seq_tendsto_ae
  have := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at this
  exact this.congr fun j => ofReal_lpNorm ((hu j).sub hf)

lemma hNorm_subseq_ae (hu : ∀ j, MemH n (u j) s) (hf : MemH n f s)
    (ht : Tendsto (fun j => hNorm n (u j - f) s) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂volIn s, Tendsto (fun j => u (φ j) x) atTop (𝓝 (f x)) := /-impl-/
  lpNorm_subseq_ae (fun j => (hu j).lp) hf.lp
    (squeeze_zero (fun _ => lpNorm_nonneg) (fun _ => lpNorm_le_hNorm ..) ht)

lemma memH_convex [CompleteSpace E] (n : ℕ) (s : Set (X d)) (r : ℝ) :
    Convex ℝ {f : X d → E | MemH n f s ∧ hNorm n f s ≤ r} := /-impl-/ by
  rintro f ⟨hf, hbf⟩ g ⟨hg, hbg⟩ a b ha hb hab
  refine ⟨(hf.smul a).add (hg.smul b), ((hf.smul a).norm_add_le (hg.smul b)).trans ?_⟩
  rw [hf.norm_smul, hg.norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hbf ha)
    (mul_le_mul_of_nonneg_left hbg hb)).trans_eq (by rw [← add_mul, hab, one_mul])

-- begin internal

private lemma h_parallelogram {G : Type} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {f g : X d → G} (hf : MemH n f s) (hg : MemH n g s) :
    hNorm n (f+g) s ^ 2 + hNorm n (f-g) s ^ 2 =
    2 * (hNorm n f s ^ 2 + hNorm n g s ^ 2) := by
  simp only [hNorm_sq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mem_hWords] at hw
  rw [mae_lp ((hf.jet_add hg).ae hw), mae_lp (hf.ae_sub hg hw)]
  simpa only [← MemLp.toLp_add, ← MemLp.toLp_sub, norm_toLp] using
    parallelogram_law_with_norm ℝ ((hf.lp_wpds hw).toLp _) ((hg.lp_wpds hw).toLp _)

private lemma tail_transfer {A : Type} [AddCommGroup A] [Module ℝ A]
    {u v : ℕ → A} (hv : ∀ j, v j ∈ convexHull ℝ (u '' Ici j))
    {S : Set A} (hc : Convex ℝ S)
    (h : ∀ᶠ j in atTop, u j ∈ S) : ∀ᶠ j in atTop, v j ∈ S := by
  filter_upwards [eventually_forall_ge_atTop.mpr h] with j hj
  exact convexHull_min (image_subset_iff.mpr (fun i hi => hj i hi)) hc (hv j)

/-- The midpoint inequality forces a Cauchy sequence for near minimizers in nested sets. -/
private lemma near_minimizers {A : Type} (q : A → ℝ)
    {G : Type} [PseudoMetricSpace G] (L : A → G)
    (hq : ∀ x, 0 ≤ q x) {K : ℕ → Set A} (hK : Antitone K)
    {B : ℝ} (hb : ∀ j, ∃ x ∈ K j, q x ≤ B)
    (hm : ∀ j x y, x ∈ K j → y ∈ K j →
      ∃ z ∈ K j, dist (L x) (L y) ^ 2 ≤ 2 * (q x + q y) - 4 * q z) :
    ∃ v : ℕ → A, (∀ j, v j ∈ K j) ∧ CauchySeq (L ∘ v) := by
  let S := {b | ∀ j, ∃ x ∈ K j, q x ≤ b}
  have hs : BddBelow S := by
    refine ⟨0, fun b h => ?_⟩
    obtain ⟨x, -, hx⟩ := h 0
    exact (hq x).trans hx
  obtain ⟨c, hc, ht, h⟩ := exists_seq_tendsto_sInf (show S.Nonempty from ⟨B, hb⟩) hs
  choose v hv hqv using fun j => h j j
  refine ⟨v, hv, Metric.cauchySeq_iff'.mpr fun ε hε => ?_⟩
  by_contra! sep
  -- For each N, improve the energy threshold c(N) by a uniform amount.
  have step (N : ℕ) : sInf S ≤ c N - ε^2/4 := by
    refine csInf_le hs fun j => ?_
    obtain ⟨i, hi, hd⟩ := sep (max j N)
    obtain ⟨z, hz, hz'⟩ := hm (max j N) _ _ (hK hi (hv i)) (hv _)
    refine ⟨z, hK (le_max_left ..) hz, ?_⟩
    have hd' := (pow_le_pow_left₀ hε.le hd 2).trans hz'
    linarith only [hd', hqv i, hqv (max j N), hc hi, hc (le_max_right j N)]
  exact not_le.mpr (sub_lt_self (sInf S) (show 0 < ε^2/4 by positivity))
    (ge_of_tendsto' (ht.sub_const _) step)

/-- Convex extraction for a retract of a (semi-)Hilbert space. -/
private lemma convex_limit {A G : Type} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : A →L[ℝ] G) (R : G →L[ℝ] A) (hR : Function.LeftInverse R L)
    (hp : ∀ x y : G, ‖x+y‖^2 + ‖x-y‖^2 = 2 * (‖x‖^2 + ‖y‖^2))
    (u : ℕ → A) (hb : ∀ j, ‖u j‖ ≤ b j) (ht : Tendsto b atTop (𝓝 r)) :
    ∃ f, ‖f‖ ≤ r ∧ ∃ v : ℕ → A, (∀ j, v j ∈ convexHull ℝ (u '' Ici j)) ∧
      Tendsto v atTop (𝓝 f) := by
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  let K j := convexHull ℝ (u '' Ici j)
  have hK : Antitone K := fun _ _ h =>
    convexHull_mono (image_mono (Ici_subset_Ici.mpr h))
  have hbq (j) : ∃ x ∈ K j, ‖L x‖^2 ≤ (‖L‖ * M)^2 :=
    ⟨u j, subset_convexHull _ _ ⟨j, mem_Ici.mpr le_rfl, rfl⟩, pow_le_pow_left₀ (norm_nonneg _)
      (L.le_of_opNorm_le_of_le le_rfl ((hb j).trans (hM (mem_range_self j)))) 2⟩
  obtain ⟨v, hv, hc⟩ := near_minimizers (fun x => ‖L x‖^2) L (fun _ => sq_nonneg _) hK hbq
    (fun j x y hx hy => by
      refine ⟨_, (convex_convexHull ℝ _).midpoint_mem hx hy, ?_⟩
      rw [dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv, map_smul, map_add,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), ← hp]
      exact le_of_eq (by ring))
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc
  have lim : Tendsto v atTop (𝓝 (R f)) :=
    ((R.continuous.tendsto f).comp hf).congr (fun j => hR (v j))
  refine ⟨R f, le_of_forall_gt_imp_ge_of_dense (fun r' hr => ?_), v, hv, lim⟩
  rw [← mem_closedBall_zero_iff]
  refine Metric.isClosed_closedBall.mem_of_tendsto lim (tail_transfer hv (convex_closedBall _ _) ?_)
  exact (ht.eventually (ge_mem_nhds hr)).mono fun j hj =>
    mem_closedBall_zero_iff.mpr ((hb j).trans hj)

private def post [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F) :
    (memHSpace n s E).El →L[ℝ] (memHSpace n s F).El :=
  LinearMap.mkContinuous {
    toFun x := ⟨_, MemH.clm x.has L⟩
    map_add' _ _ := RawSpace.injective _ <| funext fun _ => map_add L _ _
    map_smul' _ _ := RawSpace.injective _ <| funext fun _ => map_smul L _ _ }
    ‖L‖ (fun x => MemH.norm_clm x.has L)

-- end internal

variable [FiniteDimensional ℝ E]

lemma memH_convex_limit (hu : ∀ j, MemH n (u j) s)
    (hb : ∀ j, hNorm n (u j) s ≤ b j) (ht : Tendsto b atTop (𝓝 r)) :
    ∃ f, MemH n f s ∧ hNorm n f s ≤ r ∧
      ∃ v : ℕ → X d → E, (∀ j, v j ∈ convexHull ℝ (u '' Ici j) ∧ MemH n (v j) s) ∧
        Tendsto (fun j => hNorm n (v j - f) s) atTop (𝓝 0) := /-impl-/ by
  -- Use an equivalent Hilbert norm on the fiber.
  obtain ⟨G, _, _, _, ⟨e⟩⟩ : ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G)
      (_ : CompleteSpace G), Nonempty (E ≃L[ℝ] G) :=
    ⟨EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), inferInstance, inferInstance, inferInstance,
      ⟨.ofFinrankEq (by simp)⟩⟩
  let S := memHSpace n s E
  let U (j : ℕ) : S.El := ⟨_, hu j⟩
  obtain ⟨f, hf, v, hv, ht⟩ := convex_limit (post e.toContinuousLinearMap)
    (post e.symm.toContinuousLinearMap)
    (fun x => RawSpace.injective _ <| funext fun y => e.symm_apply_apply (x.val y))
    (fun x y => h_parallelogram x.has y.has) U hb ht
  refine ⟨_, f.has, hf, _, fun j => ⟨?_, (v j).has⟩, (S.tendsto_iff ..).mp ht⟩
  change _ ∈ convexHull ℝ ((S.valLinear ∘ U) '' Ici j)
  rw [image_comp, ← LinearMap.image_convexHull]
  exact ⟨_, hv j, rfl⟩

omit [FiniteDimensional ℝ E] in
lemma tendsto_eval_convex {v : ℕ → X d → E} {x : X d} {a : E}
    (hu : Tendsto (fun j => u j x) atTop (𝓝 a))
    (hv : ∀ j, v j ∈ convexHull ℝ (u '' Ici j)) :
    Tendsto (fun j => v j x) atTop (𝓝 a) := /-impl-/ by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : Convex ℝ {f : X d → E | f x ∈ Metric.ball a ε} :=
    fun _ hf _ hg _ _ ha hb hab => convex_ball a ε hf hg ha hb hab
  exact tail_transfer hv hc (Metric.tendsto_nhds.mp hu ε hε)

lemma memH_fatou (hu : ∀ j, MemH n (u j) s)
    (hb : ∀ j, hNorm n (u j) s ≤ b j) (ht : Tendsto b atTop (𝓝 r))
    (hf : ∀ᵐ x ∂volIn s, Tendsto (fun j => u j x) atTop (𝓝 (f x))) :
    MemH n f s ∧ hNorm n f s ≤ r := /-impl-/ by
  obtain ⟨g, hg, hb', v, hv, hvt⟩ := memH_convex_limit hu hb ht
  obtain ⟨φ, hφ, hφt⟩ := hNorm_subseq_ae (fun j => (hv j).2) hg hvt
  have he : g =ᵐ[volIn s] f := by
    filter_upwards [hφt, hf] with x hx hx'
    exact tendsto_nhds_unique hx ((tendsto_eval_convex hx' (fun j => (hv j).1)).comp hφ.tendsto_atTop)
  exact ⟨hg.congr he, (hg.norm_congr he).ge.trans hb'⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
