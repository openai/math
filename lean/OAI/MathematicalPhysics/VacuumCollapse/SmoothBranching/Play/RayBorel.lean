module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Jet realization along a hyperplane

Parametric Borel construction respecting any pointwise linear covariance
of the coefficients in parameter space.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section Series

variable [CompleteSpace E]

private lemma smooth_series {f : ℕ → X → E} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ (n : ℕ) (r : ℝ), ∃ u : ℕ → ℝ, Summable u ∧
      ∀ i x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ u i) :
    ∃ g : X → E, ContDiff ℝ ∞ g ∧ (∀ x, HasSum (fun i ↦ f i x) (g x)) ∧
      ∀ n x, HasSum (fun i ↦ iteratedFDeriv ℝ n (f i) x) (iteratedFDeriv ℝ n g x) := by
  let F n x := ∑' i, iteratedFDeriv ℝ n (f i) x
  have S n x : HasSum (fun i ↦ iteratedFDeriv ℝ n (f i) x) (F n x) := by
    obtain ⟨_, h, b⟩ := hb n ‖x‖
    exact (Summable.of_norm_bounded h fun i ↦ b i x le_rfl).hasSum
  let L n := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => X) E
  have D n x : HasFDerivAt (F n)
      (L n (F (n+1) x)) x := by
    obtain ⟨_, h, b⟩ := hb (n+1) (‖x‖+1)
    have hx : x ∈ Metric.ball 0 (‖x‖+1) := by simp
    rw [← ((S (n+1) x).map (L n) (L n).continuous).tsum_eq]
    refine hasFDerivAt_tsum_of_isPreconnected (f' := fun i y ↦ L n (iteratedFDeriv ℝ (n+1) (f i) y))
      h Metric.isOpen_ball
      (convex_ball _ _).isPreconnected ?_ ?_ hx (S n x).summable hx
    · intro i y _
      have hd := congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (f := f i) (n := n)) y
      rw [show L n _ = _ from hd.symm]
      exact ((hf i).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n) y).hasFDerivAt
    · intro i y hy
      rw [(L n).norm_map]
      exact b i y (le_of_lt (by simpa using hy))
  let L0 := continuousMultilinearCurryFin0 ℝ X E
  let g x := L0 (F 0 x)
  have eg n : iteratedFDeriv ℝ n g = F n := by
    induction n with
    | zero =>
      funext x
      rw [iteratedFDeriv_zero_eq_comp]
      exact L0.symm_apply_apply _
    | succ n ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      funext x
      rw [Function.comp_apply, (D n x).fderiv]
      exact (L n).symm_apply_apply _
  refine ⟨g, ?_, fun x ↦ ?_, fun n x ↦ eg n ▸ S n x⟩
  · have d n : Differentiable ℝ (iteratedFDeriv ℝ n g) := by
      rw [eg]
      exact fun x ↦ (D n x).differentiableAt
    exact contDiff_iff_continuous_differentiable.mpr ⟨fun n _ ↦ (d n).continuous, fun n _ ↦ d n⟩
  · exact (S 0 x).map L0 L0.continuous

private lemma leI (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (ENat.natCast_lt_top n).le

private lemma smooth_geom_series [ProperSpace X] {f : ℕ → X → E}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ i n : ℕ, n < i → ∀ x, ‖x‖ ≤ i → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ (1/2 : ℝ)^i) :
    ∃ g : X → E, ContDiff ℝ ∞ g ∧ (∀ x, HasSum (fun i ↦ f i x) (g x)) ∧
      ∀ n x, HasSum (fun i ↦ iteratedFDeriv ℝ n (f i) x) (iteratedFDeriv ℝ n g x) := by
  apply smooth_series hf
  intro n r
  choose C hC using fun i ↦ (isCompact_closedBall (0 : X) r).exists_bound_of_continuousOn
    ((hf i).continuous_iteratedFDeriv (leI n)).continuousOn
  refine ⟨fun i ↦ if n < i ∧ r ≤ i then (1/2)^i else C i, ?_, ?_⟩
  · apply summable_geometric_two.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop n, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop r)] with i hi hi'
    exact (ite_eq_left ⟨hi, hi'⟩).symm
  · intro i x hx
    dsimp only
    split
    next h => exact hb i n h.1 x (hx.trans h.2)
    exact hC i x (by simpa using hx)

end Series

private def stretch (a : ℝ) : X × ℝ →L[ℝ] X × ℝ :=
  (ContinuousLinearMap.id ℝ X).prodMap (a • ContinuousLinearMap.id ℝ ℝ)

private lemma stretch_bound {a : ℝ} (ha : 1 ≤ a) : ‖stretch (X := X) a‖ ≤ a := by
  have ha0 := zero_le_one.trans ha
  refine ContinuousLinearMap.opNorm_le_bound _ ha0 fun z ↦ ?_
  change ‖(z.1, a • z.2)‖ ≤ _
  rw [Prod.norm_def]
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg ha0]
  exact max_le ((norm_fst_le z).trans (le_mul_of_one_le_left (norm_nonneg z) ha))
    (mul_le_mul_of_nonneg_left (norm_snd_le z) ha0)

private lemma tube_bound [ProperSpace X] {f : X × ℝ → E} (hf : ContDiff ℝ ∞ f)
    {s : ℝ} (hs : ∀ z, s < ‖z.2‖ → f z = 0) (r : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ z, ‖z.1‖ ≤ r → ‖iteratedFDeriv ℝ n f z‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall 0 r).prod (isCompact_closedBall 0 s)).exists_bound_of_continuousOn
      ((hf.continuous_iteratedFDeriv (leI n)).continuousOn)
  refine ⟨max 0 C, fun z hz ↦ ?_⟩
  rcases le_or_gt ‖z.2‖ s with h | h
  · exact le_max_of_le_right (hC z ⟨by simpa using hz, by simpa using h⟩)
  have he : f =ᶠ[𝓝 z] 0 := (continuous_snd.norm.continuousAt.eventually
    (lt_mem_nhds h)).mono hs
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
  exact le_max_left _ _

private lemma shrink [ProperSpace X] {f : X × ℝ → E} (hf : ContDiff ℝ ∞ f)
    {s : ℝ} (hs : ∀ z, s < ‖z.2‖ → f z = 0) (r : ℝ) {n i : ℕ} (hn : n < i)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ z, ‖z‖ ≤ r →
      ‖iteratedFDeriv ℝ n ((a^i)⁻¹ • (f ∘ stretch a)) z‖ ≤ ε := by
  obtain ⟨C, hC⟩ := tube_bound hf hs r n
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (C/ε)] with a ha haC z hz
  have ha0 := lt_of_lt_of_le zero_lt_one ha
  rw [iteratedFDeriv_const_smul_apply (((hf.comp (stretch a).contDiff).of_le (leI n)).contDiffAt),
    norm_smul, norm_inv, Real.norm_of_nonneg (pow_pos ha0 i).le,
    inv_mul_le_iff₀ (pow_pos ha0 i), (stretch a).iteratedFDeriv_comp_right hf _ (leI n)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ (a * ε) * a^n := mul_le_mul
      ((hC (stretch a z) ((norm_fst_le z).trans hz)).trans ((div_le_iff₀ he).mp haC))
      (pow_le_pow_left₀ (norm_nonneg _) (stretch_bound (X := X) ha) n)
      (pow_nonneg (norm_nonneg _) n) (mul_pos ha0 he).le
    _ = a^(n+1) * ε := by rw [pow_succ', mul_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hn) he.le

private lemma axis_eq {f : X × ℝ → E} (hf : ContDiff ℝ ∞ f) (x : X) (n : ℕ) :
    iteratedDeriv n (fun t ↦ f (x, t)) 0 =
      iteratedFDeriv ℝ n f (x, 0) (fun _ ↦ (0,1)) := by
  let L := ContinuousLinearMap.inr ℝ X ℝ
  have e : (fun t ↦ f (x,t)) = (fun z ↦ f ((x,0)+z)) ∘ L := by
    ext t
    simp [L]
  have hs : ContDiff ℝ ∞ (fun z ↦ f ((x,0)+z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [e, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hs _ (leI n),
    iteratedFDeriv_comp_add_left, map_zero, add_zero]
  rfl

private lemma jet_pow (n i : ℕ) (v : E) :
    iteratedDeriv n (fun t : ℝ ↦ t ^ i • (i.factorial : ℝ)⁻¹ • v) 0 =
      if i = n then v else 0 := by
  rw [iteratedDeriv_smul_const, iteratedDeriv_pow]
  · rcases lt_trichotomy i n with h|rfl|h
    · rw [Nat.descFactorial_of_lt h, Nat.cast_zero, zero_mul, zero_smul, ite_eq_right h.ne]
    · rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, smul_smul,
        mul_inv_cancel₀ (by positivity), one_smul, ite_eq_left rfl]
    · rw [zero_pow (Nat.sub_pos_of_lt h).ne', mul_zero, zero_smul, ite_eq_right h.ne']
  exact (contDiff_id.pow i).contDiffAt

variable [ProperSpace X]

private lemma term {f : X → E} (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    ∃ g : X × ℝ → E, ContDiff ℝ ∞ g ∧
      (∀ n, n < i → ∀ z, ‖z‖ ≤ i → ‖iteratedFDeriv ℝ n g z‖ ≤ (1/2 : ℝ)^i) ∧
      (∀ x n, iteratedFDeriv ℝ n g (x, 0) (fun _ ↦ (0,1)) = if i = n then f x else 0) ∧
      ∀ x y (A : E →L[ℝ] E), A (f x) = f y → ∀ t, A (g (x,t)) = g (y,t) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let h (z : X × ℝ) := χ z.2 • z.2 ^ i • (i.factorial : ℝ)⁻¹ • f z.1
  have hh : ContDiff ℝ ∞ h :=
    (χ.contDiff.comp contDiff_snd).smul
      ((contDiff_snd.pow i).smul (contDiff_const.smul (hf.comp contDiff_fst)))
  have hs z (hz : χ.rOut < ‖z.2‖) : h z = 0 := by
    dsimp only [h]
    rw [χ.zero_of_le_dist (by simpa using hz.le), zero_smul]
  let g (a : ℝ) := (a^i)⁻¹ • (h ∘ stretch a)
  have he : ∀ᶠ a in atTop, ∀ n ∈ Finset.range i, ∀ z, ‖z‖ ≤ i →
      ‖iteratedFDeriv ℝ n (g a) z‖ ≤ (1/2 : ℝ)^i := by
    rw [eventually_all_finset]
    intro n hn
    exact shrink hh hs _ (Finset.mem_range.mp hn) (by positivity)
  obtain ⟨a, hb, ha⟩ := (he.and (eventually_gt_atTop 0)).exists
  have hg : ContDiff ℝ ∞ (g a) :=
    contDiff_const.smul (hh.comp (stretch (X := X) a).contDiff)
  have ga x t : g a (x,t) =
      (a^i)⁻¹ • χ (a*t) • (a*t)^i • (i.factorial : ℝ)⁻¹ • f x := rfl
  refine ⟨g a, hg, fun n hn ↦ hb n (Finset.mem_range.mpr hn), ?_, ?_⟩
  · intro x n
    have eq : (fun t ↦ g a (x,t)) =ᶠ[𝓝 0] (fun t ↦ t^i • (i.factorial : ℝ)⁻¹ • f x) := by
      have ht : Tendsto (fun t ↦ a*t) (𝓝 0) (𝓝 0) := by
        simpa [Pi.mul_def] using (continuous_const (y := a) |>.mul continuous_id).tendsto (0 : ℝ)
      filter_upwards [ht.eventually χ.eventuallyEq_one] with t ht
      rw [ga, ht, Pi.one_apply, one_smul, mul_pow, mul_smul, inv_smul_smul₀ (pow_pos ha _).ne']
    rw [← axis_eq hg, (eq.iteratedDeriv n).eq_of_nhds, jet_pow]
  · intro x y A e t
    rw [ga, ga, map_smul, map_smul, map_smul, map_smul, e]

variable [CompleteSpace E]

theorem borel_axis {f : ℕ → X → E} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ∃ g : X × ℝ → E, ContDiff ℝ ∞ g ∧
      (∀ x n, iteratedDeriv n (fun t ↦ g (x,t)) 0 = f n x) ∧
      ∀ x y (A : E →L[ℝ] E), (∀ i, A (f i x) = f i y) → ∀ t, A (g (x,t)) = g (y,t) := by
  choose h hh hb hj ha using fun i ↦ term (hf i) i
  obtain ⟨g, hg, hs, hd⟩ := smooth_geom_series hh hb
  refine ⟨g, hg, ?_, ?_⟩
  · intro x n
    rw [axis_eq hg]
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ X × ℝ) E (fun _ ↦ (0,1))
    apply ((hd n (x,0)).map L L.continuous).unique
    change HasSum (fun i ↦ iteratedFDeriv ℝ n (h i) (x,0) (fun _ ↦ (0,1))) _
    simp_rw [hj]
    apply Eq.mpr _ (hasSum_ite_eq n (f n x))
    congr 1
    ext i
    split
    next e => rw [e]
    rfl
  · intro x y A e t
    apply ((hs (x,t)).map A A.continuous).unique
    have eq : (A ∘ fun i ↦ h i (x,t)) = (fun i ↦ h i (y,t)) :=
      funext fun i ↦ ha i x y A (e i) t
    rw [eq]
    exact hs _

/-- Realize prescribed jets normal to a line, with optional twisting. -/
theorem borel_axis3 {f : ℕ → ℕ → ℕ → X → E} (hf : ∀ i j k, ContDiff ℝ ∞ (f i j k)) :
    ∃ g : ((X × ℝ) × ℝ) × ℝ → E, ContDiff ℝ ∞ g ∧
      (∀ x i j k, iteratedDeriv i (fun s ↦ iteratedDeriv j (fun t ↦
        iteratedDeriv k (fun u ↦ g (((x,s),t),u)) 0) 0) 0 = f i j k x) ∧
      ∀ x y (A : E →L[ℝ] E), (∀ i j k, A (f i j k x) = f i j k y) →
        ∀ s t u, A (g (((x,s),t),u)) = g (((y,s),t),u) := by
  choose h hh jh ah using fun k j ↦ borel_axis (fun i ↦ hf i j k)
  choose p hp jp ap using fun k ↦ borel_axis (hh k)
  obtain ⟨g, hg, jg, ag⟩ := borel_axis hp
  refine ⟨g, hg, ?_, ?_⟩
  · intro x i j k
    simp_rw [jg, jp, jh]
  · intro x y A e s t
    exact ag _ _ _ fun k ↦ ap k _ _ _ (fun j ↦ ah k j x y A (fun i ↦ e i j k) s) t

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play
