module
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Fourth moment criterion

For tag-law passage. Under weak convergence and uniform fourth moments,
quadratic-growth continuous tests converge in mean-value (integral).
The argument uses scalar truncation and applies to arbitrary filters.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace OAI.NumberTheory.BSD.C11

variable {ι X : Type*}

section Weak
variable [TopologicalSpace X] {g f : X → ℝ}

private def clip (hf : Continuous f) (K : ℝ) : X →ᵇ ℝ where
  toFun x := min K (max (-K) (f x))
  continuous_toFun := by fun_prop
  map_bounded' := by
    use 2 * |K|
    have h (x) : |min K (max (-K) (f x))| ≤ |K| :=
      abs_le.mpr ⟨le_min (neg_abs_le _) ((neg_le_neg (le_abs_self K)).trans (le_max_left ..)),
        (min_le_left ..).trans (le_abs_self K)⟩
    intro x y
    rw [two_mul, Real.dist_eq]
    exact (abs_sub ..).trans (add_le_add (h x) (h y))

private lemma clip_dist (hf : Continuous f) {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b)
    {x : X} (hx : |f x| ≤ K + b) :
    |f x - clip hf K x| ≤ b := by
  change |f x - min _ (max _ _)| ≤ b
  grind

variable [MeasurableSpace X] [OpensMeasurableSpace X]
variable {l : Filter ι} {μ : ι → FiniteMeasure X} {ν : FiniteMeasure X}

/-- A nonnegative continuous-test upper bound passes to the limit. -/
public theorem weak_bound [l.NeBot] (hw : Tendsto μ l (𝓝 ν))
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) {C : ℝ}
    (hb : ∀ᶠ i in l, Integrable g (μ i) ∧ (∫ x, g x ∂(μ i : Measure X)) ≤ C) :
    Integrable g ν ∧ (∫ x, g x ∂(ν : Measure X)) ≤ C := by
  have hC : 0 ≤ C :=
    let ⟨_,_,hi⟩ := hb.exists
    (integral_nonneg hg0).trans hi
  let c (n : ℕ) := clip hg n
  have ce n x : c n x = min (n:ℝ) (g x) :=
    show min _ (max _ _) = _ by rw [max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (hg0 x))]
  have cb n : (∫ x, c n x ∂(ν : Measure X)) ≤ C := by
    refine le_of_tendsto (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hw (c n)) ?_
    filter_upwards [hb] with i hi
    exact (integral_mono ((c n).integrable _) hi.1 (fun x => (ce n x).le.trans (min_le_right ..))).trans hi.2

  have b : (∫⁻ x, ENNReal.ofReal (g x) ∂(ν : Measure X)) ≤ ENNReal.ofReal C := by
    have le x : ENNReal.ofReal (g x) ≤ ⨆ n, ENNReal.ofReal (c n x) := by
      obtain ⟨n,hn⟩ := exists_nat_ge (g x)
      exact le_iSup_of_le n (by rw [ce, min_eq_right hn])
    apply (lintegral_mono le).trans
    rw [lintegral_iSup (fun n => (c n).continuous.measurable.ennreal_ofReal)]
    · refine iSup_le fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((c n).integrable _)]
      · exact ENNReal.ofReal_le_ofReal (cb n)
      · exact ae_of_all _ fun x => (le_min (Nat.cast_nonneg _) (hg0 x)).trans (ce n x).ge
    · intro m n h x
      exact ENNReal.ofReal_le_ofReal (by rw [ce, ce]; exact min_le_min (Nat.cast_le.mpr h) le_rfl)
  have g0 := ae_of_all (ν : Measure X) hg0
  have hi : Integrable g ν :=
    ⟨hg.measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal g0).mpr (b.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hC).mp
    ((ofReal_integral_eq_lintegral_ofReal hi g0).le.trans b)⟩

/-- Convergence in mean-value for tests growing more slowly than a
control with bounded integral. -/
public theorem weak_tendsto (hw : Tendsto μ l (𝓝 ν))
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) {C : ℝ}
    (hb : ∀ᶠ i in l, Integrable g (μ i) ∧ (∫ x, g x ∂(μ i : Measure X)) ≤ C)
    (hf : Continuous f) (hfg : ∀ δ : ℝ, 0 < δ → ∃ K, ∀ x, |f x| ≤ K + δ * g x) :
    Tendsto (fun i => ∫ x, f x ∂(μ i : Measure X)) l (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  rcases l.eq_or_neBot with rfl | hn
  · exact tendsto_bot
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,he⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * C < ε / 3 := by
    have lim : Tendsto (fun δ : ℝ => δ * C) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id.mul_const C) (a := 0))
    have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    exact (hs.and (lim.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
  obtain ⟨K,hK⟩ := hfg δ hδ
  let c := clip hf |K|

  have small (p : Measure X) [IsFiniteMeasure p]
      (hp : Integrable g p ∧ (∫ x, g x ∂p) ≤ C) :
      dist (∫ x, f x ∂p) (∫ x, c x ∂p) < ε / 3 := by
    have hi : Integrable f p :=
      ((integrable_const K).add (hp.1.const_mul δ)).mono' hf.measurable.aestronglyMeasurable
        (ae_of_all _ hK)
    rw [dist_eq_norm, ← integral_sub hi (c.integrable _)]
    refine (norm_integral_le_of_norm_le (hp.1.const_mul δ) (ae_of_all _ fun x =>
      clip_dist hf (abs_nonneg K) (mul_nonneg hδ.le (hg0 x))
        ((hK x).trans (add_le_add (le_abs_self _) le_rfl)))).trans_lt ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hp.2 hδ.le).trans_lt he
  have lim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hw c
  filter_upwards [hb, Metric.tendsto_nhds.mp lim (ε/3) (by positivity)] with i hi him
  exact dist_triangle4_right .. |>.trans_lt
    ((add_lt_add (add_lt_add (small _ hi) (small _ (weak_bound hw hg hg0 hb))) him).trans_le
      (le_of_eq (show ε/3 + ε/3 + ε/3 = ε by ring)))

end Weak

variable [NormedAddCommGroup X] [MeasurableSpace X]

/-- Uniformly bounded fourth moments with no mass normalization. -/
@[expose] public def FourthBound (μ : ι → Measure X) : Prop :=
  ∃ C : ℝ, ∀ i, Integrable (fun x => ‖x‖ ^ 4) (μ i) ∧ ∫ x, ‖x‖ ^ 4 ∂(μ i) ≤ C

namespace FourthBound

public lemma integrable {μ : ι → Measure X} (h : FourthBound μ) (i : ι) :
    Integrable (fun x => ‖x‖ ^ 4) (μ i) := (h.choose_spec i).1

public lemma mono {μ ν : ι → Measure X} (h : FourthBound μ) (hν : ∀ i, ν i ≤ μ i) : FourthBound ν := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C, fun i => ⟨(hC i).1.mono_measure (hν i),
    (integral_mono_measure (hν i) (ae_of_all _ fun _ => by positivity) (hC i).1).trans (hC i).2⟩⟩

public lemma smul {μ : ι → Measure X} (h : FourthBound μ) {c : ENNReal} (hc : c ≠ ⊤) :
    FourthBound (fun i => c • μ i) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨c.toReal * C, fun i => ⟨(hC i).1.smul_measure hc, ?_⟩⟩
  rw [integral_smul_measure]
  exact mul_le_mul_of_nonneg_left (hC i).2 ENNReal.toReal_nonneg

variable [OpensMeasurableSpace X]

section Limit
variable {l : Filter ι} {μ : ι → FiniteMeasure X} {ν : FiniteMeasure X}

public lemma integrable_limit [l.NeBot] (h : FourthBound (fun i => (μ i : Measure X)))
    (hw : Tendsto μ l (𝓝 ν)) : Integrable (fun x => ‖x‖ ^ 4) (ν : Measure X) :=
  (weak_bound (g := fun x => ‖x‖ ^ 4) hw (continuous_norm.pow 4) (fun _ => by positivity)
    (Eventually.of_forall h.choose_spec)).1

public lemma tendsto_integral (h : FourthBound (fun i => (μ i : Measure X)))
    (hw : Tendsto μ l (𝓝 ν)) {f : X → ℝ} (hf : Continuous f)
    (D : ℝ) (hD : ∀ x, |f x| ≤ D * (1 + ‖x‖^2)) :
    Tendsto (fun i => ∫ x, f x ∂(μ i : Measure X)) l (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  apply weak_tendsto (g := fun x => ‖x‖ ^ 4) hw (continuous_norm.pow 4) (fun _ => by positivity)
    (Eventually.of_forall h.choose_spec) hf
  intro δ hδ
  use D + D ^ 2 / (4 * δ)
  intro x
  apply (hD x).trans
  field_simp
  linear_combination sq_nonneg (D - 2 * δ * ‖x‖ ^ 2)

variable [NormedSpace ℝ X]

public lemma tendsto_linear (h : FourthBound (fun i => (μ i : Measure X)))
    (hw : Tendsto μ l (𝓝 ν)) (f : X →L[ℝ] ℝ) :
    Tendsto (fun i => ∫ x, f x ∂(μ i : Measure X)) l (𝓝 (∫ x, f x ∂(ν : Measure X))) :=
  h.tendsto_integral hw f.continuous ‖f‖ fun x =>
    (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _))

public lemma tendsto_cross (h : FourthBound (fun i => (μ i : Measure X)))
    (hw : Tendsto μ l (𝓝 ν)) (f g : X →L[ℝ] ℝ) :
    Tendsto (fun i => ∫ x, f x * g x ∂(μ i : Measure X)) l
      (𝓝 (∫ x, f x * g x ∂(ν : Measure X))) := by
  apply h.tendsto_integral hw (f.continuous.mul g.continuous) (‖f‖ * ‖g‖)
  intro x
  rw [Pi.mul_apply, abs_mul]
  apply (mul_le_mul (f.le_opNorm x) (g.le_opNorm x) (norm_nonneg _) (by positivity)).trans
  have : 0 ≤ ‖f‖ * ‖g‖ := by positivity
  linear_combination this

end Limit

variable [SecondCountableTopology X]

public lemma memLp_four {p : Measure X} (h : Integrable (fun x => ‖x‖ ^ 4) p) : MemLp id 4 p := by
  rw [← integrable_norm_rpow_iff continuous_id.aestronglyMeasurable (by norm_num) (by norm_num)]
  simpa using h

public lemma memLp {μ : ι → Measure X} (h : FourthBound μ) (i : ι) : MemLp id 4 (μ i) :=
  memLp_four (h.integrable i)

public lemma memLp_limit {l : Filter ι} {μ : ι → FiniteMeasure X} {ν : FiniteMeasure X} [l.NeBot]
    (h : FourthBound (fun i => (μ i : Measure X))) (hw : Tendsto μ l (𝓝 ν)) :
    MemLp id 4 (ν : Measure X) :=
  memLp_four (h.integrable_limit hw)

/-- Pass from marginal fourth bounds to joint. -/
public lemma of_pi {κ : Type*} [Fintype κ] {μ : ι → Measure (κ → X)}
    (h : ∀ k, FourthBound (fun i => (μ i).map (fun x => x k))) :
    FourthBound μ := by
  choose C hC using h
  refine ⟨∑ k, C k, fun i => ?_⟩
  let f (k : κ) (x : κ → X) := ‖x k‖ ^ 4
  have hi k : Integrable (f k) (μ i) :=
    (hC k i).1.comp_measurable (measurable_pi_apply k)
  have le (x : κ → X) : ‖x‖ ^ 4 ≤ ∑ k, f k x := by
    cases isEmpty_or_nonempty κ
    · rw [Subsingleton.elim x 0]; simp
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => ‖x k‖) Finset.univ_nonempty
    have hk' : ‖x‖ ≤ ‖x k‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun j => hk j (Finset.mem_univ j))
    exact (pow_le_pow_left₀ (norm_nonneg _) hk' 4).trans
      (Finset.single_le_sum (f := fun j => f j x) (fun _ _ => pow_nonneg (norm_nonneg _) _) (Finset.mem_univ _))
  have isum : Integrable (fun x => ∑ k, f k x) (μ i) :=
    integrable_finsetSum _ (fun k _ => hi k)
  have ii : Integrable (fun x => ‖x‖ ^ 4) (μ i) :=
    isum.mono' (continuous_norm.pow 4).measurable.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using le x)
  refine ⟨ii, (integral_mono ii isum le).trans ?_⟩
  rw [integral_finsetSum _ (fun k _ => hi k)]
  exact Finset.sum_le_sum (fun k _ =>
    (integral_map (measurable_pi_apply k).aemeasurable (hC k i).1.aestronglyMeasurable).ge.trans (hC k i).2)

end FourthBound
end OAI.NumberTheory.BSD.C11
