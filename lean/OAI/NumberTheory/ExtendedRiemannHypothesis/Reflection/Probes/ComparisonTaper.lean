module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.FrobRead.Cover
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Filling a deficit on a momentum shell

PL probe profiles dominating an affine read on one shell (with a strict margin),
tapered to zero outside a small neighborhood. Their integrated deficits converge
to the desired shell deficit. This will be used for `t:prules`, part (4).
-/

open Filter MeasureTheory Set OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

noncomputable section

variable {ρ : Plane → ℝ}

/-- Positive homogeneous gauges control linear functionals. -/
private theorem exists_bound
    (hρ : ∀ (a : ℝ), 0 ≤ a → ∀ X, ρ (a • X) = a * ρ X)
    (hc : Continuous ρ) (hp : ∀ X, X ≠ 0 → 0 < ρ X) (v : Plane) :
    ∃ C > 0, ∀ X, ⟪v, X⟫_ℝ ≤ C * ρ X := by
  have h0 : ρ 0 = 0 := by simpa using hρ 0 le_rfl 0
  have hs (X) (hX : X ∈ Metric.sphere 0 1) : 0 < ρ X := by
    apply hp
    rintro rfl
    simp at hX
  obtain ⟨M, hM⟩ := (isCompact_sphere 0 1).bddAbove_image
    (f := fun X => ⟪v, X⟫_ℝ / ρ X)
    ((continuous_const.inner continuous_id).continuousOn.div
      hc.continuousOn (fun X hX => (hs X hX).ne'))
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right ..), fun X => ?_⟩
  by_cases h : X = 0
  · simp [h, h0]
  let a := ‖X‖⁻¹
  have ha : 0 < a := inv_pos_of_pos (norm_pos_iff.mpr h)
  have hX : a • X ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  have H : ⟪v, a • X⟫_ℝ / ρ (a • X) ≤ M := hM ⟨_, hX, rfl⟩
  have h' := (div_le_iff₀ (hs _ hX)).mp (H.trans (le_max_left M 1))
  rw [real_inner_smul_right, hρ a ha.le, mul_left_comm] at h'
  exact le_of_mul_le_mul_left h' ha

/-- Move a momentum into the shell by dividing by a power. -/
private theorem exists_on_shell
    (hρ : ∀ (a : ℝ), 0 ≤ a → ∀ X, ρ (a • X) = a * ρ X)
    {q : ℝ} (hq : 1 < q) (X) (hX : 1 ≤ ρ X) :
    ∃ n : ℕ, ρ ((q ^ n)⁻¹ • X) ∈ Icc 1 q := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near hX hq
  have hp := pow_pos (zero_lt_one.trans hq) n
  use n
  rw [hρ _ (inv_nonneg.mpr hp.le)]
  constructor
  · rwa [le_inv_mul_iff₀ hp, mul_one]
  · rw [inv_mul_le_iff₀ hp, ← pow_succ]
    exact hhi.le

variable {M q : ℝ}

/-- Cost of the narrow cutoff. -/
private def distShell (q y : ℝ) : ℝ := max 0 (max (1 - y) (y - q))

private theorem distShell_pos {y : ℝ} (hy : y ∉ Icc 1 q) :
    0 < distShell q y := by
  apply lt_max_of_lt_right
  contrapose! hy
  rw [max_le_iff, sub_nonpos, sub_nonpos] at hy
  exact hy

/-- Uniformly bounded by `M` (when `M ≥ 0`); on the shell in our application this is
`max 0 (x + ε)`;
off it, this eventually vanishes. -/
private def tapered (q M : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  max 0 (min (M - (2 * M + n) * distShell q y) (x + 1 / (n + 1)))

private theorem tapered_le (hM : 0 ≤ M) (n : ℕ) (x y : ℝ) :
    tapered q M n x y ≤ M :=
  max_le hM (min_le_of_left_le
    (sub_le_self _ (mul_nonneg (by positivity) (le_max_left ..))))

private theorem tapered_inside (n : ℕ) {x y : ℝ}
    (hy : y ∈ Icc 1 q) (hx : x ≤ M - 1) :
    tapered q M n x y = max 0 (x + 1 / (n + 1)) := by
  have hd : distShell q y = 0 :=
    max_eq_left (max_le (sub_nonpos.mpr hy.1) (sub_nonpos.mpr hy.2))
  rw [tapered, hd, mul_zero, sub_zero, min_eq_right]
  exact (add_le_add hx (div_le_self (by norm_num) (by simp))).trans (sub_add_cancel ..).le

private theorem tapered_small (hM : 0 ≤ M) (n : ℕ) {x y : ℝ} (hy : y ≤ 1 / 2) :
    tapered q M n x y = 0 := by
  apply max_eq_left
  apply min_le_of_left_le
  rw [sub_nonpos]
  calc
    M = 2 * M * (1 / 2) := by ring
    _ ≤ (2 * M + n) * distShell q y := by
      apply mul_le_mul _ _ (by norm_num) (by positivity)
      · simp
      · exact le_max_of_le_right (le_max_of_le_left (by linarith))

private theorem tapered_outside {x y : ℝ} (hy : y ∉ Icc 1 q) :
    ∀ᶠ n : ℕ in atTop, tapered q M n x y = 0 := by
  have ht : Tendsto (fun n : ℕ => 2 * M + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (M / distShell q y))] with n hn
  exact max_eq_left <| min_le_of_left_le <| sub_nonpos.mpr <|
    (div_le_iff₀ (distShell_pos hy)).mp hn

/-- Integrated cost converges, with a closed shell on the right-hand side.
We do not need a geometric formula for its boundary. -/
private theorem tendsto_deficit
    (v : Plane) (hρ : Measurable ρ) (hM : 0 ≤ M)
    (hb : ∀ X, ρ X ∈ Icc 1 q → ⟪v, X⟫_ℝ ≤ M - 1)
    {g : Plane → ℝ} (hgn : 0 ≤ g) (hg : Measurable g)
    {μ : Measure Plane} (hμ : μ (ρ ⁻¹' Ioi (1 / 2)) < ⊤)
    (f : ℕ → Plane → ℝ) (hf : ∀ n, Measurable (f n))
    (hf_eq : ∀ n X, f n X = tapered q M n ⟪v, X⟫_ℝ (ρ X)) :
    Tendsto (fun n => ∫ X, max 0 (f n X - g X) ∂μ) atTop
      (𝓝 (∫ X in ρ ⁻¹' Icc 1 q, max 0 (⟪v, X⟫_ℝ - g X) ∂μ)) := by
  rw [← integral_indicator (hρ measurableSet_Icc)]
  apply tendsto_integral_of_dominated_convergence
    ((ρ ⁻¹' Ioi (1 / 2)).indicator fun _ => M)
  · exact fun n => (measurable_const.max ((hf n).sub hg)).aestronglyMeasurable
  · rw [integrable_indicator_iff (hρ measurableSet_Ioi)]
    exact integrableOn_const hμ.ne
  · refine fun n => Eventually.of_forall fun X => ?_
    rw [Real.norm_of_nonneg (le_max_left ..), hf_eq]
    by_cases h : X ∈ ρ ⁻¹' Ioi (1 / 2)
    · rw [indicator_of_mem h]
      exact max_le hM ((sub_le_self _ (hgn X)).trans (tapered_le hM ..))
    · rw [indicator_of_notMem h, tapered_small hM _ (not_lt.mp h)]
      exact max_le le_rfl (sub_le_self 0 (hgn X))
  · refine Eventually.of_forall fun X => ?_
    by_cases h : X ∈ ρ ⁻¹' Icc 1 q
    · rw [indicator_of_mem h]
      have hx : Tendsto (fun n : ℕ => ⟪v, X⟫_ℝ + 1 / (n + 1)) atTop
          (𝓝 ⟪v, X⟫_ℝ) := by
        simpa only [add_zero] using
          tendsto_const_nhds (x := ⟪v, X⟫_ℝ) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
      apply (tendsto_const_nhds.max (hx.sub tendsto_const_nhds)).congr
      intro n
      rw [hf_eq, tapered_inside _ h (hb X h), ← max_sub_sub_right, ← max_assoc,
        max_eq_left (sub_le_self 0 (hgn X))]
    · rw [indicator_of_notMem h]
      exact tendsto_const_nhds.congr' <| by
        filter_upwards [tapered_outside (M := M) (x := ⟪v, X⟫_ℝ) h] with n hn
        rw [hf_eq, hn, max_eq_left (sub_le_self 0 (hgn X))]

end

/-- Deficit limit principle. In the intended application `s` is the cost of
adding an exact leg, `t` the probe cost before the deficit-filling requests and `k` the number of
lanes. If every strict covering probe allows us to bound `s` by `t` plus
the cost of filling in the deficit for that probe, then we also get the
bound using just the shell deficit. -/
public theorem le_shell_of_le_probe
    {q : ℕ} (hq : (1 : ℝ) < q)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ X, X ≠ 0 → 0 < ρ X)
    {μ : Measure Plane} (hμ : ∀ U ∈ 𝓝 (0 : Plane), μ Uᶜ < ⊤)
    (v : Plane)
    {g : Plane → ℝ} (hgn : 0 ≤ g) (hg : Measurable g)
    {s t k : ℝ}
    (H : ∀ (f : PL), 0 ≤ f → (∀ᶠ X in 𝓝 0, f X = 0) → (∃ M, ∀ X, f X ≤ M) →
        ∀ δ > 0, ∀ A > 0, FrobCover q (fun X => f X - δ) v A →
        s ≤ t + k * ∫ X, max 0 (f X - g X) ∂μ) :
    s ≤ t + k * ∫ X in ρ ⁻¹' Icc 1 q, max 0 (⟪v, X⟫_ℝ - g X) ∂μ := by
  obtain ⟨A, hA, hAv⟩ := exists_bound hρ ρ.continuous hp v
  let M : ℝ := A * q + 1
  have hM : 0 ≤ M := by unfold M; positivity
  have hb (X) (hX : ρ X ∈ Icc 1 (q : ℝ)) : ⟪v, X⟫_ℝ ≤ M - 1 := by
    rw [show M - 1 = A * q from add_sub_cancel_right ..]
    exact (hAv X).trans (mul_le_mul_of_nonneg_left hX.2 hA.le)
  let d := 0 ⊔ ((PL.const 1 - ρ) ⊔ (ρ - PL.const q))
  let f (n : ℕ) : PL := 0 ⊔ ((PL.const M - (2 * M + n) • d) ⊓ Pair.pl ⟨v, 1 / (n + 1)⟩)
  have hf (n : ℕ) (X) : f n X = tapered q M n ⟪v, X⟫_ℝ (ρ X) := rfl
  -- Tapered deficit converges; plug in the strict-cover hypothesis termwise.
  have h0 : ρ 0 = 0 := by simpa using hρ 0 le_rfl 0
  have hsmall : ρ ⁻¹' Iic (1 / 2) ∈ 𝓝 (0 : Plane) :=
    ρ.continuous.continuousAt (Iic_mem_nhds (by rw [h0]; norm_num))
  have hfinite : μ (ρ ⁻¹' Ioi (1 / 2)) < ⊤ := by
    rw [← compl_Iic, preimage_compl]
    exact hμ _ hsmall
  have ht := tendsto_deficit v ρ.continuous.measurable hM hb hgn hg hfinite (fun n => f n)
    (fun n => (f n).continuous.measurable) hf
  refine ge_of_tendsto' ((ht.const_mul k).const_add t) fun n => ?_
  apply H (f n) le_sup_left _ _ (1 / (n + 1)) (by positivity) A hA
  · intro X hX
    have hl : 1 ≤ ρ X := le_of_mul_le_mul_left (by simpa using hX.le.trans (hAv X)) hA
    obtain ⟨i, hi⟩ := exists_on_shell hρ hq X hl
    refine ⟨i, ?_⟩
    rw [le_sub_iff_add_le, hf, tapered_inside _ hi (hb _ hi)]
    exact le_max_right ..
  · filter_upwards [hsmall] with X hX
    rw [hf]
    exact tapered_small hM _ hX
  · exact ⟨M, fun X => (hf n X).le.trans (tapered_le hM ..)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
