module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD.C06.Split

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G]
  [MeasurableSpace G]

private def f (n : ℕ) : C(G, ℝ) :=
  denseSeq C(G, ℝ) n

private def m (μ : Measure G) (n : ℕ) : ℝ :=
  (∫ x, f n x ∂μ) / (‖f (G := G) n‖ + 1)

private theorem bound (μ : Measure G) [IsFiniteMeasure μ] (n : ℕ) :
    |m μ n| ≤ μ.real univ := by
  unfold m
  rw [abs_div, abs_of_pos (a := ‖f (G := G) n‖ + 1) (by positivity),
    div_le_iff₀ (by positivity), mul_comm]
  exact norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun x => le_trans ((f n).norm_coe_le_norm x) (by simp))

private def term (μ : Measure G) (n : ℕ) : ℝ :=
  (1/2)^n * ((m μ n)^2 / μ.real univ)

/-- Positively homogeneous energy of a finite measure. -/
public def energy (μ : Measure G) : ℝ :=
  ∑' n, term μ n

private theorem term_nonneg (μ : Measure G) (n : ℕ) : 0 ≤ term μ n := by
  unfold term
  positivity

private theorem term_bound (μ : Measure G) [IsFiniteMeasure μ] (n : ℕ) :
    ‖term μ n‖ ≤ (1/2)^n * μ.real univ := by
  rw [Real.norm_of_nonneg (term_nonneg ..)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases (show 0 ≤ μ.real univ by positivity).eq_or_lt with h | h
  · simp [← h]
  rw [div_le_iff₀ h, ← sq, ← sq_abs (m μ n)]
  exact pow_le_pow_left₀ (abs_nonneg _) (bound μ n) 2

private theorem sum (μ : Measure G) [IsFiniteMeasure μ] : Summable (term μ) :=
  (summable_geometric_two.mul_right _).of_norm_bounded (term_bound μ)

public theorem energy_nonneg (μ : Measure G) : 0 ≤ energy μ :=
  tsum_nonneg (term_nonneg μ)

public theorem energy_le (μ : Measure G) [IsFiniteMeasure μ] : energy μ ≤ 2 * μ.real univ := by
  calc
    _ ≤ ∑' n, (1/2)^n * μ.real univ :=
      (sum μ).tsum_le_tsum (fun n => (le_abs_self _).trans (term_bound μ n))
        (summable_geometric_two.mul_right _)
    _ = _ := by rw [tsum_mul_right, tsum_geometric_two]

@[simp] public theorem energy_zero : energy (0 : Measure G) = 0 := by
  exact le_antisymm ((energy_le _).trans (by simp)) (energy_nonneg _)

private theorem m_smul (μ : Measure G) (c : ℝ≥0∞) (n : ℕ) :
    m (c • μ) n = c.toReal * m μ n := by
  rw [m, m, integral_smul_measure, smul_eq_mul, mul_div_assoc]

public theorem energy_smul (μ : Measure G) (c : ℝ≥0∞) :
    energy (c • μ) = c.toReal * energy μ := by
  rw [energy, energy, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [term, term, m_smul, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ← measureReal_def, mul_pow, mul_div_mul_comm, sq (c.toReal), mul_self_div_self]
  ring

-- The tangent to x²/y with parameter u. Equality iff u gives the correct x.
private def tan (μ : Measure G) (n : ℕ) (u : ℝ) : ℝ :=
  (1/2)^n * (2*u*m μ n - u^2 * μ.real univ)

private theorem tan_le (μ : Measure G) [IsFiniteMeasure μ] (n : ℕ) (u : ℝ) :
    tan μ n u ≤ term μ n ∧
    (term μ n ≤ tan μ n u → m μ n = u * μ.real univ) := by
  unfold tan term
  rcases (show 0 ≤ μ.real univ by positivity).eq_or_lt with h | h
  · have : m μ n = 0 := abs_nonpos_iff.mp ((bound μ n).trans h.ge)
    simp [this, ← h]
  rw [mul_le_mul_iff_right₀ (by positivity), mul_le_mul_iff_right₀ (by positivity),
    le_div_iff₀ h, div_le_iff₀ h]
  refine ⟨?_, fun h' => ?_⟩
  · nlinarith [sq_nonneg (m μ n - u * μ.real univ)]
  · apply sub_eq_zero.mp ∘ sq_eq_zero_iff.mp
    nlinarith

private theorem tan_self (μ : Measure G) (n : ℕ) :
    tan μ n (m μ n / μ.real univ) = term μ n := by
  by_cases h : μ.real univ = 0
  · simp [tan, term, h]
  unfold tan term
  field_simp
  ring

variable [BorelSpace G]

private theorem int (μ : Measure G) [IsFiniteMeasure μ] (g : C(G, ℝ)) :
    Integrable (fun x => g x) μ :=
  g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

section
variable (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem tan_add (n : ℕ) (u : ℝ) :
    tan (μ + ν) n u = tan μ n u + tan ν n u := by
  unfold tan m
  rw [measureReal_add_apply, integral_add_measure (int ..) (int ..)]
  ring

private theorem term_add (n : ℕ) :
    term (μ + ν) n ≤ term μ n + term ν n := by
  rw [← tan_self, tan_add]
  exact add_le_add (tan_le ..).1 (tan_le ..).1

public theorem energy_add_le :
    energy (μ + ν) ≤ energy μ + energy ν := by
  unfold energy
  rw [← (sum μ).tsum_add (sum ν)]
  exact (sum _).tsum_le_tsum (term_add μ ν) ((sum μ).add (sum ν))

private theorem continuous_integral :
    Continuous (fun g : C(G, ℝ) => ∫ x, g x ∂μ) := by
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨μ.real univ, by positivity⟩) (fun g h => ?_)).continuous
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (int ..) (int ..), mul_comm]
  exact norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun x => (g-h).norm_coe_le_norm x)

private theorem eq_of_m (h : ∀ n, m μ n = m ν n) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  exact (denseRange_denseSeq C(G, ℝ)).induction_on g.toContinuousMap
    (p := fun j => (∫ x, j x ∂μ) = ∫ x, j x ∂ν)
    (isClosed_eq (continuous_integral μ) (continuous_integral ν)) fun n =>
      (div_left_inj' (show ‖f (G := G) n‖ + 1 ≠ 0 by positivity)).mp (h n)

/-- Equality case: the first piece is proportional to the total measure. -/
public theorem energy_rigid (h : energy μ + energy ν ≤ energy (μ + ν)) :
    μ = ENNReal.ofReal (μ.real univ / (μ + ν).real univ) • (μ + ν) := by
  have : IsFiniteMeasure (ENNReal.ofReal (μ.real univ / (μ + ν).real univ) • (μ + ν)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; finiteness⟩
  refine eq_of_m _ _ fun n => ?_
  rw [m_smul, ENNReal.toReal_ofReal (by positivity), div_mul_eq_mul_div,
    mul_comm (μ.real _), ← div_mul_eq_mul_div]
  apply (tan_le μ n _).2
  by_contra! h'
  have hlt : term (μ + ν) n < term μ n + term ν n := by
    rw [← tan_self, tan_add]
    exact add_lt_add_of_lt_of_le h' (tan_le ..).1
  apply not_lt_of_ge h
  unfold energy
  rw [← (sum μ).tsum_add (sum ν)]
  exact (sum _).tsum_lt_tsum (term_add μ ν) hlt ((sum μ).add (sum ν))
end

public theorem continuous_energy :
    Continuous (fun μ : FiniteMeasure G => energy (μ : Measure G)) := by
  have hc : Continuous (fun μ : FiniteMeasure G => (μ : Measure G).real univ) :=
    NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  refine continuous_iff_continuousAt.mpr fun μ => ?_
  by_cases he : (μ : Measure G).real univ = 0
  · have : energy (μ : Measure G) = 0 :=
      le_antisymm ((energy_le _).trans (by rw [he]; simp)) (energy_nonneg _)
    simp only [ContinuousAt, this]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => energy_nonneg _) (fun _ => energy_le _)
    simpa only [he, mul_zero] using (hc.tendsto μ).const_mul 2
  refine tendsto_tsum_of_dominated_convergence
    (summable_geometric_two.mul_right ((μ : Measure G).real univ + 1)) (fun n => ?_) ?_
  · exact tendsto_const_nhds.mul
      (((((FiniteMeasure.continuous_integral_continuousMap (f n)).tendsto μ).div_const _).pow 2).div
        (hc.tendsto μ) he)
  · filter_upwards [(hc.tendsto μ).eventually
      (gt_mem_nhds (lt_add_one ((μ : Measure G).real univ)))] with ν h n
    exact (term_bound (ν : Measure G) n).trans (mul_le_mul_of_nonneg_left h.le (by positivity))

/-- Concentration by slope subdivision.

Suppose a state carries a slope distribution `ρ` and payoff `p`, with
payoff bounded above by a constant times slope mass. If we can split
states at any slope threshold without decreasing total payoff,
positive payoff can be realized by states of arbitrarily narrow
slope band.

The splitting hypothesis is only needed at *positive-payoff*
states. In particular, one can include rank-zero states in the
statement with payoff zero. -/
public theorem narrow {X : Type*} (ρ : X → Measure ℝ) (p : X → ℝ)
    (C : ℝ) (hC : 0 < C)
    (hb : ∀ x, p x ≤ C * (ρ x).real univ)
    (split : ∀ x, 0 < p x → ∀ t : ℝ, ∃ l r,
      p x ≤ p l + p r ∧ ρ l ≤ ρ x ∧ ρ r ≤ ρ x ∧
      (∀ᵐ z ∂(ρ l), z ≤ t) ∧ (∀ᵐ z ∂(ρ r), t ≤ z))
    (x : X) [IsFiniteMeasure (ρ x)] (hx : 0 < p x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y t, 0 < p y ∧ ∀ᵐ z ∂(ρ y), z ∈ Icc t (t + ε) := by
  have hδ : 0 < p x / 2 / C := by positivity
  obtain ⟨K, -, hK, hK'⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top (ρ x) _) (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb'⟩ := hK.bddAbove
  have small (y : X) (hy : ρ y ≤ ρ x) (hm : ∀ᵐ z ∂(ρ y), z ∉ K) : p y < p x / 2 := by
    have he : (ρ y) univ = (ρ y) Kᶜ := by
      rw [← Measure.restrict_apply_univ Kᶜ, Measure.restrict_eq_self_of_ae_mem (s := Kᶜ) hm]
    refine (hb y).trans_lt ?_
    rw [mul_comm, ← lt_div_iff₀ hC, measureReal_def]
    rw [show univ \ K = Kᶜ by ext; simp] at hK'
    exact ENNReal.toReal_lt_of_lt_ofReal
      ((he.le.trans (hy Kᶜ)).trans_lt hK')
  let t (n : ℕ) := a - 1 + n * ε
  by_contra bad
  have step (n : ℕ) : ∃ y, p x / 2 < p y ∧ ρ y ≤ ρ x ∧ ∀ᵐ z ∂(ρ y), t n ≤ z := by
    induction n with
    | zero =>
      obtain ⟨l,r,h,hly,hry,hl,hr⟩ := split x hx (t 0)
      have ht : t 0 < a := by simp [t]
      have := small l hly (hl.mono fun z hz hzK => not_lt_of_ge (ha hzK) (hz.trans_lt ht))
      exact ⟨r, by linarith, hry, hr⟩
    | succ n ih =>
      obtain ⟨y,hy,hyx,hy'⟩ := ih
      obtain ⟨l,r,h,hly,hry,hl,hr⟩ := split y (by linarith) (t (n+1))
      have ht : t (n+1) = t n + ε := by dsimp [t]; push_cast; ring
      rw [ht] at hl
      have : ¬ 0 < p l := fun h' => bad ⟨l,_,h',(hy'.filter_mono (ae_mono hly)).and hl⟩
      exact ⟨r, by linarith, hry.trans hyx, hr⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((b - (a-1)) / ε)
  have ht : b < t n := by
    rw [div_lt_iff₀ hε] at hn
    unfold t
    linarith
  obtain ⟨y,hy,hyx,hy'⟩ := step n
  exact (small y hyx <|
    hy'.mono fun _ hz hzK => not_lt_of_ge (hb' hzK) (ht.trans_le hz)).asymm hy

omit [BorelSpace G] in
/-- Payoff for the splitting argument: surplus over a fixed target. -/
@[expose] public def surplus (s : ℝ) (μ : Measure G) : ℝ :=
  energy μ - s * μ.real univ

section
variable (s : ℝ)

omit [BorelSpace G] in
public theorem surplus_le (μ : Measure G) [IsFiniteMeasure μ] :
    surplus s μ ≤ (2 + |s|) * μ.real univ := by
  rw [surplus, sub_eq_add_neg, ← neg_mul, add_mul]
  exact add_le_add (energy_le _) (mul_le_mul_of_nonneg_right (neg_le_abs _) (by positivity))

omit [BorelSpace G] in
public theorem surplus_smul (μ : Measure G) (c : ℝ≥0∞) :
    surplus s (c • μ) = c.toReal * surplus s μ := by
  rw [surplus, surplus, energy_smul, measureReal_def, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ← measureReal_def]
  ring

omit [BorelSpace G] in
public theorem mass_pos {s : ℝ} {μ : Measure G} [IsFiniteMeasure μ]
    (h : 0 < surplus s μ) : 0 < μ.real univ :=
  pos_of_mul_pos_right (h.trans_le (surplus_le ..)) (by positivity)

public theorem surplus_add_le (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    surplus s (μ + ν) ≤ surplus s μ + surplus s ν := by
  rw [surplus, surplus, surplus, measureReal_add_apply]
  linarith [energy_add_le μ ν]

public theorem tendsto_surplus {ι : Type*} {l : Filter ι}
    {μ : ι → FiniteMeasure G} {ν : FiniteMeasure G} {s : ι → ℝ} {t : ℝ}
    (h : Tendsto μ l (𝓝 ν)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => surplus (s i) (μ i : Measure G)) l (𝓝 (surplus t (ν : Measure G))) :=
  (continuous_energy.tendsto ν |>.comp h).sub
    (hs.mul ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto ν |>.comp h))

@[expose] public def Proportional (μ ν : Measure G) : Prop :=
  ∃ c : ℝ≥0∞, μ = c • ν

namespace Proportional

variable {s} {μ ν σ : Measure G}

omit [BorelSpace G] in
public theorem surplus_zero (h : Proportional μ ν) (hs : surplus s ν = 0) :
    surplus s μ = 0 := by
  rcases h with ⟨c,rfl⟩
  rw [surplus_smul, hs, mul_zero]

public theorem part [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Proportional (μ + ν) σ)
    (hσ : surplus s σ = 0) (hμ : surplus s μ ≤ 0) (hν : surplus s ν ≤ 0) :
    Proportional μ σ := by
  have := h.surplus_zero hσ
  unfold surplus at this hμ hν
  rw [measureReal_add_apply] at this
  rcases h with ⟨c,hc⟩
  exact ⟨_, (energy_rigid _ _ (by linarith)).trans
    ((congrArg (_ • ·) hc).trans (smul_smul _ _ _))⟩

omit [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G] in
public theorem scale (h : Proportional μ ν) (hν : ν.real univ = 1) (s : Set G) :
    μ.real s = ν.real s * μ.real univ := by
  rcases h with ⟨c,rfl⟩
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul] at *
  rw [hν, mul_one, mul_comm]

end Proportional
end

omit [BorelSpace G] in
public theorem threshold {X : Type*} (μ : X → Measure G)
    (hf : ∀ x, IsFiniteMeasure (μ x)) (hn : ∃ x, 0 < (μ x).real univ) :
    ∃ s : ℝ, (∀ x, surplus s (μ x) ≤ 0) ∧ (∀ t < s, ∃ x, 0 < surplus t (μ x)) := by
  let S := (fun x => energy (μ x) / (μ x).real univ) '' {x | 0 < (μ x).real univ}
  have hb : BddAbove S := by
    use 2
    rintro _ ⟨x, hx, rfl⟩
    exact (div_le_iff₀ hx).mpr (energy_le _)
  refine ⟨sSup S, fun x => ?_, fun t ht => ?_⟩
  · by_contra! h
    exact not_lt_of_ge (le_csSup hb ⟨x, mass_pos h, rfl⟩)
      ((lt_div_iff₀ (mass_pos h)).mpr (sub_pos.mp h))
  obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_lt_of_lt_csSup (Nonempty.image _ hn) ht
  exact ⟨x, sub_pos.mpr ((lt_div_iff₀ hx).mp h)⟩

end OAI.NumberTheory.BSD.C06.Split
