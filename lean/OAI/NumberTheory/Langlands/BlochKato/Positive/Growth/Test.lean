module

public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Scale.Shadow

/-!
# The two-scale test

Abstract growth lower bound obstruction for P9.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

open Filter Topology
open scoped Classical

variable {V I : Type*}

/-! ### Weighted sums -/

theorem norm_weighted_sum (μ : V → ℝ) (hμ : ∀ v, 0 ≤ μ v)
    (s : Finset V) {f : V → ℂ} {C : ℝ} (h : ∀ v ∈ s, ‖f v‖ ≤ C) :
    ‖∑ v ∈ s, (μ v : ℂ) * f v‖ ≤ (∑ v ∈ s, μ v) * C := by
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le s fun v hv => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ v)]
  exact mul_le_mul_of_nonneg_left (h v hv) (hμ v)

theorem choose_sequence {P : ℕ → V → Prop} (h : ∀ᶠ j in U, ∃ v, P j v) :
    ∃ x : ℕ → V, ∀ᶠ j in U, P j (x j) := by
  obtain ⟨_, v, _⟩ := h.exists
  refine ⟨fun j => if hv : ∃ v, P j v then hv.choose else v, ?_⟩
  filter_upwards [h] with j hj
  simpa only [dite_eq_left hj] using hj.choose_spec

private theorem uniform {s : ℕ → Finset V} {P : ℕ → V → Prop}
    (h : ∀ x : ℕ → V, (∀ᶠ j in U, x j ∈ s j) → ∀ᶠ j in U, P j (x j)) :
    ∀ᶠ j in U, ∀ v ∈ s j, P j v := by
  by_contra he
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at he
  push Not at he
  obtain ⟨x, hx⟩ := choose_sequence he
  obtain ⟨_, ⟨_, h₁⟩, h₂⟩ :=
    (hx.and (h x (hx.mono fun _ => And.left))).exists
  exact h₁ h₂

private theorem weighted_zero {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v)
    {s : ℕ → Finset V} (mass : ∀ᶠ j in U, ∑ v ∈ s j, μ v ≤ 2)
    {f : ℕ → V → ℂ}
    (h : ∀ x : ℕ → V, (∀ᶠ j in U, x j ∈ s j) → Tendsto (fun j => f j (x j)) U (𝓝 0)) :
    Tendsto (fun j => ∑ v ∈ s j, (μ v : ℂ) * f j v) U (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε / 3 := by positivity
  have bound : ∀ᶠ j in U, ∀ v ∈ s j, ‖f j v‖ ≤ ε / 3 := by
    apply uniform
    intro x hx
    filter_upwards [Metric.tendsto_nhds.mp (h x hx) _ he'] with j hj
    exact le_of_lt (by simpa using hj)
  filter_upwards [mass, bound] with j hj hb
  rw [dist_zero_right]
  refine (norm_weighted_sum μ hμ _ hb).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right hj he'.le).trans_lt ?_
  linarith

/-! ### The obstruction -/

variable {p : ℕ} [Fact p.Prime] [Fintype I]

/-- Test at scale D for one of the top columns r.
Think D = log size of primes used in the test. -/
structure Test (ι : QpBar p ≃+* ℂ) (μ : V → ℝ)
    (top : I → Prop) (w : I → ℕ → Cp p) (B D : Scale) (r : I) where
  S : ℕ → Finset V
  f : I → ℕ → V → QpBar p
  dual : V → ℂ
  mass : ∀ᶠ j in U, ∑ v ∈ S j, μ v ≤ 2
  light : ∀ x : ℕ → V, (∀ᶠ j in U, x j ∈ S j) → ∀ i, B.Light (fun j => f i j (x j))
  approx : ∀ x : ℕ → V, (∀ᶠ j in U, x j ∈ S j) →
    B.Tiny (fun j => ∑ i, algebraMap (QpBar p) (Cp p) (f i j (x j)) * w i j)
  top_limit : ∀ i, top i →
    Tendsto (fun j => ∑ v ∈ S j, (μ v : ℂ) * (ι (f i j v) * dual v))
      U (𝓝 (if i = r then 1 else 0))
  lower : ∀ x : ℕ → V, (∀ᶠ j in U, x j ∈ S j) → ∀ i, ¬ top i →
    D.Tiny (fun j => ι (f i j (x j)) * dual (x j))

private theorem exists_max (top : I → Prop) {i₀ : I} (hi : top i₀)
    (y : I → ℕ → ℂ) (hy : ∀ᶠ j in U, y i₀ j = 1) :
    ∃ r, top r ∧ (∀ᶠ j in U, 1 ≤ ‖y r j‖) ∧
      ∀ᶠ j in U, ∀ i, top i → ‖y i j‖ ≤ ‖y r j‖ := by
  let s := Finset.univ.filter top
  have h : ∀ᶠ j in U, ∃ r, top r ∧ ∀ i, top i → ‖y i j‖ ≤ ‖y r j‖ :=
    Eventually.of_forall fun j => by
      simpa [s] using s.exists_max_image (fun i => ‖y i j‖) ⟨i₀, by simp [s, hi]⟩
  obtain ⟨r, hr⟩ := frequently_exists.mp h.frequently
  rw [Ultrafilter.frequently_iff_eventually, eventually_and] at hr
  refine ⟨r, eventually_const.mp hr.1, ?_, hr.2⟩
  filter_upwards [hr.2, hy] with j hj hy
  simpa [hy] using hj i₀ hi

/-- Abstract obstruction to approximation using two scales.
At the large scale B, transfer all good relations. Then at suitably
chosen smaller scale D, take the moment against one top column. -/
theorem obstruction (ι : QpBar p ≃+* ℂ) (μ : V → ℝ) (hμ : ∀ v, 0 ≤ μ v)
    (top : I → Prop) (w : I → ℕ → Cp p)
    {i₀ : I} (hi : top i₀) {z : Cp p} (hz : z ≠ 0) (hw : w i₀ = fun _ => z)
    {B : Scale} {a : ℕ → ℝ} (ha : B.Low a)
    (tests : ∀ D : Scale, B.Low D → D.Low a →
      ∀ r, top r → Nonempty (Test ι μ top w B D r)) :
    False := by
  obtain ⟨y, hy, hy₀, transfer⟩ := B.exists_shadow ι w i₀ hz hw
  obtain ⟨D, d, da, sy⟩ := Scale.interpolate_slow ha hy
  obtain ⟨r, hr, ge, greatest⟩ := exists_max top hi y hy₀
  obtain ⟨t⟩ := tests D d da r hr
  -- The transferred relation holds at every sample.
  have row : ∀ᶠ j in U, ∀ v ∈ t.S j, ∑ i, ι (t.f i j v) * y i j = 0 := by
    apply uniform
    intro x hx
    exact transfer _ (t.light x hx) (t.approx x hx)
  -- Normalize.
  let c (i j) := y i j / y r j
  have sc (i) : D.Slow (c i) := (sy i).mono (ge.mono fun j hj => by
    simp only [c, norm_div]
    exact div_le_self (norm_nonneg _) hj)
  let m (i j) := ∑ v ∈ t.S j, (μ v : ℂ) * (ι (t.f i j v) * t.dual v)
  have col (i) :
      Tendsto (fun j => c i j * m i j) U (𝓝 (if i = r then 1 else 0)) := by
    by_cases h : top i
    · have H : Tendsto (m i) U _ := t.top_limit i h
      by_cases e : i = r
      · subst i
        exact H.congr' (ge.mono fun j hj => by
          have hn : y r j ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hj)
          simp [c, hn])
      rw [ite_eq_right e] at H ⊢
      refine squeeze_zero_norm' (a := fun j => ‖m i j‖) ?_ (by simpa using H.norm)
      filter_upwards [ge, greatest] with j hj gj
      rw [norm_mul, show c i j = _ / _ from rfl, norm_div]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (one_pos.trans_le hj)).mpr (gj i h))
    · rw [ite_eq_right (show i ≠ r from fun e => h (e ▸ hr))]
      have H := weighted_zero hμ t.mass (f := fun j v =>
          c i j * (ι (t.f i j v) * t.dual v))
        (fun x hx => ((sc i).mul_tiny (t.lower x hx i h)).limit)
      refine H.congr fun j => ?_
      simp_rw [m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have lim : Tendsto (fun j => ∑ i, c i j * m i j) U (𝓝 1) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => col i)
  have zero : Tendsto (fun j => ∑ i, c i j * m i j) U (𝓝 0) := by
    refine tendsto_const_nhds.congr' (row.mono fun j hj => ?_)
    simp only [m, Finset.mul_sum]
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_eq_zero fun v hv => ?_
    calc
      _ = (μ v * t.dual v / y r j) * ∑ i, ι (t.f i j v) * y i j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [c]
        ring
      _ = 0 := by rw [hj v hv, mul_zero]
  exact one_ne_zero (tendsto_nhds_unique lim zero)

end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
