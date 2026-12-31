module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Scale
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Stripping homogeneous convex prices

Paper 1 measurements:K needs a limit rule to retain positive homogeneity once
scale costs have been subtracted. We only compute *increments*, without ever
specifying the linear cost on each scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

open Filter
open scoped Topology

namespace Scale

/-- A price with nonnegative auxiliary parameter and signed scale parameters. -/
structure Cold (f : Scale → ℝ → ℝ) : Prop where
  mul_nonneg : ∀ s {x c}, 0 ≤ x → 0 ≤ c → f (c • s) (c * x) = c * f s x
  add_le : ∀ s t {x y}, 0 ≤ x → 0 ≤ y → f (s + t) (x + y) ≤ f s x + f t y
  lower : ∀ {x}, 0 ≤ x → ∃ L : ℝ, ∀ s, L ≤ f s x - f s 0

variable {f : Scale → ℝ → ℝ}

lemma Cold.zero (h : Cold f) : f 0 0 = 0 := by
  simpa using h.mul_nonneg 0 le_rfl le_rfl
lemma Cold.mul_zero (h : Cold f) (s) {t} (ht : 0 ≤ t) : f (t • s) 0 = t * f s 0 := by
  simpa using h.mul_nonneg s le_rfl ht

private def strip (f : Scale → ℝ → ℝ) (w s : Scale) (x : ℝ) : ℝ :=
  limUnder atTop fun t : ℝ => f (t • w + s) x - f (t • w) 0


private lemma tendsto_strip (h : Cold f) (w s) {x} (hx : 0 ≤ x) :
    Tendsto (fun t : ℝ => f (t • w + s) x - f (t • w) 0) atTop (𝓝 (strip f w s x)) := by
  apply tendsto_nhds_limUnder
  let g t := f (t • w + s) x - t * f w 0
  have anti : Antitone g := by
    intro t u htu
    have he := h.add_le (t • w + s) ((u-t) • w) hx le_rfl
    rw [add_zero, h.mul_zero _ (sub_nonneg.mpr htu),
        show t • w + s + (u-t) • w = u • w + s by module] at he
    dsimp [g]
    linarith
  have lower : BddBelow (Set.range g) := by
    obtain ⟨L, hL⟩ := h.lower hx
    refine ⟨L - f (-s) 0, ?_⟩
    rintro _ ⟨t, rfl⟩
    apply le_trans _ (anti (le_max_right 0 t))
    generalize hu : max 0 t = u
    have hu' : 0 ≤ u := hu ▸ le_max_left ..
    have he := h.add_le (u • w + s) (-s) le_rfl le_rfl
    rw [add_neg_cancel_right, add_zero, h.mul_zero w hu'] at he
    dsimp [g]
    linarith [hL (u • w + s)]
  refine ⟨_, (tendsto_atTop_ciInf anti lower).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [g, h.mul_zero _ ht]


private lemma strip_cold (h : Cold f) (w) : Cold (strip f w) where
  lower hx := by
    obtain ⟨L, hL⟩ := h.lower hx
    refine ⟨L, fun s => ?_⟩
    apply ge_of_tendsto ((tendsto_strip h w s hx).sub (tendsto_strip h w s le_rfl))
    filter_upwards with t
    linarith [hL (t • w + s)]
  mul_nonneg s {x c} hx hc := by
    rcases hc.eq_or_lt with rfl|hc'
    · rw [zero_smul, zero_mul, zero_mul]
      apply tendsto_nhds_unique (tendsto_strip h w 0 le_rfl)
      simp
    · have ht : Tendsto (fun t => c * t) atTop atTop := tendsto_id.const_mul_atTop hc'
      apply tendsto_nhds_unique ((tendsto_strip h w (c • s) (mul_nonneg hc hx)).comp ht)
      refine ((tendsto_strip h w s hx).const_mul c).congr (fun t => ?_)
      rw [Function.comp_apply]
      rw [mul_smul, ← smul_add, h.mul_zero _ hc, h.mul_nonneg _ hx hc, mul_sub]
  add_le s t {x y} hx hy := by
    have ht : Tendsto (fun t => (2 : ℝ) * t) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
    apply le_of_tendsto_of_tendsto ((tendsto_strip h w _ (add_nonneg hx hy)).comp ht)
      ((tendsto_strip h w s hx).add (tendsto_strip h w t hy))
    filter_upwards with a
    dsimp
    have he := h.add_le (a • w + s) (a • w + t) hx hy
    rw [add_add_add_comm] at he
    rw [mul_smul, h.mul_zero _ (by norm_num), two_smul ℝ]
    linarith


private theorem after (h : Cold f) (n : ℕ) :
    ∃ g, Cold g ∧ ∀ s {x}, 0 ≤ x →
      Tendsto (fun r => f (r + s) x - f r 0) (level n) (𝓝 (g s x)) := by
  induction n with
  | zero =>
    refine ⟨f, h, ?_⟩
    intro s x _
    rw [level]
    intro S hS
    change f (0+s) x - f 0 0 ∈ S
    simpa [h.zero] using mem_of_mem_nhds hS
  | succ n ih =>
    obtain ⟨g, hg, ht⟩ := ih
    let w := axis n
    refine ⟨strip g w, strip_cold hg w, ?_⟩
    intro s x hx
    rw [level]
    intro S hS
    have castAt : Tendsto (fun k : ℕ => (k : ℝ)) free atTop :=
      tendsto_natCast_atTop_atTop.mono_left Scale.free_le_atTop
    change ∀ᶠ (k : ℕ) in (free : Filter ℕ), ∀ᶠ r in (level n : Filter Scale),
      f (r + (k : ℝ) • w + s) x - f (r + (k : ℝ) • w) 0 ∈ S
    have outer : ∀ᶠ (k : ℕ) in (free : Filter ℕ),
        S ∈ 𝓝 (g ((k : ℝ) • w + s) x - g ((k : ℝ) • w) 0) :=
      ((tendsto_strip hg w s hx).comp castAt) (eventually_eventually_nhds.mpr hS)
    filter_upwards [outer] with k hk
    have t := (ht ((k : ℝ) • w + s) hx).sub (ht ((k : ℝ) • w) le_rfl)
    filter_upwards [t hk] with r hr
    simpa [add_assoc] using hr


/-- The auxiliary cost tends to a linear slope after stripping. -/
theorem Cold.exists_slope (h : Cold f) {n} (hn : Uses n f) :
    ∃ e : ℝ, ∀ {x}, 0 ≤ x → Tendsto (fun s => f s x - f s 0) lex (𝓝 (x * e)) := by
  obtain ⟨g, hg, ht⟩ := after h n
  refine ⟨g 0 1, ?_⟩
  intro x hx
  have he := hg.mul_nonneg 0 (show 0 ≤ (1 : ℝ) from zero_le_one) hx
  rw [smul_zero, mul_one] at he
  have t : Tendsto (fun s => f s x - f s 0) (level n) (𝓝 (x * g 0 1)) := by
    simpa [he] using ht 0 hx
  intro S hS
  exact (eventually_lex (n := n) (P := fun r => f r x - f r 0 ∈ S)
    (fun _ _ e => by dsimp; rw [hn e])).mpr (t hS)

end Scale

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
