module

public import OAI.Logic.Langlands.PathInternal
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import OAI.NumberTheory.Langlands.UFrame.Saturation
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Interval.Finset.Nat

/-!
# Uniform closure of internal families in metric ultralimits
-/

public section

namespace OAI.Logic.Langlands.PathInternal

open NumberTheory.Langlands

open Filter NNReal
open scoped Topology

variable {I : Type*} {M X : I → Type*} {Z : Type*}
variable [∀ i, Nonempty (M i)] [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Z]
variable {Rep : (∀ i, X i) → Z → Prop}

/-- Uniform approximation preserves internality, given some typical properties
of metric ultralimits:

* `rep`: every `z` has a representative;
* `dst`: the scaled distance converges;
* `maint`: scaled distance tending to zero preserves representatives. -/
theorem of_approx (U : UFrame I) [U.CI] (scale : I → ℝ≥0)
    (rep : ∀ z, ∃ a, Rep a z)
    (dst : ∀ {a z b w}, Rep a z → Rep b w →
      Tendsto (fun i => scale i * dist (a i) (b i)) U.f (𝓝 (dist z w)))
    (maint : ∀ {a z b}, Rep a z →
      Tendsto (fun i => scale i * dist (b i) (a i)) U.f (𝓝 0) → Rep b z)
    {x : (∀ i, M i) → Z}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ y, PathInternal Rep y ∧ ∀ s, dist (y s) (x s) < ε) :
    PathInternal Rep x := by
  obtain ⟨ε, hanti, hε, hlim⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ) < 1 from zero_lt_one)
  choose y hy hxy using fun n => approx (ε n) (hε n).1
  choose b hb using hy
  have pair (m : ℕ) : ∀ᶠ i in U.f, ∀ n ≤ m, ∀ t,
      scale i * dist (b m i t) (b n i t) < 2 * ε n := by
    apply (eventually_all_finite (Set.finite_Iic m)).mpr
    intro n hn
    apply U.eventually_forall.mpr
    intro s
    apply (dst (hb m s) (hb n s)).eventually (gt_mem_nhds ?_)
    apply lt_of_le_of_lt (dist_triangle_right _ _ (x s))
    rw [two_mul]
    exact add_lt_add ((hxy m s).trans_le (hanti.antitone hn)) (hxy n s)
  obtain ⟨f, hf, hf'⟩ := U.diagonal pair
  refine ⟨fun i => b (f i) i, fun s => ?_⟩
  obtain ⟨a, ha⟩ := rep (x s)
  apply maint ha
  rw [tendsto_order]
  constructor
  · intro _ hδ
    exact Eventually.of_forall fun _ => lt_of_lt_of_le hδ
      (mul_nonneg (scale _).coe_nonneg dist_nonneg)
  intro δ hδ
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show 0 < δ / 3 by linarith))).exists
  filter_upwards [(dst (hb n s) ha).eventually (gt_mem_nhds (hxy n s)), hf', tendsto_atTop.mp hf n]
    with i h₁ h₂ h₃
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (dist_triangle _ (b n i (s i)) _) (scale _).coe_nonneg)
  rw [mul_add]
  refine lt_trans (add_lt_add (h₂ _ le_rfl _ h₃ (s i)) h₁) ?_
  change ε n < δ / 3 at hn
  linarith

end OAI.Logic.Langlands.PathInternal
