module

public import OAI.NumberTheory.Langlands.ED.Mix.Income
import Mathlib.Tactic.LinearCombination

/-!
# Balancing costs against the two-test total

Both mass and the sum of prices at the two signs are prescribed.
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

variable {κ : Type} [Fintype κ]

/-- Totals for a collection of events, given left and right mass and degree. -/
structure Totals (a d b e : ℝ) (u : κ → ℝ) (q : κ → Bool → ℝ) : Prop where
  mass : ∑ i, u i = a * b
  price : ∑ i, (q i false + q i true) = 2 * (a * e + d * b)

private theorem fair {p q : κ → ℝ} (h : ∀ i, p i ≤ q i) (sum : ∑ i, p i = ∑ i, q i)
    (i) : p i = q i := by
  by_contra ne
  exact (Finset.sum_lt_sum (fun i _ => h i)
    ⟨i, Finset.mem_univ _, (h i).lt_of_ne ne⟩).ne sum

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {g : Profile G}

theorem Totals.settle {a d b e P : ℝ} {u m : κ → ℝ} {q : κ → Bool → ℝ}
    {f : κ → Bool → TimeGroup G → ℝ}
    (sl : Totals (g.mass * a) (a * P + d * g.moment) b e m q)
    (co : ∀ i t, Continuous (f i t))
    (tr : ∀ z : TimeGroup G, Totals a (d * z.scale) b e u (fun i t => f i t z))
    (lim : ∀ i t, m i ≤ g.mass * u i ∧
      (m i = g.mass * u i → q i t ≤ u i * P + income g (f i t)))
    (i : κ) : m i = g.mass * u i ∧ ∀ t, q i t = u i * P + income g (f i t) := by
  have h j : m j = g.mass * u j := fair (fun i => (lim i false).1) (by
    rw [sl.mass, ← Finset.mul_sum, (tr 1).mass, mul_assoc]) j
  refine ⟨h i, ?_⟩
  have k j t := (lim j t).2 (h j)
  have goal := fair (fun j => add_le_add (k j false) (k j true))
  have run : ∑ j, (income g (f j false) + income g (f j true)) =
      2 * ((a * e) * g.mass + (d * g.moment) * b) := by
    simp_rw [← income_add g (co _ _) (co _ _)]
    rw [← income_sum _ (fun j z => f j false z + f j true z)
      (fun j => (co j false).add (co j true))]
    simp_rw [fun z => (tr z).price]
    have hc : Continuous (fun z : TimeGroup G => d * z.scale * b) :=
      (continuous_const.mul TimeGroup.continuous_scale).mul continuous_const
    rw [income_mul, income_add _ continuous_const hc, income_const,
      income_mul', income_mul, income_scale]
  specialize goal (by
    rw [sl.price, Finset.sum_add_distrib]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, (tr 1).mass]
    rw [Finset.sum_add_distrib] at run
    linear_combination -run) i
  rintro (_|_) <;> linarith [k i false, k i true]

end OAI.NumberTheory.Langlands.ED.Mix
