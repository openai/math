module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Average
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Density

/-!
# Totals on a Fold tree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {ι : Type} {R : Arith}

def Fold.total (t : Fold ι) (f : ι → ℝ) : ℝ :=
  ∑ p, f (t.label p)

theorem Fold.total_leaf (i : ι) (f : ι → ℝ) :
    (Fold.leaf i).total f = f i := by
  change ∑ _ : Unit, f i = _
  simp

theorem Fold.total_pair (s t : Fold ι) (f : ι → ℝ) :
    (Fold.pair s t).total f = s.total f + t.total f :=
  Fintype.sum_sum_type (fun p : s.Path ⊕ t.Path => f ((s.pair t).label p))

theorem Avg.Valid.total {a : Avg R ι} (ha : a.Valid) (f : ι → ℝ) :
    a.tree.total (fun i => a.ribbon.rank * f i) = avgReal f := by
  have := a.finite
  let := Fintype.ofFinite ι
  let e : a.tree.Path ≃ ι := Equiv.ofBijective _ a.bijective
  rw [Fold.total, ← Finset.mul_sum, ha.rank, avgReal.eq_sum]
  rw [show ∑ p, f (a.tree.label p) = ∑ i, f i from Equiv.sum_comp e f]
  exact one_div_mul_eq_div _ _

theorem Avg.Valid.total_eq {a : Avg R ι} (ha : a.Valid) {g : ι → ℝ} (f : ι → ℝ)
    (h : ∀ i, g i = a.ribbon.rank * f i) : a.tree.total g = avgReal f := by
  rw [funext h, ha.total]

theorem avgReal.perm [Finite ι] (σ : Equiv.Perm ι) (f : ι → ℝ) :
    avgReal (fun i => f (σ i)) = avgReal f := by
  let := Fintype.ofFinite ι
  rw [eq_sum, eq_sum, Equiv.sum_comp σ f]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
