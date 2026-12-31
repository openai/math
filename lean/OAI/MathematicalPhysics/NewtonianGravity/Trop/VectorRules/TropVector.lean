module

public import OAI.MathematicalPhysics.NewtonianGravity.Ul.Vector
public import OAI.MathematicalPhysics.NewtonianGravity.Trop.Tactic

/-!
# Ultravector estimates for `trop`

Global extension rules for `un` (norm), `inn`, `uwedge`, `sqrt`, `std`
(standard constants).

In particular `trop` can reason about the norms of sums and differences
(to within a factor of two as in `OAI.MathematicalPhysics.NewtonianGravity.Trop.Triangle`), scalar multiples,
and (only upper bounds) inner products and wedges. The tactic still
doesn't recognize vector equations; feed e.g. `congrArg un h` for a
vector identity. And it's still syntactic (for example, treats `un (x - y)`
and `un (y - x)` separately).

`trop` can also reason about `Ul.sqrt`, and knows that any standard real
`std x` has bounded size, and if nonzero is also bounded away from zero.
Supply signs explicitly (e.g. `0 < std x` not `0 < x`).
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules

open Ul
variable [World] {E F : Type*} {d : ℕ}

@[trop_rule] lemma nonneg [SeminormedAddCommGroup E] (x : Ul E) :
    Rule (un x) (0 ≤ un x) :=
  un_nonneg x

@[trop_rule] lemma real (x : Ul ℝ) :
    Rule (un x) (un x = |x|) :=
  un_real x

@[trop_rule] lemma std_norm [Norm E] (x : E) :
    Rule (un (std x)) (un (std x) = std ‖x‖) :=
  un_std x

@[trop_rule] lemma zero [SeminormedAddCommGroup E] :
    Rule (un (0 : Ul E)) (un (0 : Ul E) = 0) :=
  un_zero

@[trop_rule] lemma neg [SeminormedAddCommGroup E] (x : Ul E) :
    Rule (un (-x)) (un (-x) = un x) :=
  un_neg x

@[trop_rule] lemma add [SeminormedAddCommGroup E] (x y : Ul E) :
    Rule (un (x + y)) (Triangle (un x) (un y) (un (x + y))) := by
  refine ⟨⟨un_nonneg _, un_nonneg _, un_nonneg _⟩, ?_, ?_, un_add_le ..⟩
  · rw [add_comm (un y)]
    simpa only [add_sub_cancel_right] using un_sub_le (x + y) y
  · simpa only [add_sub_cancel_left] using un_sub_le (x + y) x

@[trop_rule] lemma sub [SeminormedAddCommGroup E] (x y : Ul E) :
    Rule (un (x - y)) (Triangle (un x) (un y) (un (x - y))) := by
  change Triangle ..
  simpa only [Rule, un_neg, sub_eq_add_neg] using add x (-y)

@[trop_rule] lemma smul [SeminormedAddCommGroup E] [NormedSpace ℝ E] (c : Ul ℝ) (x : Ul E) :
    Rule (un (c • x)) (un (c • x) = |c| * un x) :=
  un_smul ..

@[trop_rule] lemma pair_norm [Norm E] [Norm F] (x : Ul E) (y : Ul F) :
    Rule (un (pair x y)) (un (pair x y) = max (un x) (un y)) :=
  un_pair ..

@[trop_rule] lemma inner_bound [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : Ul E) :
    Rule (inn x y) (|inn x y| ≤ un x * un y) :=
  inn_abs_le ..

@[trop_rule] lemma wedge_bound (x y : Ul (V d)) :
    Rule (un (uwedge x y)) (un (uwedge x y) ≤ un x * un y) :=
  un_uwedge_le ..

open scoped Gauge

@[trop_rule] lemma std_bounds (x : ℝ) :
    Rule (std x) (std x ≼⟦⊥⟧ 1 ∧ (std x ≠ 0 → 1 ≼⟦⊥⟧ std x)) := by
  constructor
  · obtain ⟨n, hn⟩ := exists_nat_ge |x|
    refine Gauge.bot_le_iff.mpr ⟨n, ?_⟩
    transfer
    rw [abs_one, mul_one]
    exact hn
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_ge (1 / |x|)
    refine Gauge.bot_le_iff.mpr ⟨n, ?_⟩
    transfer [h]
    intro hx
    rw [abs_one]
    exact (div_le_iff₀ (abs_pos.mpr hx)).mp hn

@[trop_rule] lemma sqrt_eq (x : Ul ℝ) :
    Rule (sqrt x) (0 ≤ sqrt x ∧ sqrt x ^ 2 = max x 0) := by
  unfold Rule
  transfer
  exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt'⟩

end OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules
