module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum

/-!
# Hyperfinite sums: matrices, and sums of budgeted cardinality

This adds matrix versions of `RBd.hsum`, and a few wrappers
for paying the cardinality as a loss within budget.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Ultra Micro

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hr : GRel R b]
  {α : Hy (Type*)} [Testable α] {s : Family (Finset α)}
  {I J : Hy Type} {w : Family (Wt I)} {z : Family (Wt J)}
  {r : Hy ℝ}

include hr

namespace ADS.RM.RMB

variable {f : Family (α → MatOp I J)}

theorem hsum {p : Family (α → ℝ)}
    (h : ∀ i : Family α, Ev (i ∈ s) → RMB R w z (f i) (p i)) :
    RMB R w z (∑ i ∈ s, f i) (∑ i ∈ s, |p i|) := by
  simp only [RMB, MatOp.run_sum]
  exact RBd.hsum h

theorem hsum_const
    (h : ∀ i : Family α, Ev (i ∈ s) → RMB R w z (f i) r) :
    RMB R w z (∑ i ∈ s, f i) (s.card * r) := by
  simp only [RMB, MatOp.run_sum]
  exact RBd.hsum_const h

theorem hsum_card (hc : Nat.cast s.card ≲[b] 1)
    (h : ∀ i : Family α, Ev (i ∈ s) → RMB R w z (f i) r) :
    RMB R w z (∑ i ∈ s, f i) r :=
  (hsum_const h).trans (by simpa only [one_mul] using hc.mul (.refl r))

end ADS.RM.RMB

theorem Micro.RBall.hsum_card {f : Family (α → Arr I)}
    (hc : Nat.cast s.card ≲[b] 1)
    (h : ∀ i : Family α, Ev (i ∈ s) → RBall R w (f i) r) :
    RBall R w (∑ i ∈ s, f i) r :=
  (RBall.hsum_const h).trans (by simpa only [one_mul] using hc.mul (.refl r))

theorem Ultra.GRel.hsum_card {f : Family (α → ℝ)}
    (hc : Nat.cast s.card ≲[b] 1)
    (h : ∀ i : Family α, Ev (i ∈ s) → R (f i) r) :
    R (∑ i ∈ s, f i) r :=
  GRel.post (GRel.hsum_const h) (by simpa only [one_mul] using hc.mul (.refl r))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
