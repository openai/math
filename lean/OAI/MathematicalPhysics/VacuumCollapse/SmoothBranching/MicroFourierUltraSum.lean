module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs

/-!
# Hyperfinite sums in asymptotic estimates

Bounds `GBound`, `RBall`, `RBd` can be summed, paying the sum of
absolute values. As usual, bounds may use `b.Bound` or `b.Little`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Ultra Micro

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hr : GRel R b]
variable {J : Hy (Type*)} [Testable J]
  {s : Family (Finset J)} {w : Family (J → ℝ)} {r : Hy ℝ}

include hr

namespace Ultra.EvValid

variable {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
variable {p : Family (Gauge E)} (hp : EvValid p) {f : Family (J → E)}

include hp

theorem hsum (h : ∀ j : Family J, Ev (j ∈ s) → GBound R p (f j) (w j)) :
    GBound R p (∑ j ∈ s, f j) (∑ j ∈ s, |w j|) := by
  rcases Testable.cases' (ι := J) with hJ | hJ
  · obtain ⟨C, hC, _, h⟩ := hp.uniform (fun j => j ∈ s) f w h
    refine ⟨C * (∑ j ∈ s, |w j|), ?_, ?_⟩
    · filter_upwards [hp, h] with i hp h
      rw [Finset.mul_sum]
      exact hp.sum h
    · simpa only [one_mul] using GRel.mul_left hC (Budget.Bound.refl (∑ j ∈ s, |w j|))
  · refine hp.zero.congr ?_
    exact hJ.mono fun _ => (Finset.sum_eq_zero fun j _ => isEmptyElim j).symm

theorem hsum_const (h : ∀ j : Family J, Ev (j ∈ s) → GBound R p (f j) r) :
    GBound R p (∑ j ∈ s, f j) (s.card * r) := by
  refine (hp.hsum (w := fun _ => r) h).trans_base ?_
  simpa only [Finset.sum_const, nsmul_eq_mul, abs_mul, Nat.abs_cast] using
    (abs_same (s.card * r)).1

end Ultra.EvValid

namespace Ultra.GRel

private theorem real_hsum {f : Family (J → ℝ)}
    (h : ∀ j : Family J, Ev (j ∈ s) → R (f j) (w j)) :
    R ‖∑ j ∈ s, f j‖ (∑ j ∈ s, |w j|) := by
  have hp : EvValid (Gauge.ofNorm (E := ℝ)) := .of_forall Gauge.ofNorm_valid
  obtain ⟨a, ha, h⟩ := hp.hsum (R := R) (s := s) (w := w) (f := f)
    (fun j hj => ⟨_, .of_forall le_rfl, GRel.abs (h j hj)⟩)
  exact GRel.pre (b.of_bound (.of_le (.of_forall (norm_nonneg _)) ha)) h

theorem hsum {f : Family (J → ℝ)}
    (h : ∀ j : Family J, Ev (j ∈ s) → R (f j) (w j)) :
    R (∑ j ∈ s, f j) (∑ j ∈ s, |w j|) :=
  GRel.pre (b.of_bound (abs_same _).2) (real_hsum h)

theorem hsum_const {f : Family (J → ℝ)}
    (h : ∀ j : Family J, Ev (j ∈ s) → R (f j) r) :
    R (∑ j ∈ s, f j) (s.card * r) := by
  refine GRel.post (hsum (w := fun _ => r) h) (b.of_bound ?_)
  simpa only [Finset.sum_const, nsmul_eq_mul, abs_mul, Nat.abs_cast] using
    (abs_same (s.card * r)).1

variable {E : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup E]
variable {f : Family (J → E)}

theorem norm_hsum (h : ∀ j : Family J, Ev (j ∈ s) → R ‖f j‖ (w j)) :
    R ‖∑ j ∈ s, f j‖ (∑ j ∈ s, |w j|) :=
  GRel.pre (b.of_bound (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sum_le _ _)))) (hsum (f := fun j => ‖f j‖) h)

theorem norm_hsum_const (h : ∀ j : Family J, Ev (j ∈ s) → R ‖f j‖ r) :
    R ‖∑ j ∈ s, f j‖ (s.card * r) :=
  GRel.pre (b.of_bound (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sum_le _ _)))) (hsum_const (f := fun j => ‖f j‖) h)

end Ultra.GRel

namespace Micro

variable {X Y : Hy Type} {v : Family (Wt X)} {z : Family (Wt Y)}

theorem RBall.hsum {f : Family (J → Arr X)}
    (h : ∀ j : Family J, Ev (j ∈ s) → RBall R v (f j) (w j)) :
    RBall R v (∑ j ∈ s, f j) (∑ j ∈ s, |w j|) :=
  (wg_evValid v).hsum h

theorem RBall.hsum_const {f : Family (J → Arr X)}
    (h : ∀ j : Family J, Ev (j ∈ s) → RBall R v (f j) r) :
    RBall R v (∑ j ∈ s, f j) (s.card * r) :=
  (wg_evValid v).hsum_const h

theorem RBd.hsum {f : Family (J → Op X Y)}
    (h : ∀ j : Family J, Ev (j ∈ s) → RBd R v z (f j) (w j)) :
    RBd R v z (∑ j ∈ s, f j) (∑ j ∈ s, |w j|) :=
  (opGauge_evValid v z).hsum h

theorem RBd.hsum_const {f : Family (J → Op X Y)}
    (h : ∀ j : Family J, Ev (j ∈ s) → RBd R v z (f j) r) :
    RBd R v z (∑ j ∈ s, f j) (s.card * r) :=
  (opGauge_evValid v z).hsum_const h

end Micro

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
