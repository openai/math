module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Mixed big-oh / little-oh estimates in normed spaces -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel

set_option autoImplicit false

public section

open SmoothBranching.Ultra

variable {a b : Bool} {s t : Hy ℝ} {ι : Type*}

/-- Multiplying estimates. Either factor may supply the little-oh. -/
theorem mul {x y : Hy ℝ} (h : x ≲{a} s) (g : y ≲{b} t) : x*y ≲{a||b} s*t := by
  cases a
  · simpa only [Bool.false_or] using Rel.mul_right h.bound g
  · exact Rel.mul_left h g.bound

theorem sum {f : Hy (ι → ℝ)} {I : Finset ι}
    (h : ∀ i ∈ I, f i ≲{b} s) : ∑ i ∈ I, f i ≲{b} s := by
  cases b
  · exact Bound.sum h
  · exact Little.sum h

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {x y : Hy E} {z : Hy F}

theorem norm_le (h : Ev (‖x‖ ≤ s)) (g : s ≲{b} t) : ‖x‖ ≲{b} t :=
  Rel.pre (.of_le (.of_forall (norm_nonneg _)) h) g

theorem norm_evEq (h : Ev (x = y)) (g : ‖y‖ ≲{b} s) : ‖x‖ ≲{b} s :=
  Rel.pre (.of_ev_eq (h.mono (congrArg norm))) g

theorem norm_zero : ‖(0:E)‖ ≲{b} s := by
  simpa only [_root_.norm_zero] using (Rel.zero (b := b) (x := s))

theorem norm_neg (h : ‖x‖ ≲{b} s) : ‖-x‖ ≲{b} s := by
  simpa only [_root_.norm_neg]

theorem norm_add (h : ‖x‖ ≲{b} s) (g : ‖y‖ ≲{b} s) : ‖x+y‖ ≲{b} s :=
  norm_le (.of_forall (norm_add_le _ _)) (Rel.add h g)

theorem norm_sub (h : ‖x‖ ≲{b} s) (g : ‖y‖ ≲{b} s) : ‖x-y‖ ≲{b} s :=
  norm_le (.of_forall (norm_sub_le _ _)) (Rel.add h g)

theorem norm_pair (h : ‖x‖ ≲{b} s) (g : ‖z‖ ≲{b} s) : ‖(x,z)‖ ≲{b} s :=
  norm_le (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _)))) (Rel.add h g)

theorem norm_sum {f : Hy (ι → E)} {I : Finset ι}
    (h : ∀ i ∈ I, ‖f i‖ ≲{b} s) : ‖∑ i ∈ I, f i‖ ≲{b} s :=
  norm_le (.of_forall (norm_sum_le _ _)) (Rel.sum h)

theorem norm_pi [Fintype ι] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    {f : Hy (∀ i, H i)} (h : ∀ i, ‖f i‖ ≲{b} s) : ‖f‖ ≲{b} s := by
  refine norm_le (.of_forall ?_) (Rel.sum (I := Finset.univ) fun i _ ↦ h i)
  intro _
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
  exact fun i ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

theorem norm_smul {r : Hy ℝ} (h : ‖r‖*‖x‖ ≲{b} s) : ‖r • x‖ ≲{b} s :=
  norm_le (.of_forall (norm_smul_le _ _)) h

theorem norm_eval {L : Hy (E →L[ℝ] F)} (h : ‖L‖*‖x‖ ≲{b} s) : ‖L x‖ ≲{b} s :=
  norm_le (.of_forall (L.le_opNorm _)) h

theorem norm_map (L : E →L[ℝ] F) (h : ‖x‖ ≲{b} s) : ‖L x‖ ≲{b} s :=
  norm_eval (Rel.pre (.const_mul _ .rfl) h)

theorem norm_bilin (B : E →L[ℝ] F →L[ℝ] G)
    (h : ‖x‖*‖z‖ ≲{b} s) : ‖B x z‖ ≲{b} s :=
  norm_le (.of_forall ((B.le_opNorm₂ _ _).trans (mul_assoc ..).le))
    (Rel.pre (.const_mul _ .rfl) h)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel
