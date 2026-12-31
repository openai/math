module

public import OAI.LieTheory.Langlands.SmoothBasic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Left-invariant derivatives

Small core for differentiating Lie group representations.
-/

@[expose] public section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
variable [IsMatrixLie G] [IsMatrixLie H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open LieAlg

variable {f : G → E}

variable {g : G}

theorem IsCAt.leftD (h : IsCAt n f g) (hmn : m + 1 ≤ n) :
    IsCAt m (Langlands.leftD f) g := by
  refine ContDiffAt.fderiv (f := fun X Y => f (g * exp X * exp Y))
    ?_ contDiffAt_const hmn
  have hp : PlotAt n (fun z : LieAlg G × LieAlg G => g * exp z.1 * exp z.2) (0, 0) :=
    ((plotAt_coord g _).comp contDiffAt_fst).mul (plotAt_exp.comp contDiffAt_snd)
  exact IsCAt.comp_plotAt (f := f) (by simpa only [exp_zero, mul_one]) hp

theorem IsCAt.leftDeriv (h : IsCAt n f g) (hmn : m + 1 ≤ n) (X : LieAlg G) :
    IsCAt m (Langlands.leftDeriv X f) g :=
  ContDiffAt.clm_apply (h.leftD hmn) contDiffAt_const

theorem IsC.leftD (h : IsC n f) (hmn : m + 1 ≤ n) :
    IsC m (Langlands.leftD f) :=
  isC_iff_isCAt.mpr fun g => (h.isCAt g).leftD hmn

theorem IsC.leftDeriv (h : IsC n f) (hmn : m + 1 ≤ n) (X : LieAlg G) :
    IsC m (Langlands.leftDeriv X f) :=
  isC_iff_isCAt.mpr fun g => (h.isCAt g).leftDeriv hmn X

theorem IsC.smooth_leftDeriv (h : Smooth f) (X : LieAlg G) :
    Smooth (Langlands.leftDeriv X f) :=
  h.leftDeriv (by simp) X

omit [IsMatrixLie G] in
theorem IsCAt.hasDerivAt (h : IsCAt n f g) (hn : n ≠ 0) (X : LieAlg G) :
    HasDerivAt (fun t : ℝ => f (g * exp (t • X))) (Langlands.leftDeriv X f g) 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const X)
  unfold IsCAt at h
  refine HasFDerivAt.comp_hasDerivAt (l := fun Y => f (g * exp Y)) (l' := Langlands.leftD f g)
    _ ?_ hl
  rw [zero_smul]
  exact (h.differentiableAt hn).hasFDerivAt

end OAI.LieTheory.Langlands
