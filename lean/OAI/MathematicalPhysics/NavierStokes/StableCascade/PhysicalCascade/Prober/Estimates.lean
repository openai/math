module

public import OAI.Analysis.VectorCalculus.LieDerivative

/-!
# Smooth solenoidal test fields

A predicate for passive-field calculations in the residual estimates
(Papers IV, V), with operations under which the predicate is preserved.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober

open scoped Analysis.VectorCalculus.FastVector ContDiff

structure Safe (f : R3 → R3) : Prop where
  smooth : ContDiff ℝ ∞ f
  sol : coordDivergence f = 0

variable {f g : R3 → R3}

lemma Safe.diff (h : Safe f) (x) : DifferentiableAt ℝ f x :=
  h.smooth.differentiable (by simp) x

lemma Safe.two (h : Safe f) (x) : ContDiffAt ℝ 2 f x :=
  h.smooth.contDiffAt.of_le (by decide)

lemma Safe.zero : Safe 0 := ⟨contDiff_const, coordDivergence_op.zero⟩

lemma Safe.add (h : Safe f) (k : Safe g) : Safe (f + g) := by
  refine ⟨h.smooth.add k.smooth, funext fun x => ?_⟩
  rw [coordDivergence_op.add_pi (h.diff x) (k.diff x), h.sol, k.sol, Pi.zero_apply, add_zero]

lemma Safe.sub (h : Safe f) (k : Safe g) : Safe (f - g) := by
  refine ⟨h.smooth.sub k.smooth, funext fun x => ?_⟩
  rw [coordDivergence_op.sub_pi (h.diff x) (k.diff x), h.sol, k.sol, sub_self, Pi.zero_apply]

lemma Safe.smul (h : Safe f) (c : ℝ) : Safe (c • f) :=
  ⟨h.smooth.const_smul c, by rw [coordDivergence_op.const_smul_pi, h.sol, smul_zero]⟩

lemma Safe.curl (h : Safe f) : Safe (curl f) :=
  ⟨contDiff_curl h.smooth (by simp), funext fun x => coordDivergence_curl (h.two x)⟩

lemma Safe.lap (h : Safe f) : Safe (coordLaplacian f) := by
  refine ⟨contDiff_coordLaplacian h.smooth (by decide), funext fun x => ?_⟩
  rw [← coordDivergence_op.coordLaplacian_comm (h.smooth.contDiffAt.of_le (by decide)), h.sol, coordLaplacian_zero]

lemma Safe.lie (h : Safe f) (k : Safe g) : Safe (lieBracket f g) := by
  refine ⟨contDiff_trAdv (hu := h.smooth) lieBracket_op k.smooth (by simp), funext fun x => ?_⟩
  rw [coordDivergence_lieBracket (h.two x) (k.two x), h.sol, k.sol]
  simp

end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober
