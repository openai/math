module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnLinear
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness of the spin action -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open scoped ContDiff

section
open Module

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

public lemma cd_clm {x : E} {k : ℕ∞ω} {f : E → F →L[ℝ] G}
    (h : ∀ v, ContDiffAt ℝ k (fun y => f y v) x) : ContDiffAt ℝ k f x := by
  -- Pointwise version of Mathlib's contDiffOn_clm_apply.
  let e : F ≃L[ℝ] (Fin (finrank ℝ F) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let T := (e.arrowCongr (ContinuousLinearEquiv.refl ℝ G)).trans
    (ContinuousLinearEquiv.piRing _)
  have ht : ContDiffAt ℝ k (T ∘ f) x := contDiffAt_pi.mpr (fun _ => h _)
  simpa [Function.comp_def] using T.symm.contDiff.contDiffAt.comp x ht
end

variable {n : ℕ∞ω} {d : ℂ}

public lemma contDiffAt_rot_pow (k : ℤ) (hd : d ≠ 0) :
    ContDiffAt ℝ n (fun x => rot x ^ k) d := by
  have h : ContDiffAt ℝ n rot d := contDiffAt_rot hd
  cases k with
  | ofNat m => exact h.pow m
  | negSucc m => exact (h.pow (m+1)).inv (pow_ne_zero _ (rot_ne_zero hd))

public lemma Conn.contDiffAt_turnL (hd : d ≠ 0) : ContDiffAt ℝ n Conn.turnL d := by
  refine cd_clm fun s => ?_
  have row (k : ℤ) (u : Row) : ContDiffAt ℝ n (fun x => AP.turn k x u) d := by
    apply contDiffAt_pi.mpr
    intro i
    exact (contDiffAt_rot_pow (k + wt i) hd).mul contDiffAt_const
  exact ((row 0 s.a).prodMk ((row 1 s.b).prodMk ((row (-1) s.c).prodMk
    ((row 1 s.t).prodMk (row 0 s.q))))).continuousLinearMap_comp Conn.mkL

public lemma State.contDiffAt_turnL (hd : d ≠ 0) : ContDiffAt ℝ n State.turnL d := by
  refine cd_clm fun s => ?_
  have ψ : ContDiffAt ℝ n (fun x (i : Fin 5) => rot x ^ ((i.val : ℤ) - 2) * s.psi i) d :=
    contDiffAt_pi.mpr fun _ => (contDiffAt_rot_pow _ hd).mul contDiffAt_const
  have hc := (Conn.contDiffAt_turnL (n := n) hd).clm_apply (contDiffAt_const (c := s.conn))
  exact (hc.prodMk ψ).continuousLinearMap_comp State.ofConnL

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
