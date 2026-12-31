module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Algebra.PolynomialFunctions
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Algebra
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion.Statement
public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.RetracedFlow

/-!
# Cubic controls and the induced flow
-/

namespace OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

public section

open Analysis.VectorCalculus Analysis.IncompressibleFlow.VolumePreserving
open Algebra.polynomialFunctions WholeSpace Set

theorem cubicSpace_le_polynomialFunctions :
    cubicSpace ≤ Algebra.polynomialFunctions (fun i (x : R3) => x i) 3 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, b, c, u, v, w, rfl⟩
  simp only [dot]
  exact cubic_mem (fun i (x : R3) => x i) a b c u v w

theorem IsControlSpace.isCubicControlSpace {B Bplus S} (h : IsControlSpace B Bplus S) :
    IsCubicControlSpace B Bplus S where
  finiteDimensional := h.finiteDimensional
  dim := h.dim
  smooth := h.smooth
  solenoidal u hu x := (coordDivergence_eq_trace ..).symm.trans (congrFun (h.divg_zero u hu) x)
  support := by
    obtain ⟨K, hc, hb, hs⟩ := h.support
    exact ⟨K, hc, hb, fun u hu x hx => by_contradiction fun k => hx (hs u hu x k)⟩
  harmonic u hu := by
    obtain ⟨_, ⟨φ, hφ, hl, rfl⟩, e⟩ := h.harmonic _ hu
    obtain ⟨p, hp, eq⟩ := (mem_iff _).mp (cubicSpace_le_polynomialFunctions hφ)
    refine ⟨p, hp, ?_⟩
    dsimp only
    rw [eq, ← funext (grad_eq_gradient _)]
    exact ⟨funext fun x => (coordLaplacian_eq_laplacian
      ((cubicSpace.smooth hφ).of_le (by simp)).contDiffAt).symm.trans (congrFun hl x), e⟩

theorem ClosedMotion.IsExperiment.exists_retracedFlow {S T d} {F : Motion}
    (h : IsExperiment S T d F) (hT : 0 < T) (hd : 0 < d) :
    ∃ P, IsRetracedFlow S T d F.velocity P := by
  let P := fun t => Equiv.mk (F t) (F.invFun t) (F.left_inv t) (F.right_inv t)
  refine ⟨P, h.smooth, h.allowed, ?_, F.hasDerivAt, F.smooth, F.smooth_inv, F.det,
    congrFun h.start, ⟨_, half_lt_self hd, h.small⟩, ?_⟩
  · obtain ⟨a, ha, rest⟩ := h.at_rest
    refine ⟨Icc a (T / 2), isCompact_Icc, Icc_subset_Ioo ha (half_lt_self hT), fun t ht => ?_⟩
    exact ⟨le_of_not_gt fun low => ht (rest t low),
      le_of_not_gt fun high => ht (h.stopped t high.le)⟩
  · obtain ⟨r, b, hr, hb, lt, rest, ret, stop⟩ := h.retrace
    exact ⟨r, b, hr, hb, lt, fun t ht => Equiv.ext (congrFun (rest t ht)),
      fun t ht => Equiv.ext (congrFun (ret t ht)), fun t ht => congrFun (stop t ht)⟩

end

end OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
