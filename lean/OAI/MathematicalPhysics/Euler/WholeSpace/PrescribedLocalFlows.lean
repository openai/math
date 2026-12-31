module

public import OAI.MathematicalPhysics.Euler.WholeSpace.Evolution
public import OAI.Analysis.Sobolev.OrderedDerivativeNorm
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import OAI.MathematicalPhysics.Euler.WholeSpace.CartesianFormulation
import OAI.Analysis.VectorCalculus.Intrinsic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LocalPrescriptionAndEmission

/-!
# Prescribed local flows for the forced Euler equations

Exact prescription holds on the closed balls. A smooth velocity
with uniformly finite energy realizes all histories simultaneously.
The forcing can be made arbitrarily small in a prescribed finite
space-time Sobolev norm.
-/

namespace OAI.MathematicalPhysics.Euler.WholeSpace

public section

open NavierStokes Analysis.VectorCalculus Analysis.Sobolev Set
open scoped ContDiff Laplacian
open _root_.MeasureTheory

/-- Prescribe harmonic velocity histories exactly on disjoint balls.
Only the force is required to be small. It and the vorticity are
supported in a common compact set outside the balls. -/
theorem prescribed_local_flows {m : ℕ} (a : Fin m → Space) (r : Fin m → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise fun i j => Disjoint (Metric.closedBall (a i) (r i))
      (Metric.closedBall (a j) (r j)))
    (h : Fin m → ℝ → Space → ℝ)
    (hh : ∀ i, ∃ U : Set Space, IsOpen U ∧ Metric.closedBall (a i) (r i) ⊆ U ∧
      ContDiffOn ℝ ∞ (Function.uncurry (h i)) (Icc 0 1 ×ˢ U) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, Δ (h i t) x = 0)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u p f, IsForcedFlowOn (Icc 0 1) u p f ∧
      (⨆ t ∈ Icc (0 : ℝ) 1, eLpNorm' (u t) 2 volume) < ⊤ ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Metric.closedBall (a i) (r i),
        u t x = gradient (h i t) x) ∧
      (∃ S, IsCompact S ∧ (∀ i, Disjoint S (Metric.closedBall (a i) (r i))) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ S,
          (fderiv ℝ (u t) x).toLinearMap.IsSymmetric ∧ f t x = 0) ∧
      (⨆ t ∈ Icc (0 : ℝ) 1, ⨆ j ≤ k,
        orderedL2Norm k (fun x => iteratedDeriv j (f · x) t)) < ENNReal.ofReal ε := by
  have hh' (i) : ∃ U : Set Space, IsOpen U ∧ Metric.closedBall (a i) (r i) ⊆ U ∧
      ContDiffOn ℝ ∞ (Function.uncurry (h i)) (Icc 0 1 ×ˢ U) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, coordLaplacian (h i t) x = 0 := by
    obtain ⟨U, ho, hs, hc, hh⟩ := hh i
    refine ⟨U, ho, hs, hc, fun t ht x hx => ?_⟩
    have sm : ContDiffOn ℝ ∞ (h i t) U :=
      hc.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨ht, hy⟩)
    rw [coordLaplacian_eq_laplacian ((sm.contDiffAt (ho.mem_nhds hx)).of_le (by simp))]
    exact hh _ ht _ hx
  obtain ⟨u, p, f, hu, he, hp, ⟨S, hc, hout, hS⟩, hn⟩ :=
    HarmonicTransfer.prescribed_local_flows m a r h hr hd hh' k ε hε
  refine ⟨u, p, f, of_smoothFlow hu, energy_of_finiteEnergy he, ?_,
    ⟨S, hc, hout, support_of_supported hS⟩, ?_⟩
  · simpa only [grad_eq_gradient] using hp
  · simpa only [hNorm_eq] using hn

end

end OAI.MathematicalPhysics.Euler.WholeSpace
