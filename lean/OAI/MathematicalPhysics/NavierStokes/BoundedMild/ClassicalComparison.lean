module

public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.PressureProjection
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.HeatTesting

/-!
# A bounded classical trajectory agrees with the maximal mild solution

On each interior slice, the time derivative belongs to the closed
solenoidal subspace. This identifies the pressure in the heat-tested
equation. The tests extend continuously to both ends of the interval,
where we only need L∞ continuity of the trajectory.
-/

open OAI.Analysis Calculus.JetBounds HeatKernel
open NormEstimates VectorCalculus

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.BoundedMild

open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology FastNormed FastVector FastLp

open KernelOperators

local notation "X" => Leb ⊤ R3
local notation "H" => heatLp (d := 3) (E := R3) (𝕜 := ℝ) ⊤ ⊤

variable {u : ℝ → X} {w : X} {ν T s t z : ℝ} {v : R3 → R3} {p : R3 → ℝ}

lemma sol_derivative (du : HasDerivAt u w s) (sol : ∀ᶠ r in 𝓝 s, Solenoidal (u r)) :
    Solenoidal w :=
  solenoidal_lp_closed.mem_of_tendsto du.tendsto_slope
    ((sol.filter_mono nhdsWithin_le_nhds).mono fun r hr =>
      solSubmodule.smul_mem (r - s)⁻¹ (solSubmodule.sub_mem hr sol.self_of_nhds))

lemma sol_laplacian (bc : BoundedContDiff 3 v) (sol : Solenoidal v) :
    Solenoidal (coordLaplacian v) := by
  apply (solenoidal_iff_coordDivergence bc.coordLaplacian.contDiff).mpr
  funext x
  rw [← coordDivergence_op.coordLaplacian_comm bc.contDiff.contDiffAt,
    (solenoidal_iff_coordDivergence (bc.order (by decide)).contDiff).mp sol]
  simp

lemma project_slice (hz : 0 < RCLike.re z) (bc : BoundedContDiff 3 v)
    (rep : u s =ᵐ[volume] v) (press : BoundedContDiff 2 p) (sw : Solenoidal w)
    (sol : Solenoidal (u s))
    (pde : w =ᵐ[volume] ν • coordLaplacian v - (matrixDivergence (tensor v) + grad p)) :
    H z (w - ν • asLp ⊤ (coordLaplacian v)) = -(stokesLp ⊤ ⊤ z (flux s (u s))) := by
  let g := matrixDivergence (tensor v) + grad p
  have ve := sol.congr rep
  have bcF : BoundedContDiff 2 (tensor v) := by
    obtain ⟨M, jet⟩ := bc.order (show 2 ≤ 3 by decide)
    exact ⟨_, tensor_jetNorm jet⟩
  have sg : Solenoidal g :=
    (((sol_laplacian bc ve).smul ν).sub sw).congr
      (pde.mono fun x hx => by simp [hx, g])
  have div := (solenoidal_iff_coordDivergence
    ((bcF.diffOp matrixDivergence_op).add (press.diffOp grad_op)).contDiff).mp sg
  have lap := asLp_ae (memLp_coordLaplacian (bc.order (by decide)))
  have ae : (ν • asLp ⊤ (coordLaplacian v) - w : X) =ᵐ[volume] g := by
    refine (Lp.coeFn_sub ..).trans (((Lp.coeFn_smul ..).trans
      (lap.const_smul ν)).sub pde |>.trans (ae_of_all _ fun x => ?_))
    simp [g]
  rw [← neg_inj, neg_neg, ← map_neg, neg_sub]
  refine Lp.ext ((heatLp_rep ae hz).trans ?_)
  unfold g
  rw [heat_flux_pressure bcF press div (t := z) hz, ← stokes_congr hz (tensor_ae rep.symm s)]
  exact (stokesLp_ae le_rfl hz _).symm

/-- A classical path in L∞ with bounded pressure and bounded spatial derivatives. -/
structure ClassicalPath (ν T : ℝ) (u : ℝ → X) : Prop where
  continuous : ContinuousOn u (Icc 0 T)
  sol : ∀ s ∈ Ioo 0 T, Solenoidal (u s)
  slice : ∀ s ∈ Ioo 0 T, ∃ v : R3 → R3, BoundedContDiff 3 v ∧ u s =ᵐ[volume] v ∧
    ∃ p : R3 → ℝ, BoundedContDiff 2 p ∧ ∃ w : X, HasDerivAt u w s ∧
      w =ᵐ[volume] ν • coordLaplacian v - (matrixDivergence (tensor v) + grad p)

namespace ClassicalPath

variable (h : ClassicalPath ν T u) (hν : 0 < ν)
include h hν

lemma tested {z : ℝ} (hz : 0 < RCLike.re z) (ht : t ∈ Icc 0 T) :
    H z (u t) =
      H z (free ν (u 0) t + ∫ s in (0 : ℝ)..t, kernel ν t s (flux s (u s))) := by
  rcases ht.1.eq_or_lt with rfl | pos
  · simp [free_zero]
  have lag {s} (hs : s ≤ t) : 0 < RCLike.re (z + ν * (t - s)) :=
    add_pos_of_pos_of_nonneg hz (mul_nonneg hν.le (sub_nonneg.mpr hs))
  have cont : ContinuousOn (fun s => H (z + ν * (t - s)) (u s)) (Icc 0 t) :=
    (show ContinuousOn (fun s => H (z + ν * (t - s))) (Icc 0 t) from fun s hs =>
      ((differentiableAt_heatLp le_rfl (lag hs.2)).continuousAt.comp
        (f := fun r => z + ν * (t - r)) (x := s)
        (by fun_prop)).continuousWithinAt).clm_apply
          (h.continuous.mono (Icc_subset_Icc le_rfl ht.2))
  have d s (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun r => H (z + ν * (t - r)) (u r))
        (H z (kernel ν t s (flux s (u s)))) s := by
    have here : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    obtain ⟨v, bc, rep, p, hp, w, du, pde⟩ := h.slice _ here
    have sol : ∀ᶠ r in 𝓝 s, Solenoidal (u r) :=
      (isOpen_Ioo.eventually_mem here).mono h.sol
    have l := lag hs.2.le
    refine (deriv_backward_heat l du (bc.order (by decide)) rep).congr_deriv ?_
    rw [project_slice l bc rep hp (sol_derivative du sol) sol.self_of_nhds pde, kernel, neg_apply, map_neg,
      heatLp_stokesLp le_rfl le_rfl hz (w := ν * (t - s)) (mul_pos hν (sub_pos.mpr hs.2))]
  have i := integrable hν (.of_continuousOn h.continuous) ht
  rw [map_add, ← (H z).intervalIntegral_comp_comm i,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 cont d
      ⟨(H z).integrable_comp i.1, (H z).integrable_comp i.2⟩,
    sub_self, mul_zero, add_zero, sub_zero, free,
    heatLp_heatLp le_rfl le_rfl hz (w := ν * t) (mul_pos hν pos), add_sub_cancel]

theorem solves : Solves ν (u 0) T u :=
  (solves_iff hν).mpr
    ⟨(Volterra.Traj.of_continuousOn h.continuous).bdd,
      fun _ ht => integrable hν (.of_continuousOn h.continuous) ht,
      fun _ ht => eq_of_heatLp fun _ hz => h.tested hν hz ht⟩

end ClassicalPath

end OAI.MathematicalPhysics.NavierStokes.BoundedMild
