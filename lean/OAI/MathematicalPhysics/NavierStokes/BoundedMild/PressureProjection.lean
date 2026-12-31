module

public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical
import OAI.Analysis.HeatKernel.KernelOperators.Anisotropic

/-!
# Eliminating bounded pressure

Suppose G = div F + grad p is solenoidal and the stress F and pressure
p have bounded derivatives, including order zero. Then the heat evolution
of G is the Stokes evolution of F.

The two evolutions have the same curl and divergence, hence the same
Laplacian. By the heat equation their difference is constant in diffusion
time. Both decay at large diffusion times, which fixes even the spatially
constant mode.
-/

open OAI.Analysis Calculus.JetBounds HeatKernel
open NormEstimates VectorCalculus

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.BoundedMild

open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology FastNormed FastVector FastLp

open KernelOperators

attribute [local irreducible] oseen

local notation "χ" => (-1 / 2 : ℝ)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {t : ℝ}

lemma heat_add_bc [CompleteSpace E] {u v : R3 → E} (ht : 0 < t)
    (hu : BoundedContDiff 0 u) (hv : BoundedContDiff 0 v) :
    heat t (u + v) = heat t u + heat t v := by
  have sum : BoundedContDiff 0 (u + v) := hu.add hv
  have h := heat_sub_of_memLp (z := t) ht le_top (bc_memLp sum) (bc_memLp hv)
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

lemma diffOp_heat_decay {D : (R3 → E) → R3 → H} {A : Fin 3 → E →L[ℝ] H}
    (op : IsDiffOp D A) {u : R3 → E} (hu : BoundedContDiff 0 u) :
    ∃ C, ∀ t : ℝ, 0 < t → ∀ x, ‖D (heat t u) x‖ ≤ C * t ^ χ := by
  obtain ⟨C, _, h⟩ := norm_iter_heat (d := 3) (E := E) 1
  obtain ⟨M, bound⟩ := bound_bc hu
  refine ⟨3 * (C * M), fun t ht x => (op.norm_le _ _).trans ?_⟩
  have der : ‖fderiv ℝ (heat t u) x‖ ≤ C * M * t ^ χ := by
    rw [← norm_iteratedFDeriv_one, mul_right_comm, neg_div, Real.rpow_neg ht.le,
      ← Real.sqrt_eq_rpow]
    simpa using h hu bound ht x
  refine (Finset.sum_le_sum fun i _ => (one_mul _).le.trans
    ((norm_partialDeriv_le i).trans der)).trans ?_
  simp [nsmul_eq_mul, mul_assoc]

lemma stokes_decay {F : R3 → Mat 3 3} (hF : BoundedContDiff 0 F) :
    ∃ C, ∀ t : ℝ, 0 < t → ∀ x, ‖stokes t F x‖ ≤ C * t ^ χ := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨C, _, h⟩ := oseen_estimate₀ (ν := 1) zero_lt_one
  refine ⟨C * A, fun t ht x => ?_⟩
  have estimate := h ht
  rw [one_mul] at estimate
  rw [mul_right_comm, neg_div]
  exact ((stokes_jet ht estimate zero_lt_one hA).everywhere x).norm_le

lemma lap_eq_of_curl {u v : R3 → R3} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (div : coordDivergence u = coordDivergence v) (rot : curl u = curl v) (x : R3) :
    coordLaplacian u x = coordLaplacian v x := by
  have h := curl_curl (hu.contDiffAt (x := x))
  rw [rot, curl_curl hv.contDiffAt, div] at h
  exact sub_right_inj.mp h.symm

/-- The pressure term implements the Leray projection in physical space. -/
theorem heat_flux_pressure {F : R3 → Mat 3 3} {p : R3 → ℝ}
    (hF : BoundedContDiff 2 F) (hp : BoundedContDiff 2 p)
    (div : coordDivergence (matrixDivergence F + grad p) = 0) (ht : 0 < t) :
    heat t (matrixDivergence F + grad p) = stokes t F := by
  let G := matrixDivergence F + grad p
  have bcF : BoundedContDiff 1 (matrixDivergence F) := hF.diffOp matrixDivergence_op
  have bcp : BoundedContDiff 1 (grad p) := hp.diffOp grad_op
  have bcG : BoundedContDiff 1 G := bcF.add bcp
  have proj {s : ℝ} (hs : 0 < RCLike.re s) :
      heat s G = matrixDivergence (heat s F) + grad (heat s p) := by
    unfold G
    rw [heat_add_bc (t := s) hs (bcF.order (by decide)) (bcp.order (by decide)),
      IsDiffOp.heat_comm matrixDivergence_op hs (hF.order (by decide)),
      IsDiffOp.heat_comm grad_op hs (hp.order (by decide))]
  funext x
  let d (s : ℝ) := heat s G x - stokes s F x
  have der (s : ℝ) (hs : s ∈ Ioi 0) : HasDerivAt d 0 s := by
    change 0 < RCLike.re s at hs
    have heatG := evolutionOperator_heat.deriv hs le_top (bc_memLp bcG) x
    have stokesF := (evolutionOperator_stokes ℝ).deriv hs le_top (bc_memLp hF) x
    refine (heatG.sub stokesF).congr_deriv (sub_eq_zero.mpr (lap_eq_of_curl
      ((contDiff_heat hs le_top (bc_memLp bcG)).of_le (by simp))
      ((contDiff_stokes hs le_top (bc_memLp hF)).of_le (by simp)) ?_ ?_ x))
    · rw [IsDiffOp.heat_comm coordDivergence_op hs bcG, div,
        coordDivergence_stokes hs le_top (bc_memLp hF)]
      simp [heat]
    · rw [proj hs, curl_stokes hs le_top (bc_memLp hF)]
      have sm := contDiff_heat hs le_top (bc_memLp hp)
      have mat := contDiff_heat hs le_top (bc_memLp hF)
      funext y
      rw [curl_op.add_pi ((contDiff_matrixDivergence (k := 1) mat (by simp)).differentiable
          (by simp) y) ((contDiff_grad (k := 1) sm (by simp)).differentiable (by simp) y),
        curl_grad (sm.of_le (by simp)).contDiffAt, add_zero]
  have same {s : ℝ} (hs : 0 < s) : d s = d t :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun _ h => (der _ h).differentiableAt.differentiableWithinAt)
      (fun _ h => (der _ h).deriv) hs ht
  obtain ⟨A, hA⟩ := diffOp_heat_decay matrixDivergence_op (hF.order (Nat.zero_le _))
  obtain ⟨B, hB⟩ := diffOp_heat_decay grad_op (hp.order (Nat.zero_le _))
  obtain ⟨C, hC⟩ := stokes_decay (hF.order (Nat.zero_le _))
  have lim : Tendsto (fun s : ℝ => (A + B + C) * s ^ χ) atTop (𝓝 0) :=
    by simpa only [mul_zero, ← neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (A + B + C)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun s hs => ?_)
  change ‖d t‖ ≤ _
  rw [← same hs, add_mul, add_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ (hC s hs _))
  rw [proj hs, Pi.add_apply]
  exact (norm_add_le ..).trans (add_le_add (hA s hs _) (hB s hs _))

end OAI.MathematicalPhysics.NavierStokes.BoundedMild
