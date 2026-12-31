module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.ClassicalProblem
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.ClassicalComparison
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.HeatTesting
import OAI.MathematicalPhysics.NavierStokes.Periodization.PressurePeriods
import OAI.MathematicalPhysics.NavierStokes.Periodization.TimeDerivative

/-!
# The recovered mild pressure is periodic

Subtract a linear function to get a bounded pressure. This changes
the acceleration by a constant. Both accelerations must satisfy the
same heat-tested equation. The tests separate L∞ states, so the
constant vanishes.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set
open scoped FastVector

open Filter Function _root_.MeasureTheory OAI.Analysis
open Calculus.JetBounds HeatKernel KernelOperators BoundedMild
open scoped ContDiff Topology FastLp

local notation "X" => Leb ⊤ R3

variable {ν L T t : ℝ} {f : X}

private lemma periodic_of_tested {u : ℝ → X} {w : X} {v : R3 → R3} {p : R3 → ℝ}
    (hν : 0 < ν) (hL : 0 < L) (h : Solves ν f T u) (ht : t ∈ Ioo 0 T)
    (bc : BoundedContDiff 3 v) (rep : u t =ᵐ[volume] v) (sol : ∀ᶠ s in 𝓝 t, Solenoidal (u s))
    (du : HasDerivAt u w t)
    (ae : w =ᵐ[volume] ν • coordLaplacian v - (matrixDivergence (tensor v) + grad p))
    (smooth : ContDiff ℝ ∞ p) (per : ∀ g : cubicLattice L, Periodic (grad p) (g : R3)) :
    ∀ g : cubicLattice L, Periodic p (g : R3) := by
  obtain ⟨c, q, hq, pq, slope, same⟩ := split_periodic_pressure hL smooth per
  have press : BoundedContDiff 2 q := (cubicCell hL).bc pq (hq.of_le (by simp))
  let r := asLp ⊤ (fun _ : R3 => c)
  have const : r =ᵐ[volume] fun _ => c := asLp_ae (memLp_top_const _)
  have sw := sol_derivative du sol
  have sr : Solenoidal r :=
    ((solenoidal_iff_coordDivergence contDiff_const).mpr
      (funext (coordDivergence_op.const c))).congr const.symm
  have both := (Lp.coeFn_add w r).trans (ae.add const)
  have new : (w + r : X) =ᵐ[volume] ν • coordLaplacian v -
      (matrixDivergence (tensor v) + grad q) := both.mono fun x hx => by
    simp only [hx, Pi.add_apply, Pi.sub_apply, slope]
    abel
  have solAdd : Solenoidal (w + r : X) := (sw.add sr).congr (Lp.coeFn_add ..).symm
  have eq := eq_of_heatLp fun z hz =>
    (project_slice (z := z) hz bc rep press solAdd sol.self_of_nhds new).trans
      (h.projected hν hz ht du (bc.order (by decide)) rep).symm
  have zero : r = 0 := add_eq_left.mp (sub_left_inj.mp eq)
  rw [zero] at const
  obtain ⟨_, hc⟩ := ((Lp.coeFn_zero ..).symm.trans const).exists
  rw [same hc.symm]
  exact pq

/-- Every cubic period of the mild velocity is also a period of its recovered pressure. -/
theorem periodic_mild_pressure (hν : 0 < ν) (hL : 0 < L) (hf : Solenoidal f)
    (per : ∀ s ∈ positiveTimes ν f, ∀ g : cubicLattice L, Periodic (velocity ν f s) (g : R3))
    (ht : t ∈ positiveTimes ν f) :
    ∀ g : cubicLattice L, Periodic (recoveredPressure ν (velocity ν f) t) (g : R3) := by
  have op := isOpen_positiveTimes ν f
  have flow s (hs : s ∈ positiveTimes ν f) := smoothFlowAt hν hf hs
  obtain ⟨d, ae⟩ := (cubicCell hL).deriv_asLp per op ((smooth_velocity hν f).of_le (by simp))
    (fun s hs => (flow s hs).pde) ht
  have eq : solution ν f =ᶠ[𝓝 t] fun s => asLp ⊤ (velocity ν f s) := by
    filter_upwards [op.mem_nhds ht] with s hs
    exact Lp.ext <| ((asLp_ae (bc_memLp (bc_slice hν hs 0))).trans (velocity_ae hν hs)).symm
  obtain ⟨T, hT, hl⟩ := EReal.exists_between_coe_real ht.2
  refine periodic_of_tested hν hL (solves hν hl) ⟨ht.1, EReal.coe_lt_coe_iff.mp hT⟩
    (bc_slice hν ht _) (velocity_ae hν ht).symm
    ((op.eventually_mem ht).mono fun _ hs => solenoidal_solution hν hf hs.1.le hs.2)
    (d.congr_of_eventuallyEq eq) ?_ ?_ fun g =>
      periodic_pressure_gradient ((op.eventually_mem ht).mono fun _ hs => per _ hs g)
        (flow _ ht).pde
  · filter_upwards [ae] with x hx
    simp only [hx, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_add_eq_sub_sub]
    have diff := (slice hν ht).differentiable (by simp) x
    rw [← matrixDivergence_outer_zero diff diff ((flow _ ht).free x)]; rfl
  · exact contDiff_iff_contDiffAt.mpr fun x => ((flow _ ht).pressure x).comp x
      (contDiffAt_const.prodMk contDiffAt_id)

end OAI.MathematicalPhysics.NavierStokes.Periodization
