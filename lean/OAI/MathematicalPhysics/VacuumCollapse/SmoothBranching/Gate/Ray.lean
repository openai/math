module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Hamilton gates from bicharacteristics

A living ray with returning raw phase gives periodic Hamilton data.
Allowing zero period also covers the nonperiodic version, useful
when constructing Lyapunov data along nonperiodic trajectories.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

open SmoothBranching.Extensions
open Bichar
open scoped _root_.Matrix _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

public theorem hamilton_event {g : Met} {P s : ℝ} {a : Phase}
    (hr : ∀ t, Lives g s a t)
    (hg : shift P g = g) (hp : Function.Periodic (ray g s a) P) :
    Gate.Hamilton P (fun x => (g x)⁻¹) (grad fun x => (g x)⁻¹) (event g s a)
      (fun t => -cov g t (ray g s a t)) 0 := by
  let y := event g s a
  let p t := (ray g s a t).2
  have hreg (t) : Regular g (y t) := (hr t).finish.1
  have hs (t) := (hreg t).sliced
  have hn (t) : p t ≠ 0 := (hr t).finish.2
  have cd (t) : ContDiffAt ℝ 1 (ray g s a) t :=
    (hr t).cd1.comp t (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have cy (t) : ContDiffAt ℝ 1 y t := contDiffAt_id.tx (cd t).fst
  have per (t) : y (t + P) = y t + tx P 0 := by simp only [y, event, hp t, tx_shift]
  change Gate.Hamilton _ _ _ _ (fun t => -wav (g (y t)) (p t)) _
  refine ⟨contDiff_iff_contDiffAt.mpr cy, ?_, per,
    fun t => ?_, fun _ => rfl, fun t => ?_, fun t => ?_, fun t => ?_, fun t i => ?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun t =>
      ((cd_wav (hs t) (hn t)).comp t
        ((((hreg t).cd.of_le (by decide)).comp t (cy t)).prodMk (cd t).snd)).neg
  · rw [per, show g _ = g (y t) from congrFun hg (y t),
      show p _ = p t from congrArg Prod.snd (hp t)]
  · rw [bil_neg_left, bil_neg_right, neg_neg]
    exact (wav_spec (hs t) (hn t)).null
  · rw [Matrix.mulVec_neg]
    exact neg_pos.mpr (aff_neg (hs t) (hn t))
  · have hv : deriv (event g s a) t = tang (g (y t)) (p t) := (hr t).base_deriv.deriv
    rw [hv, Matrix.mulVec_neg, Pi.neg_apply, neg_smul]
    exact congrArg Neg.neg (raise_wav (hs t) (hn t))
  · have hk : deriv (fun t => -wav (g (y t)) (p t)) t = -pushCov g (y t) (p t) :=
      (hr t).deriv_cov.neg.deriv
    rw [zero_mul, add_zero, hk, Pi.neg_apply, pushCov_apply (hreg t) (hn t), Matrix.mulVec_neg,
      Pi.neg_apply, mul_neg, div_neg, bil_neg_left, bil_neg_right, neg_neg]
    rfl

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
