module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Pointwise current estimates (Aj2.1)

This is the format of current estimates fed to the energy integration argument.
We work in Cartesian chamber coordinates on the expanding annulus, with `x 0` the time.
The current components include any desired scalar density/weight; divergence is coordinate.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

noncomputable section

/-- Coordinate divergence. -/
def currentDiv (J : V 4 → V 4) (x : V 4) : ℝ :=
  ∑ i, fderiv ℝ (fun y => J y i) x (Pi.single i 1)

/-- Estimates at one point; `s` is the size of the state, `e` the size of
the error/forcing. Used with `K, δ > 0` uniform in spacetime and
over the approximating sequence (may depend on derivative order).
Strict damping is needed far back (`deep`); the coarse bound suffices
on a remaining bounded time interval. The sign of the boundary flux is
handled separately. -/
structure CurrentBounds (K δ : ℝ) (deep : Prop) (s e : ℝ)
    (J : V 4 → V 4) (x : V 4) : Prop where
  smooth : ContDiffAt ℝ 1 J x
  lower : s ^ 2 ≤ K * J x 0
  upper : ‖J x‖ ≤ K * s ^ 2
  coarse : currentDiv J x ≤ K * (J x 0 + e ^ 2)
  decay : deep → currentDiv J x ≤ -δ * J x 0 + K * e ^ 2

namespace CurrentBounds

variable {K δ : ℝ} {deep deep' : Prop} {s e e' : ℝ} {J : V 4 → V 4} {x : V 4}

theorem mono (H : CurrentBounds K δ deep s e J x) (h : deep' → deep) :
    CurrentBounds K δ deep' s e J x :=
  { H with decay := fun h' => H.decay (h h') }

theorem monoErr (H : CurrentBounds K δ deep s e J x) (hK : 0 ≤ K) (h : |e| ≤ e') :
    CurrentBounds K δ deep s e' J x := by
  have he : e ^ 2 ≤ e' ^ 2 := sq_le_sq.mpr (h.trans (le_abs_self _))
  refine { H with coarse := H.coarse.trans ?_, decay := fun hd => (H.decay hd).trans ?_ } <;> gcongr

theorem nonneg (H : CurrentBounds K δ deep s e J x) (hK : 0 < K) : 0 ≤ J x 0 :=
  nonneg_of_mul_nonneg_right ((sq_nonneg s).trans H.lower) hK

end CurrentBounds

theorem currentDiv_smul {w : V 4 → ℝ} {J : V 4 → V 4} {x : V 4}
    (hw : DifferentiableAt ℝ w x) (hJ : DifferentiableAt ℝ J x) :
    currentDiv (fun y => w y • J y) x =
      fderiv ℝ w x (J x) + w x * currentDiv J x := by
  have h : fderiv ℝ w x (J x) = ∑ i, J x i * fderiv ℝ w x (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single (J x), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  unfold currentDiv
  rw [h, add_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, fderiv_fun_mul hw (differentiableAt_pi.mp hJ i),
    add_apply, smul_apply]

theorem currentDiv_sum {ι : Type*} [Fintype ι] {J : ι → V 4 → V 4} {x : V 4}
    (h : ∀ i, DifferentiableAt ℝ (J i) x) :
    currentDiv (fun y => ∑ i, J i y) x = ∑ i, currentDiv (J i) x := by
  unfold currentDiv
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_apply,
    fderiv_fun_sum (fun i _ => differentiableAt_pi.mp (h i) k),
    sum_apply]

theorem currentDiv_add {J L : V 4 → V 4} {x : V 4}
    (hJ : DifferentiableAt ℝ J x) (hL : DifferentiableAt ℝ L x) :
    currentDiv (fun y => J y + L y) x = currentDiv J x + currentDiv L x := by
  unfold currentDiv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply,
    fderiv_fun_add (differentiableAt_pi.mp hJ i) (differentiableAt_pi.mp hL i), add_apply]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
