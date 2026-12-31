module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Norm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation

/-!
# Evolution of finite matrix generators

Used for the skew-adjoint modulation in the beam construction of [V] D1 and D2.

For a continuous generator on a finite collection of slots, pass to the
propagator matrix `evolve`, with input index first. It's defined using the
real-linear ODE propagator on standard basis vectors, so initially there's
a subtlety about complex linearity. Therefore we establish the forward
equation for the *matrix* (equation holds on each basis row); this gives
the equation for its action by bilinearity; by uniqueness, the action
then agrees with the ODE propagator from arbitrary complex data
(`act_eq`). From there, backward and group laws and Duhamel. Unitarity
for skew-adjoint generators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

noncomputable section
open scoped ComplexConjugate
open MeasureTheory

open Stat

variable {I : Type} [Fintype I]

namespace Beam
variable {J : Type} [Fintype J]

/-- Matrix action as a bilinear map. -/
public def actC : (I → J → ℂ) →L[ℂ] (I → ℂ) →L[ℂ] J → ℂ :=
  LinearMap.toContinuousBilinearMap (Matrix.vecMulBilin ℂ ℂ).flip

public def actL : (I → J → ℂ) →L[ℝ] (I → ℂ) →L[ℝ] J → ℂ :=
  actC.bilinearRestrictScalars ℝ

public lemma actC_apply (g : I → J → ℂ) (x) : actC g x = act g x := by rfl
public lemma actL_apply (g : I → J → ℂ) (x) : actL g x = act g x := by
  rw [← actC_apply]; rfl

end Beam

namespace Propagator
open Beam

local notation "V" => (I → ℂ)
local notation "M" => (I → V)

/-- Evolution from time `s` to time `t` for `x' = act (g t) x`. -/
public def evolve (g : ℝ → M) (s t : ℝ) : M := by
  classical
  exact fun i => Ode.prop (fun u => actL (g u)) s t (Pi.single i 1)

variable {g : ℝ → I → I → ℂ}

private theorem coeff (h : Continuous g) (s t : ℝ) : Ode.Coeff (fun u => actL (g u)) s t :=
  fun _ _ => (contDiff_zero.mpr (actL.continuous.comp h)).contDiffAt

private theorem apply_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E →L[ℝ] E} {f' t} (h : HasDerivAt f f' t) (x : E) :
    HasDerivAt (fun u => f u x) (f' x) t := by
  simpa only [map_zero, add_zero] using h.clm_apply (hasDerivAt_const t x)

public theorem deriv (h : Continuous g) (s t : ℝ) :
    HasDerivAt (evolve g s) (thenM (evolve g s t) (g t)) t := by
  classical
  exact hasDerivAt_pi.mpr fun i =>
    apply_deriv (coeff h s t).hasDerivAt (Pi.single i 1)

public theorem refl [DecidableEq I] (g : ℝ → M) (s : ℝ) (i j : I) :
    evolve g s s i j = if i = j then 1 else 0 := by
  simp [evolve, Pi.single_apply, eq_comm]

public theorem deriv_act (h : Continuous g) (s t : ℝ) (x : V) :
    HasDerivAt (fun u => act (evolve g s u) x) (act (g t) (act (evolve g s t) x)) t := by
  rw [← act_thenM, hasDerivAt_pi]
  intro j
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp (deriv h s t) i)) j).const_mul (x i)

public theorem act_refl (g : ℝ → M) (s : ℝ) (x : V) :
    act (evolve g s s) x = x := by
  classical
  ext
  simp [act, refl]

private theorem act_eq (h : Continuous g) (s t : ℝ) (x : V) :
    act (evolve g s t) x = Ode.prop (fun u => actL (g u)) s t x :=
  (show act (evolve g s t) x = Ode.prop _ s t (act (evolve g s s) x) from
    (coeff h s t).eq_prop_apply (f := fun u => act (evolve g s u) x)
      (fun u _ => (deriv_act h s u x).hasDerivWithinAt)).trans (by rw [act_refl])

public theorem backward (h : Continuous g) (s t : ℝ) :
    HasDerivAt (fun u => evolve g u t) (-(thenM (g s) (evolve g s t))) s := by
  classical
  refine hasDerivAt_pi.mpr fun i => ?_
  let x : V := Pi.single i 1
  have hx : actL (g s) x = g s i := by
    ext; simp [actL_apply, act, x, Pi.single_apply]
  change HasDerivAt _ (-(act (evolve g s t) (g s i))) s
  rw [← hx, act_eq h]
  exact apply_deriv (coeff h s t).hasDerivAt_left x

public theorem trans (h : Continuous g) (s t u : ℝ) :
    thenM (evolve g s t) (evolve g t u) = evolve g s u := by
  classical
  funext i
  change act (evolve g t u) _ = Ode.prop _ _ _ _
  rw [← (coeff h s t).prop_trans (coeff h t u), ContinuousLinearMap.comp_apply, act_eq h]
  rfl

public theorem continuous {P : Type} [TopologicalSpace P] {G : P → ℝ → M}
    (hg : Continuous (Function.uncurry G)) :
    Continuous (fun q : P × ℝ × ℝ => evolve (G q.1) q.2.1 q.2.2) := by
  classical
  -- Add a dummy space variable and specialize the joint parameter result at order zero.
  let A (p : P) (_ : ℝ) := fun u => actL (G p u)
  have h : Continuous (fun q : P × ℝ × ℝ × ℝ => Ode.prop (A q.1 q.2.1) q.2.2.1 q.2.2.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨p, a, s, t⟩
    refine (Ode.joint_prop_param (A := A) (k := 0) ?_).continuousAt
    exact fun _ _ => joint_zero_iff.mpr (.of_forall fun _ =>
      (actL.continuous.comp (hg.comp (continuous_fst.prodMk continuous_snd.snd))).continuousAt)
  have hs := h.comp (continuous_fst.prodMk ((continuous_const (y := 0)).prodMk continuous_snd))
  exact continuous_pi fun i => hs.clm_apply (continuous_const (y := Pi.single i 1))

private theorem preserve {x y : ℝ → V}
    (skew : ∀ t i j, conj (g t i j) = -g t j i)
    (hx : ∀ t, HasDerivAt x (act (g t) (x t)) t)
    (hy : ∀ t, HasDerivAt y (act (g t) (y t)) t)
    (s t : ℝ) : (∑ i, x t i * conj (y t i)) = ∑ i, x s i * conj (y s i) := by
  have hd (u) : HasDerivAt (fun t => ∑ i, x t i * conj (y t i)) 0 u := by
    refine (HasDerivAt.fun_sum (fun i _ =>
      (hasDerivAt_pi.mp (hx u) i).mul (hasDerivAt_pi.mp (hy u) i).star)).congr_deriv ?_
    simp only [Finset.sum_add_distrib, act, Finset.sum_mul, Finset.mul_sum,
      Complex.star_def, map_sum, map_mul, skew]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun j _ => by ring)
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t s

public theorem unitary [DecidableEq I] (h : Continuous g)
    (skew : ∀ t i j, conj (g t i j) = -g t j i) (s t : ℝ) (i j : I) :
    (∑ k, evolve g s t i k * conj (evolve g s t j k)) = if i = j then 1 else 0 := by
  rw [preserve (x := fun t => evolve g s t i) (y := fun t => evolve g s t j) skew
      (fun t => hasDerivAt_pi.mp (deriv h s t) i)
      (fun t => hasDerivAt_pi.mp (deriv h s t) j) s t]
  simp [refl]

public theorem op_le_one (h : Continuous g)
    (skew : ∀ t i j, conj (g t i j) = -g t j i) (s t : ℝ) :
    op (evolve g s t) ≤ 1 := by
  refine op_le zero_le_one (fun x => ?_)
  rw [one_mul]
  apply le_of_eq
  unfold rss
  congr 1
  have hx := preserve skew (fun t => deriv_act h s t x) (fun t => deriv_act h s t x) s t
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
    Complex.ofReal_inj, act_refl] at hx
  exact hx

/-- Evolution driven by `f` with zero data at `s`. -/
@[expose] public def duh (g : ℝ → M) (s : ℝ) (f : ℝ → V) (t : ℝ) : V :=
  ∫ u in s..t, act (evolve g u t) (f u)

public theorem duh_deriv (h : Continuous g) (s t : ℝ) {f : ℝ → V} (hf : Continuous f) :
    HasDerivAt (duh g s f) (act (g t) (duh g s f t) + f t) t := by
  have hd := (coeff h s t).duhamel_hasDerivAt
    (fun r _ => (contDiff_zero.mpr hf).contDiffAt) 0
  simp only [map_zero, zero_add] at hd
  simp only [← act_eq h] at hd
  exact hd

public theorem solution (h : Continuous g) {s t : ℝ} {u f : ℝ → V}
    (hf : Continuous f) (hd : ∀ r ∈ Set.uIcc s t, HasDerivAt u (act (g r) (u r) + f r) r) :
    u t = act (evolve g s t) (u s) + duh g s f t := by
  simp only [duh, act_eq h]
  exact (coeff h s t).duhamel (hf.intervalIntegrable _ _)
    (fun r hr => (hd r hr).hasDerivWithinAt)

end Propagator
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
