module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WKB
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

/-!
# Polarization law for ordinary WKB transport

Pointwise version in a chamber. For a real null phase and
the reduced Einstein system, the Lorenz constraint `proj2` and
TT pairing propagate under the phase transport, the latter with a
scalar rate identifiable by any scalar current. We don't need to tie
the parameters or jet to an exact solution.

See `EAlg.Reduced.polar`. This follows from the half-transport
computations on the screen polarizations by accounting for the
scalar factor, including beam expansion.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace EAlg.Reduced
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.EAlg

open SmoothBranching.WJ Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "N" => Mat 10 10

/-- Current of unit-intensity waves, modulo external scale.
Arbitrary overall sign and constant here. -/
def ttCurrent (u : G) (k : X) : X :=
  Real.sqrt |(decode u).det| • (-((decode u)⁻¹ *ᵥ k))

/-- Scalar rate for TT intensity (`phaseRate` transport). -/
def ttRate (z : Param × Jet2 G) (ξ : Cov) : ℝ :=
  let u := z.2.1
  let J := ttCurrent u.1 ξ.1
  let d := fderiv ℝ (Function.uncurry ttCurrent) (u.1, ξ.1);
  -(z.1.2.1.1 ⬝ᵥ J + ∑ i, d (u.2 i, ξ.2 i) i) / J 0

structure PolarLaw (Q S dQ dS A : N) (r : ℝ) : Prop where
  lor : (dQ + Q * A) * (1 - Q) = 0
  intensity : (1 - Q)ᵀ * (dS + Aᵀ * S + S * A - r • S) * (1 - Q) = 0

class PolarAPI : Prop where
  ttRate_cd {z : Param × Jet2 G} {ξ : Cov} (h : Good z.2.1.1) (hne : ξ.1 ≠ 0)
    (he : bil (psym z.2.1.1) ξ.1 ξ.1 = 0) :
    ContDiffAt ℝ ∞ (Function.uncurry ttRate) (z, ξ)
  polar {u : X → G} {φ : X → ℝ} {x : X} (p : Param)
    (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x)
    (h : Good (u x)) (hne : grad φ x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, bil (psym (u y)) (grad φ y) (grad φ y) = 0) :
    let Q := fun y => proj2 (u y) (grad φ y)
    let S := fun y => tt (u y)
    let z := (p, j2 u x)
    let ξ := jCov φ x
    let A := (form.lin z).phaseRate ξ
    let V := (form.lin z).vel ξ.1
    PolarLaw (Q x) (S x) (fderiv ℝ Q x V) (fderiv ℝ S x V) A (ttRate z ξ)
  ttRate_flux {u : X → G} {φ : X → ℝ} {x : X} {p : Param}
    (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x)
    (h : Good (u x)) (hne : grad φ x ≠ 0)
    (he : bil (psym (u x)) (grad φ x) (grad φ x) = 0)
    {σ f : X → ℝ} (hσ : DifferentiableAt ℝ σ x) (hf : DifferentiableAt ℝ f x)
    (hp : p.2.1.1 = grad σ x)
    (hdiv : ∑ i, pd i (fun y =>
      (Real.exp (σ y) * Real.sqrt |(decode (u y)).det| * f y) •
        (-((decode (u y))⁻¹ *ᵥ grad φ y))) x i = 0) :
    fderiv ℝ f x ((form.lin (p, j2 u x)).vel (grad φ x)) =
      ttRate (p, j2 u x) (jCov φ x) * f x

export PolarAPI (polar ttRate_cd ttRate_flux)

/-! ## ODE form -/

open Set

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.solve_rate_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {r : ℝ → ℝ} {y : ℝ → E} (hI : IsPreconnected I)
    (hr : ContinuousOn r I)
    (h : ∀ t ∈ I, HasDerivWithinAt y (r t • y t) I t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    y t = Real.exp (∫ u in s..t, r u) • y s := by
  have hsub := hI.ordConnected.uIcc_subset hs ht
  let R := IccExtend (inf_le_sup (a := s) (b := t)) ((uIcc s t).domRestrict r)
  have c : Continuous R :=
    (hr.mono hsub).domRestrict.comp continuous_projIcc
  have he : EqOn R r (uIcc s t) := fun _ hu => IccExtend_of_mem _ _ hu
  rw [← intervalIntegral.integral_congr he]
  let L := ContinuousLinearMap.lsmul (E := E) ℝ ℝ
  refine unique_homogeneous_ode
    (δ := fun u => Real.exp (∫ v in s..u, R v) • y s) isPreconnected_uIcc
    (L.continuous.comp_continuousOn (hr.mono hsub)) (fun u hu => (h u (hsub hu)).mono hsub)
    ?_ left_mem_uIcc (by simp) right_mem_uIcc
  intro u hu
  change HasDerivWithinAt _ (r u • (_ : E)) _ _
  rw [← he hu, smul_smul, mul_comm]
  exact (((c.integral_hasStrictDerivAt s u).hasDerivAt.exp).smul_const _).hasDerivWithinAt

structure PolarODE (I : Set ℝ) (Q S dQ dS A : ℝ → N) (r : ℝ → ℝ) : Prop where
  int : IsPreconnected I
  cA : ContinuousOn A I
  cr : ContinuousOn r I
  q : ∀ t ∈ I, HasDerivWithinAt Q (dQ t) I t
  s : ∀ t ∈ I, HasDerivWithinAt S (dS t) I t
  cdQ : ContinuousOn dQ I
  law : ∀ t ∈ I, PolarLaw (Q t) (S t) (dQ t) (dS t) (A t) (r t)

namespace PolarODE

variable {I : Set ℝ} {Q S dQ dS A : ℝ → N} {r : ℝ → ℝ}
variable (h : PolarODE I Q S dQ dS A r)
variable {s t : ℝ}

include h

section Matrices
open SmoothBranching.Extensions

variable {ι : Type*} [Fintype ι]
variable {v w : ℝ → Matrix (Fin 10) ι ℝ}

theorem error (hv : ∀ t ∈ I, HasDerivWithinAt v (A t * v t) I t) :
    ∀ t ∈ I, HasDerivWithinAt (fun t => Q t * v t) ((dQ t + Q t * A t) * (Q t * v t)) I t := by
  intro t ht
  have e := (h.law t ht).lor
  rw [Matrix.mul_sub, mul_one, sub_eq_zero] at e
  rw [← Matrix.mul_assoc, ← e, Matrix.add_mul, Matrix.mul_assoc]
  exact (h.q t ht).matrix_mul (hv t ht)

theorem unique_error
    (hv : ∀ t ∈ I, HasDerivWithinAt v (A t * v t) I t)
    (hw : ∀ t ∈ I, HasDerivWithinAt w ((dQ t + Q t * A t) * w t) I t)
    (hs : s ∈ I) (ht : t ∈ I) (he : Q s * v s = w s) :
    Q t * v t = w t := by
  have cq : ContinuousOn Q I := fun t ht => (h.q t ht).continuousWithinAt
  have c := isBoundedBilinearMap_matrix_mul (p := ι) |>.toContinuousLinearMap.continuous
    |>.comp_continuousOn (h.cdQ.add (cq.matrix_mul h.cA))
  exact unique_homogeneous_ode h.int c (h.error hv) hw hs he ht

theorem lor_matrix
    (hv : ∀ t ∈ I, HasDerivWithinAt v (A t * v t) I t)
    (hs : s ∈ I) (ht : t ∈ I) (he : Q s * v s = 0) :
    Q t * v t = 0 :=
  h.unique_error (w := fun _ => 0) hv (fun t _ => by
    simpa using hasDerivWithinAt_const t I (0 : Matrix (Fin 10) ι ℝ)) hs ht he

theorem matrix_deriv
    (hv : ∀ t ∈ I, HasDerivWithinAt v (A t * v t) I t)
    (hw : ∀ t ∈ I, HasDerivWithinAt w (A t * w t) I t)
    (qv : ∀ t ∈ I, Q t * v t = 0) (qw : ∀ t ∈ I, Q t * w t = 0) :
    ∀ t ∈ I, HasDerivWithinAt (fun t => (v t)ᵀ * S t * w t)
      (r t • ((v t)ᵀ * S t * w t)) I t := by
  intro t ht
  have e := congrArg (fun M : N => (v t)ᵀ * M * w t) (h.law t ht).intensity
  have v1 : (1 - Q t) * v t = v t := by simp [Matrix.sub_mul, qv t ht]
  have w1 : (1 - Q t) * w t = w t := by simp [Matrix.sub_mul, qw t ht]
  simp only [← Matrix.mul_assoc, ← transpose_mul _ (v t), v1, Matrix.mul_zero,
    Matrix.zero_mul] at e
  rw [Matrix.mul_assoc, w1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    sub_eq_zero] at e
  rw [← e, add_comm (dS t)]
  simpa only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using
    (((hv t ht).matrix_transpose).matrix_mul (h.s t ht)).matrix_mul (hw t ht)

theorem matrix
    (hv : ∀ t ∈ I, HasDerivWithinAt v (A t * v t) I t)
    (hw : ∀ t ∈ I, HasDerivWithinAt w (A t * w t) I t)
    (hs : s ∈ I) (ht : t ∈ I) (qv : Q s * v s = 0) (qw : Q s * w s = 0) :
    (v t)ᵀ * S t * w t =
      Real.exp (∫ u in s..t, r u) • ((v s)ᵀ * S s * w s) :=
  solve_rate_ode h.int h.cr
    (h.matrix_deriv hv hw (fun _ hu => h.lor_matrix hv hs hu qv)
      (fun _ hu => h.lor_matrix hw hs hu qw))
    hs ht

end Matrices

section Vectors

variable {v w : ℝ → G}

private def col : G →L[ℝ] Matrix (Fin 10) Unit ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Matrix.of fun i _ => v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit h in
private lemma uc (a : N) (b : G) (h : a *ᵥ b = 0) : a * col b = 0 := by
  change col (a *ᵥ b) = 0
  rw [h, map_zero]

omit h in
private lemma col_deriv (hv : ∀ t ∈ I, HasDerivWithinAt v (A t *ᵥ v t) I t) :
    ∀ t ∈ I, HasDerivWithinAt (fun t => col (v t)) (A t * col (v t)) I t :=
  fun t ht => col.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)

theorem lor
    (hv : ∀ t ∈ I, HasDerivWithinAt v (A t *ᵥ v t) I t)
    (hs : s ∈ I) (ht : t ∈ I) (qv : Q s *ᵥ v s = 0) :
    Q t *ᵥ v t = 0 := by
  funext i
  exact congrArg (fun m => m i ()) (h.lor_matrix (col_deriv hv) hs ht (uc _ _ qv))

theorem intensity
    (hv : ∀ t ∈ I, HasDerivWithinAt v (A t *ᵥ v t) I t)
    (hw : ∀ t ∈ I, HasDerivWithinAt w (A t *ᵥ w t) I t)
    (hs : s ∈ I) (ht : t ∈ I) (qv : Q s *ᵥ v s = 0) (qw : Q s *ᵥ w s = 0) :
    v t ⬝ᵥ (S t *ᵥ w t) =
      Real.exp (∫ u in s..t, r u) * (v s ⬝ᵥ (S s *ᵥ w s)) := by
  have e := h.matrix (col_deriv hv) (col_deriv hw) hs ht (uc _ _ qv) (uc _ _ qw)
  simp only [Matrix.mul_assoc] at e
  exact congrArg (fun m => m () ()) e

end Vectors
end PolarODE
end EAlg.Reduced

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
