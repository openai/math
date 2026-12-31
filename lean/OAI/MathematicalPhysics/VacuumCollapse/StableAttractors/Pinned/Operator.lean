module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ride
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts

-- internal

/-!
# The two wave operators

Locality; component expansions (for e.g. Green's formula).
The direct operator is taken with sign and normalization as
in `Ride` (acceleration on the right). Its principal,
first- and zeroth-order coefficients on the left are `top`,
`drift`, `mass`. We don't require a symmetric principal
matrix for the calculations here.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Operator

set_option autoImplicit false

open Wave ER Filter Topology
open scoped Accelerate FastAdditive

abbrev Equation := LinearEq IdS

def part (u : Field) (n : IdS) (x : X 4) : ℂ := u x n

def top (L : Equation) (i j : Fin 4) (x : X 4) : ℂ := (L x).p.ell i j

def drift (L : Equation) (i : Fin 4) (n m : IdS) (x : X 4) : ℂ :=
  -((L x).low (some i) n m : ℂ)

def mass (L : Equation) (n m : IdS) (x : X 4) : ℂ := -((L x).low none n m : ℂ)

variable {L : Equation} {u v : Field} {x : X 4}

theorem forward_congr (he : u =ᶠ[𝓝 x] v) : forward L u x = forward L v x := /-impl-/
  (L x).lhs_congr he

theorem forward_local (he : u =ᶠ[𝓝 x] 0) : forward L u x = 0 := /-impl-/
  (L x).lhs_eq_zero he

theorem forward_apply (hu : CAt 2 u x) (n : IdS) :
    forward L u x n =
      (∑ i, ∑ j, top L i j x * pds [i, j] (part u n) x) +
      (∑ i, ∑ m, drift L i n m x * pd i (part u m) x) +
      (∑ m, mass L n m x * part u m x) := /-impl-/ by
  change (pd 0 (pd 0 u) x - ((L x).p.acc u x + (L x).lower (jet u (pd 0 u) x))) n = _
  rw [← sub_sub, WP.acc_eq_trace _ hu]
  unfold part
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Coeff.lower,
    Fintype.sum_option, jet_none, jet_pd, top, drift, mass,
    pds_apply [_, _] hu, pd_apply _ (hu.diff (by decide)), Complex.real_smul,
    neg_mul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg, neg_add_rev, ← add_assoc]
  rfl

theorem adjoint_apply (m : IdS) :
    adjoint L u x m =
      (∑ i, ∑ j, pds [i, j] (fun y => top L i j y * part u m y) x) -
      (∑ i, ∑ n, pd i (fun y => drift L i n m y * part u n y) x) +
      (∑ n, mass L n m x * part u n x) := /-impl-/ by
  simp only [adjoint, top, drift, mass, part, neg_mul, pd_neg, Finset.sum_neg_distrib,
    sub_neg_eq_add, Complex.real_smul]
  rfl

theorem adjoint_congr (he : u =ᶠ[𝓝 x] v) : adjoint L u x = adjoint L v x := /-impl-/ by
  funext j
  unfold adjoint
  apply congrArg₂ (· - ·)
  · apply congrArg₂ (· + ·) <;> refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
    · exact pds_congr _ (he.mono fun _ h => congrArg (_ • ·) (congrFun h _))
    · exact pd_congr _ (he.mono fun _ h => congrArg (_ • ·) (congrFun h _))
  · exact Finset.sum_congr rfl fun _ _ => congrArg (_ • ·) (congrFun he.self_of_nhds _)

theorem adjoint_local (he : u =ᶠ[𝓝 x] 0) : adjoint L u x = 0 := /-impl-/ by
  rw [adjoint_congr he]
  funext j
  simp [adjoint, pds_zero, pd_const]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Operator
