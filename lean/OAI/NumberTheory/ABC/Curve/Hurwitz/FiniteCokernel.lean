module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.TraceBounds
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.RingTheory.AdjoinRoot

/-!
# Finite-dimensional trace defect

The trace embedding of the affine algebra into its dual has full
rank over the polynomial ring, so the trace cokernel is a finite
torsion module and in particular finite dimensional over the
constants. This part doesn't need smoothness or algebraic closure.
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

variable (k : Type*) [Field k]

-- Compare similar use of Smith coefficients for ideals in
-- Mathlib.LinearAlgebra.FreeModule.Norm.
lemma finite_quotient {D : Type*} [AddCommGroup D] [Module k D] [Module k[X] D]
    [IsScalarTower k k[X] D]
    {ι : Type*} [Finite ι] (b : Basis ι k[X] D)
    (M : Submodule k[X] D) (h : finrank k[X] M = finrank k[X] D) :
    Module.Finite k (D ⧸ M) := by
  have : ∀ i, Module.Finite k (k[X] ⧸ Ideal.span {Submodule.smithNormalFormCoeffs b h i}) :=
    fun i => (AdjoinRoot.powerBasis (Submodule.smithNormalFormCoeffs_ne_zero b h i)).finite
  exact Module.Finite.equiv ((M.quotientEquivPiSpan b h).symm.restrictScalars k)

variable (A : Type*) [CharZero k] [CommRing A] [IsDomain A]
variable [Algebra k[X] A] [Module.Free k[X] A] [Module.Finite k[X] A]

public theorem injective_traceForm : Function.Injective (Algebra.traceForm k[X] A) := by
  refine (injective_iff_map_eq_zero _).mpr fun x h => ?_
  by_contra hx
  obtain ⟨p, hp, y, hy⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := k[X]) x).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hx)
  have h' := DFunLike.congr_fun h y
  rw [Algebra.traceForm_apply, ← hy, Algebra.trace_algebraMap, nsmul_eq_mul] at h'
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') hp h'

public theorem finite_coker : Module.Finite k (Coker k A) := by
  let b := Module.Free.chooseBasis k[X] A
  apply finite_quotient k b.dualBasis
  rw [LinearMap.finrank_range_of_inj (injective_traceForm k A)]
  exact b.toDualEquiv.finrank_eq

end OAI.NumberTheory.ABC.Curve.Hurwitz.Local
