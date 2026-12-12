module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.TraceBounds
import OAI.NumberTheory.ABC.Curve.Hurwitz.Reduction
import OAI.NumberTheory.Transcendence.Shared.SpecCycle

/-!
# Trace test for vanishing on a fiber

For the affine algebra `A` finite free over `k[X]`, pair elements
by taking the trace of the product.

By compatibility of trace with reduction, the elements pairing
into `(X-a)` with everything are exactly those nilpotent modulo
`(X-a)`. We spell out a short proof, using char zero so that
traces of powers detect nilpotence of a matrix. Here
`OAI.NumberTheory.Transcendence.SpecCycle.matrix_nilpotent_iff_trace_pow` already
gives this criterion.
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

variable {k A : Type*} [Field k] [CommRing A] [Algebra k[X] A]

/-- Reduction mod X-a of a multiplication matrix. It vanishes iff the
corresponding element does, as one sees by applying to 1. -/
lemma eval_leftMul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι k[X] A) (a : k) (x : A) :
    (evalRingHom a).mapMatrix (Algebra.leftMulMatrix b x) = 0 ↔
      algebraMap k[X] A (X - C a) ∣ x := by
  rw [RingHom.mapMatrix_apply]
  constructor
  · intro h
    change ∃ y, x = _ * y
    simp_rw [← Algebra.smul_def]
    rw [exists_smul_iff b]
    intro i
    rw [dvd_iff_isRoot]
    change (evalRingHom a) _ = 0
    rw [← mul_one x, ← congrFun (Algebra.leftMulMatrix_mulVec_repr b x 1) i,
      RingHom.map_mulVec, h, Matrix.zero_mulVec, Pi.zero_apply]
  · rintro ⟨y, rfl⟩
    rw [← Algebra.smul_def, map_smul]
    ext i j
    simp

variable [CharZero k] [Module.Free k[X] A] [Module.Finite k[X] A]

lemma trace_pow_test (a : k) (x : A) :
    (∀ i : ℕ, X - C a ∣ Algebra.trace k[X] A (x ^ (i + 1))) ↔
    ∃ n : ℕ, algebraMap k[X] A (X - C a) ∣ x ^ n := by
  classical
  let b := Module.Free.chooseBasis k[X] A
  simp_rw [← eval_leftMul_eq_zero b, map_pow]
  rw [← IsNilpotent, OAI.NumberTheory.Transcendence.SpecCycle.matrix_nilpotent_iff_trace_pow]
  simp_rw [Algebra.trace_eq_matrix_trace b, dvd_iff_isRoot]
  change (∀ i, (evalRingHom a) _ = 0) ↔ _
  simp_rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow]

public theorem trace_test (a : k) (x : A) :
    (∀ y : A, X - C a ∣ Algebra.traceForm k[X] A x y) ↔
    ∃ n : ℕ, algebraMap k[X] A (X - C a) ∣ x ^ n := by
  constructor
  · intro h
    exact (trace_pow_test a x).mp fun i => by
      rw [pow_succ']
      exact h (x ^ i)
  · rintro ⟨n, hn⟩ y
    have h : algebraMap k[X] A (X - C a) ∣ (x * y) ^ n := by
      rw [mul_pow]
      exact dvd_mul_of_dvd_left hn _
    rw [Algebra.traceForm_apply]
    simpa using (trace_pow_test a (x * y)).mpr ⟨n, h⟩ 0

end OAI.NumberTheory.ABC.Curve.Hurwitz.Local
