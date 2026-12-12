module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.Eigenspaces
import OAI.NumberTheory.ABC.Curve.Hurwitz.TracePairing
import OAI.NumberTheory.ABC.Curve.Hurwitz.Divisibility

/-!
# Regularity and simple poles

Let `p=X-a`. We must exclude a dual element whose product with `p`
is not in the trace lattice, but whose product with `p²` is. In fact
if this latter product is given by `x ∈ A`, then `x` is divisible by
`p`. To see this by `dvd_of_colon`, just check that every element `s`
with `x` dividing `p*s` vanishes on the fiber. Indeed, `p*s` pairs
into `(p²)` with everything, so `s` pairs into `(p)` with everything,
as required.
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

variable {k A : Type*} [Field k] [CharZero k]
  [CommRing A] [IsDomain A] [Algebra k[X] A]
  [Module.Free k[X] A] [Module.Finite k[X] A]

lemma exists_smul_of_traceForm_eq (h : HasCyclicCotangentSpaces A) (a : k) (x : A)
    (l : Dual k[X] A)
    (hx : Algebra.traceForm k[X] A x = (X - C a) • (X - C a) • l) :
    ∃ y, x = (X - C a) • y := by
  have := IsNoetherianRing.of_finite k[X] A
  simp_rw [Algebra.smul_def]
  refine dvd_of_colon h (algebraMap k[X] A (X - C a)) x ?_
  rintro s ⟨b, hb⟩
  rw [mul_comm, ← Algebra.smul_def] at hb
  refine (trace_test a s).mp fun z => ?_
  have hval := DFunLike.congr_fun hx (b * z)
  change (Algebra.trace k[X] A) (x * (b * z)) =
    (X - C a) * ((X - C a) * l (b * z)) at hval
  rw [← mul_assoc, ← hb, smul_mul_assoc, map_smul, smul_eq_mul] at hval
  exact ⟨l (b * z), mul_left_cancel₀ (X_sub_C_ne_zero _) hval⟩

lemma kill_first (h : HasCyclicCotangentSpaces A) (a : k) (c : Coker k A)
    (hc : (X - C a) • (X - C a) • c = 0) :
    (X - C a) • c = 0 := by
  let f := Algebra.traceForm k[X] A
  obtain ⟨l, rfl⟩ := f.range.mkQ_surjective c
  rw [← map_smul, ← map_smul] at hc
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hc
  obtain ⟨x, hx⟩ := hm
  obtain ⟨y, rfl⟩ := exists_smul_of_traceForm_eq h a x l hx
  rw [map_smul] at hx
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ⟨y, smul_right_injective _ (X_sub_C_ne_zero _) hx⟩

public theorem gen_eq (h : HasCyclicCotangentSpaces A) (a : k) :
    (T k A).maxGenEigenspace a = (T k A).eigenspace a := by
  refine le_antisymm (fun c hc => ?_) End.eigenspace_le_maxGenEigenspace
  rcases (End.mem_maxGenEigenspace _ _ _).mp hc with ⟨n, hn⟩
  rw [End.mem_eigenspace_iff]
  suffices (T k A - a • 1) c = 0 from sub_eq_zero.mp this
  clear hc
  induction n generalizing c with
  | zero =>
    have : c = 0 := by simpa using hn
    rw [this, map_zero]
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at hn
    have h2 := ih _ hn
    rw [T_sub_smul_one, T_sub_smul_one] at h2
    rw [T_sub_smul_one]
    exact kill_first h a _ h2

end OAI.NumberTheory.ABC.Curve.Hurwitz.Local
