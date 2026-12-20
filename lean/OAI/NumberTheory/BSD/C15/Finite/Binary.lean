module

public import OAI.NumberTheory.BSD.C15.PK.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Homogenize

/-!
# Binary forms in the literal-power calculus

We use ordinary polynomials homogenized to a specified degree. `bval f d p`
evaluates a form on a pair, with denominator (`p 0`) first. We provide the
basic identities, integrality and splitting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C15.PK

open Polynomial

variable {W A : Type*} [AddCommMonoid W] [CommRing A]

section general

variable {R : Type*} [CommRing R] [Algebra R A]

def bval (f : R[X]) (d : ℕ) (p : Fin 2 → A) : A :=
  MvPolynomial.aeval ![p 1,p 0] (f.homogenize d)

theorem bval_sum (f : R[X]) (d : ℕ) (p : Fin 2 → A) :
    bval f d p = ∑ i ∈ Finset.range (d+1),
      algebraMap R A (f.coeff i) * (p 1 ^ i * p 0 ^ (d-i)) := by
  rw [bval, homogenize,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, _root_.map_sum]
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

theorem bval_one (d : ℕ) (p : Fin 2 → A) :
    bval (1 : R[X]) d p = p 0 ^ d := by
  simp [bval]

theorem bval_add (f g : R[X]) (d : ℕ) (p : Fin 2 → A) :
    bval (f+g) d p = bval f d p + bval g d p := by
  simp [bval]

theorem bval_sub (f g : R[X]) (d : ℕ) (p : Fin 2 → A) :
    bval (f-g) d p = bval f d p - bval g d p := by
  simp [bval]

theorem bval_C_mul (c : R) (f : R[X]) (d : ℕ) (p : Fin 2 → A) :
    bval (C c * f) d p = algebraMap R A c * bval f d p := by
  simp [bval]

variable {f g : R[X]} {d e : ℕ}

theorem bval_mul (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e) (p : Fin 2 → A) :
    bval (f*g) (d+e) p = bval f d p * bval g e p := by
  rw [bval, homogenize_mul _ _ hf hg, _root_.map_mul]; rfl

theorem bval_pow (hf : f.natDegree ≤ d) (n : ℕ) (p : Fin 2 → A) :
    bval (f^n) (n*d) p = bval f d p ^ n := by
  induction n with
  | zero => simp [bval_one]
  | succ n ih =>
    have hh : (f^n).natDegree ≤ n*d :=
      (natDegree_pow_le ..).trans (Nat.mul_le_mul_left n hf)
    rw [pow_succ, Nat.succ_mul, bval_mul hh hf, ih, pow_succ]

theorem bval_linear (c : R) (p : Fin 2 → A) :
    bval (X - C c) 1 p = evalPencil (some c) p := by
  simp [bval, Algebra.smul_def]

theorem bval_fermat (q : ℕ) (p : Fin 2 → A) :
    bval (X ^ q - X : R[X]) (q+1) p = fermat q p := by
  simp [bval, homogenize_X_pow, fermat, bracket, mul_comm]

theorem bval_map_int (R : Type*) [CommRing R] [Algebra R A] (f : ℤ[X]) (d : ℕ)
    (p : Fin 2 → A) :
    bval (f.map (algebraMap ℤ R)) d p = bval f d p := by
  simp [bval_sum]

end general

theorem Sections.Pair.bval {S : Sections W A} {a : W} {p : Fin 2 → A}
    (hp : S.Pair a p) (f : ℤ[X]) (d : ℕ) :
    S.Sec (d • a) (bval f d p) := by
  rw [bval_sum]
  refine ((hp 0).pow d).zero.sum fun i hi => ?_
  apply Sections.Sec.const_mul _ (S.intCast (f.coeff i))
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (((hp 1).pow i).mul ((hp 0).pow (d-i))).congr
    (by rw [← add_smul, Nat.add_sub_of_le hi']) rfl

section splitting
universe u v

theorem bval_split_field {k : Type v} [Field k] [IsAlgClosed k]
    {f : k[X]} {d : ℕ} (hne : f ≠ 0) (hd : f.natDegree ≤ d) :
    ∃ c : k, c ≠ 0 ∧ ∃ xs : List (Option k), xs.length = d ∧
    ∀ {A : Type u} [CommRing A] [Algebra k A] (p : Fin 2 → A),
      bval f d p = c • (xs.map (evalPencil · p)).prod := by
  induction d generalizing f with
  | zero =>
    obtain ⟨c, rfl⟩ : ∃ c, f = C c := ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
    exact ⟨c, by simpa using hne, [], rfl, by simp [bval, Algebra.smul_def]⟩
  | succ d ih =>
    by_cases h : f.natDegree ≤ d
    · obtain ⟨c, hc, xs, hx, he⟩ := ih hne h
      refine ⟨c, hc, none :: xs, by simp [hx], ?_⟩
      intro A _ _ p
      have h1 : (1 : k[X]).natDegree ≤ 1 := by simp
      conv_lhs =>
        rw [Nat.add_comm d 1, ← one_mul f,
          bval_mul h1 h, bval_one, pow_one, he, mul_smul_comm]
      simp only [List.map_cons, List.prod_cons, evalPencil_none]
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f
        (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
      obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr hx
      have hg : g ≠ 0 := right_ne_zero_of_mul hne
      have hdg : g.natDegree ≤ d := by
        rw [natDegree_mul (left_ne_zero_of_mul hne) hg, natDegree_X_sub_C] at hd
        omega
      obtain ⟨c, hc, xs, hxs, he⟩ := ih hg hdg
      refine ⟨c, hc, some x :: xs, by simp [hxs], ?_⟩
      intro A _ _ p
      conv_lhs =>
        rw [Nat.add_comm d 1,
          bval_mul (natDegree_X_sub_C _).le hdg, bval_linear, he, mul_smul_comm]
      simp only [List.map_cons, List.prod_cons]

theorem bval_split (k : Type v) [Field k] [CharZero k] [IsAlgClosed k]
    {f : ℤ[X]} {d : ℕ} (hne : f ≠ 0) (hd : f.natDegree ≤ d) :
    ∃ c : k, c ≠ 0 ∧ ∃ xs : List (Option k), xs.length = d ∧
    ∀ {A : Type u} [CommRing A] [Algebra k A] (p : Fin 2 → A),
      bval f d p = c • (xs.map (evalPencil · p)).prod := by
  have h : f.map (algebraMap ℤ k) ≠ 0 := by
    rw [← Polynomial.map_zero (algebraMap ℤ k)]
    exact Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ..) |>.ne hne
  simpa only [bval_map_int] using bval_split_field.{u} h (natDegree_map_le.trans hd)

end splitting

end OAI.NumberTheory.BSD.C15.PK
