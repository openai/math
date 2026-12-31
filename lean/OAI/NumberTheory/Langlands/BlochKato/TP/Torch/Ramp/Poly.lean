module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div

/-!
# Short polynomials
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open Polynomial

variable {K : Type*} [Field K] {p q : K[X]} {d k l : ℕ} {x y : K}

def Short (p : K[X]) (d : ℕ) : Prop := p.degree < d

theorem Short.mono (h : Short p d) (le : d ≤ k) : Short p k :=
  lt_of_lt_of_le h (by exact_mod_cast le)

theorem Short.add (h : Short p d) (h' : Short q d) : Short (p+q) d :=
  (degree_add_le ..).trans_lt (max_lt h h')

theorem Short.sub (h : Short p d) (h' : Short q d) : Short (p-q) d :=
  (degree_sub_le ..).trans_lt (max_lt h h')

theorem short_iff : Short p d ↔ ∀ n ≥ d, p.coeff n = 0 :=
  degree_lt_iff_coeff_zero _ _

theorem Short.coeff (h : Short p d) {n} (le : d ≤ n) : p.coeff n = 0 :=
  short_iff.mp h n le

theorem short_zero (d) : Short (0 : K[X]) d :=
  short_iff.mpr (by simp)

theorem Short.eq_zero (h : Short p 0) : p = 0 := by
  ext n
  rw [coeff_zero, h.coeff (Nat.zero_le _)]

theorem Short.tay (h : Short p d) (x) : Short (taylor x p) d := by
  rwa [Short, degree_taylor]

theorem tay_cancel (x) (p : K[X]) : taylor x (taylor (-x) p) = p := by
  rw [taylor_taylor, add_neg_cancel, taylor_zero]

theorem tay_cancel' (x) (p : K[X]) : taylor (-x) (taylor x p) = p := by
  rw [taylor_taylor, neg_add_cancel, taylor_zero]

def pack (k : ℕ) (f : ℕ → K) : K[X] :=
  ∑ n ∈ Finset.range k, monomial n (f n)

theorem coeff_pack (k : ℕ) (f : ℕ → K) (n) :
    (pack k f).coeff n = if n < k then f n else 0 := by
  simp [pack, finsetSum_coeff, coeff_monomial]

theorem short_pack (k : ℕ) (f : ℕ → K) : Short (pack k f) k :=
  short_iff.mpr (fun _ h => by rw [coeff_pack, ite_eq_right h.not_gt])

def Vanish (x : K) (k : ℕ) (p : K[X]) : Prop := (X - C x)^k ∣ p

theorem vanish_iff : Vanish x k p ↔ ∀ n < k, (taylor x p).coeff n = 0 := by
  rw [← X_pow_dvd_iff]
  constructor
  · rintro ⟨q,rfl⟩
    rw [taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
    exact dvd_mul_right _ _
  · rintro ⟨q,e⟩
    refine ⟨taylor (-x) q, ?_⟩
    rw [← tay_cancel' x p, e, taylor_mul, taylor_pow, taylor_X, map_neg, ← sub_eq_add_neg]

theorem vanish_sub :
    Vanish x k (p-q) ↔ ∀ n < k, (taylor x p).coeff n = (taylor x q).coeff n := by
  simp [vanish_iff, sub_eq_zero]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
