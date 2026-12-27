module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic

/-!
# Formal substitution with holomorphic scalar coefficients

At the level of formal expansions we need finite identities in a
complex-linear category. We give the coefficient proofs directly,
using Taylor coefficients of powers as structure coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory


namespace BSD.P3.ArcCat
open Vol Finset

/-- Coefficient of degree n in the Taylor series at z of
`(g - g(z))^k`. -/
def tcoef (g : ℂ → ℂ) (z : ℂ) (k n : ℕ) : ℂ :=
  iteratedDeriv n (fun w => (g w - g z)^k) z / n.factorial

variable {g : ℂ → ℂ} {z : ℂ}

lemma tcoef_zero (g : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    tcoef g z 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [tcoef,iteratedDeriv_const]

lemma tcoef_add (hg : AnalyticAt ℂ g z) (i j n : ℕ) :
    tcoef g z (i+j) n =
      ∑ p ∈ antidiagonal n, tcoef g z i p.1 * tcoef g z j p.2 := by
  have h (k : ℕ) : ContDiffAt ℂ n (fun w => (g w - g z)^k) z :=
    ((hg.sub analyticAt_const).pow k).contDiffAt
  simp only [tcoef,pow_add]
  rw [iteratedDeriv_fun_mul (h i) (h j),div_eq_mul_inv,sum_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  have eq : (n.choose k : ℂ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  have ne (m : ℕ) : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  dsimp only
  rw [← div_eq_mul_inv,div_mul_div_comm,div_eq_div_iff (ne n) (mul_ne_zero (ne _) (ne _))]
  rw [← eq]; ring

lemma tcoef_vanish (hg : AnalyticAt ℂ g z) {k n : ℕ} (h : n < k) :
    tcoef g z k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [tcoef_add hg]
    refine sum_eq_zero ?_
    rintro ⟨i,_|j⟩ hp
    · simp [tcoef]
    · rw [mem_antidiagonal] at hp
      rw [ih (by omega),zero_mul]

private lemma sum_triangle {M : Type*} [AddCommMonoid M] (n : ℕ)
    (a : ℕ × ℕ → M) (h : ∀ p, n < p.1 + p.2 → a p = 0) :
    ∑ k ∈ range (n+1), ∑ p ∈ antidiagonal k, a p =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), a (i,j) := by
  rw [← sum_biUnion,← sum_product _ _ a]
  · apply sum_subset
    · intro p; simp; omega
    · intro p _ hp
      apply h
      simpa [Nat.lt_succ_iff] using hp
  · intro i _ j _ ne
    exact disjoint_left.mpr (fun _ hi hj =>
      ne ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj)))

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] {X Y Z : C}

/-- Formal substitution of the centered Taylor series. -/
def substTaylor (g : ℂ → ℂ) (z : ℂ) (f : Series X Y) : Series X Y :=
  fun n => ∑ k ∈ range (n+1), tcoef g z k n • f k

@[simp] lemma substTaylor_const (g : ℂ → ℂ) (z : ℂ) (f : X ⟶ Y) :
    substTaylor g z (Formal.const f) = Formal.const f :=
  Formal.ext (by intro; simp [substTaylor,Formal.const_apply,smul_ite,tcoef_zero,ite_smul])

lemma substTaylor_add (g : ℂ → ℂ) (z : ℂ) (f f' : Series X Y) :
    substTaylor g z (f+f') = substTaylor g z f + substTaylor g z f' :=
  Formal.ext (by intro; simp [substTaylor,smul_add,sum_add_distrib])

lemma substTaylor_apply (hg : AnalyticAt ℂ g z) (f : Series X Y)
    {m n : ℕ} (h : m ≤ n) :
    substTaylor g z f m = ∑ k ∈ range (n+1), tcoef g z k m • f k :=
  sum_subset (range_mono (Nat.succ_le_succ h))
    (fun _ _ hk => by rw [mem_range] at hk; rw [tcoef_vanish hg (by omega),zero_smul])

lemma substTaylor_zero (g : ℂ → ℂ) (z : ℂ) (f : Series X Y) :
    substTaylor g z f 0 = f 0 := by simp [substTaylor,tcoef_zero]

theorem substTaylor_comp (hg : AnalyticAt ℂ g z)
    (f : Series X Y) (f' : Series Y Z) :
    substTaylor g z (f ≫ f') = substTaylor g z f ≫ substTaylor g z f' := by
  apply Formal.ext; intro n
  let s := range (n+1)
  rw [substTaylor,Formal.comp_apply]
  calc
    _ = ∑ k ∈ s, ∑ p ∈ antidiagonal k,
          tcoef g z (p.1+p.2) n • (f p.1 ≫ f' p.2) := by
      refine sum_congr rfl fun k _ => ?_
      rw [Formal.comp_apply,smul_sum]
      exact sum_congr rfl (fun _ hp => by rw [mem_antidiagonal.mp hp])
    _ = ∑ i ∈ s, ∑ j ∈ s, tcoef g z (i+j) n • (f i ≫ f' j) :=
      sum_triangle n _ (fun _ h => by rw [tcoef_vanish hg h,zero_smul])
    _ = ∑ p ∈ antidiagonal n, ∑ i ∈ s, ∑ j ∈ s,
          (tcoef g z i p.1 * tcoef g z j p.2) • (f i ≫ f' j) := by
      rw [sum_comm (s := antidiagonal n)]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm (s := antidiagonal n)]
      exact sum_congr rfl (fun j _ => by rw [tcoef_add hg,sum_smul])
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      rw [substTaylor_apply hg f (by omega : p.1 ≤ n),
        substTaylor_apply hg f' (by omega : p.2 ≤ n), Preadditive.sum_comp]
      simp [Preadditive.comp_sum,s,smul_smul,mul_comm]

end BSD.P3.ArcCat

end OAI.NumberTheory.BirchSwinnertonDyer
