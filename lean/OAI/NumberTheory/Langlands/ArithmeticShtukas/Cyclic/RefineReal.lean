module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Realizes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refinement
import Mathlib.Tactic.FieldSimp

/-!
# Refinement localization arithmetic

For a rank-`r` modification, refine it with a full flag in the
`r`-dimensional quotient. For upwards modification read in reverse,
a flag in the quotient of the larger lattice by the smaller one.
The fiber flag Euler factors are respectively `vand(-z∘x)` and
`vand(z∘x)` where `x` enumerates in the *word* order.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

variable {n : ℕ} {E K : Type} [Field K]

/-- Euler factor in the refinement fiber. -/
def refineEuler (z : E → Fin n → K) (s : Step n E) (x : Fin s.rank → Fin n) : K :=
  if s.down then vand (-(z s.factor ∘ x)) else vand (z s.factor ∘ x)

lemma finer_dimension (s : Step n E) :
    s.rank * (n-1) = s.dim + 2 * s.rank.choose 2 := by
  rw [Step.dim, Nat.add_comm (s.rank * _)]
  have h : 2 * s.rank.choose 2 = s.rank * (s.rank - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one _)]
  rw [h, ← mul_add]
  have := s.rank_pos
  have := s.rank_le
  congr 1
  omega

variable [NeZero n]

lemma finer_wordDim (s : Step n E) :
    wordDim (finer s) = s.dim + 2 * s.rank.choose 2 := by
  rw [← finer_dimension]
  simp [wordDim, finer, thin, dim]

private lemma fine_total (z : E → Fin n → K) (s : Step n E)
    (x : Fin s.rank → Fin n) :
    Fix.total z ((finerChart s).index x) =
      basisFactor z ((finerChart s).index x) *
        (if s.down then ∏ j, atom (z s.factor) (x j) else (-1) ^ s.dim) := by
  rw [Fix.total, basisFactor,
    (finerChart s).prod₂ (fun t i _ => Fix.factor z t i) x x,
    (finerChart s).prod₂ (fun t i _ => basisAtom z t i) x x]
  change (∏ j, Fix.factor z (thin n s.factor s.down) (singlePick (x j))) =
    (∏ j, basisAtom z (thin n s.factor s.down) (singlePick (x j))) * _
  cases h : s.down
  · simp only [Fix.factor, basisAtom, thin, dim, Bool.false_eq_true, ↓reduceIte,
      vand_one, mul_one, Finset.prod_mul_distrib, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [Nat.mul_comm, finer_dimension, pow_add, pow_mul _ 2]
    simp [dim, mul_comm]
  · simp [Fix.factor, basisAtom, thin, vand_one, atom, singlePick]

private lemma total_refine {z : E → Fin n → K} (hz : ∀ e, Function.Injective (z e))
    (s : Step n E) (I : s.Idx) (σ : Equiv.Perm (Fin s.rank)) :
    Fix.total z ((finerChart s).index (inc I ∘ σ)) * basisAtom z s I =
      basisFactor z ((finerChart s).index (inc I ∘ σ)) *
        (Fix.factor z s I * refineEuler z s (inc I)) := by
  rw [fine_total, mul_assoc]
  congr 1
  have v := vand_ne ((hz s.factor).comp (inc_mono I).injective)
  simp only [basisAtom, Fix.factor, refineEuler]
  split
  · rw [show (∏ j, atom (z s.factor) ((inc I ∘ σ) j)) =
        ∏ j, atom (z s.factor) (inc I j) from
          Equiv.prod_comp σ (fun j => atom (z s.factor) (inc I j)),
      prod_atom _ (inc_mono I).injective (range_inc I)]
    field_simp
  · rw [← mul_assoc]

omit [NeZero n] in
lemma refineEuler_perm (z : E → Fin n → K) (s : Step n E)
    (x : Fin s.rank → Fin n) (σ : Equiv.Perm (Fin s.rank)) :
    refineEuler z s (x ∘ σ) = (σ.sign : ℤ) * refineEuler z s x := by
  rw [refineEuler, refineEuler]
  split
  · exact vand_perm (-(z s.factor ∘ x)) σ
  · exact vand_perm (z s.factor ∘ x) σ

private lemma refine_identity {z : E → Fin n → K} (hz : ∀ e, Function.Injective (z e))
    (s : Step n E) (I : s.Idx) (σ : Equiv.Perm (Fin s.rank)) :
    Fix.total z ((finerChart s).index (inc I ∘ σ)) /
      (Fix.factor z s I * refineEuler z s (inc I ∘ σ)) =
      (σ.sign : ℤ) * basisFactor z ((finerChart s).index (inc I ∘ σ)) / basisAtom z s I := by
  have h := total_refine hz s I σ
  have hn := mul_ne_zero (Fix.total_ne_zero hz _) (basisAtom_ne s hz I)
    (a := Fix.total z ((finerChart s).index (inc I ∘ σ)))
  rw [h] at hn
  rw [refineEuler_perm, mul_left_comm (Fix.factor ..)]
  have hσ := sign_mul (R := K) σ.sign
  have hσ' : (((σ.sign : ℤ) : K)) ≠ 0 := by
    intro e; simp [e] at hσ
  rw [div_eq_div_iff (mul_ne_zero hσ' (right_ne_zero_of_mul hn)) (basisAtom_ne s hz I),
    h, mul_mul_mul_comm, hσ, one_mul]

open AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  [BM (Space k)] [Biv (Space k)] [CorrMatrix p k n E]

theorem realizes_refineStep {s : Step n E} {α : Corr p k [s] (finer s)}
    (degree : α.HasDegree (-(s.rank.choose 2 : ℤ)))
    (loc : ∀ x I, Corr.loc α ((finerChart s).index x) (Idxs.singleton s I) =
      Fix.total (Fix.z ℚ) ((finerChart s).index x) *
        ∑ σ : Equiv.Perm (Fin s.rank), if x = inc I ∘ σ then
          1 / (Fix.factor (Fix.z ℚ) s I * refineEuler (Fix.z ℚ) s (inc I ∘ σ))
        else 0) :
    Realizes α (refineStep s) := by
  refine ⟨.of degree ?_, fun b a => ?_⟩
  · rw [finer_wordDim, wordDim_cons, wordDim_nil]; omega
  obtain ⟨x, rfl⟩ := (finerChart s).index.surjective b
  obtain ⟨I, rfl⟩ := (Idxs.singleton s).surjective a
  rw [loc, refineStep_apply, antisym, Matrix.of_apply, basis_single,
    Rat.cast_sum, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split
  · subst x
    rw [Rat.cast_intCast, ← div_eq_mul_inv, mul_one_div]
    exact refine_identity (Fix.z_injective ℚ) s I σ
  · simp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
