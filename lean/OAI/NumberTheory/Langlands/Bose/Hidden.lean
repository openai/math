module

public import OAI.NumberTheory.Langlands.Bose.Roots.RootShift
import Mathlib.Algebra.CharP.Lemmas

/-! # Truncation under combinations -/

public section
namespace OAI.NumberTheory.Langlands.Bose

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {ι : Type} [Fintype ι]

theorem CutOK.of_char {n}
    (h : ∃ l k : ℕ, l.Prime ∧ CharP K l ∧ n = l^k) : CutOK K n := by
  obtain ⟨l, k, h, _, rfl⟩ := h
  have : Fact l.Prime := ⟨h⟩
  intro _ B _ _ a b
  rcases subsingleton_or_nontrivial B with _ | _
  · exact Subsingleton.elim _ _
  have : CharP B l := by
    constructor
    intro i
    rw [← map_natCast (algebraMap K B), map_eq_zero, CharP.cast_eq_zero_iff K l]
  exact add_pow_char_pow ..

theorem CutOK.sum_pow {n} (h : CutOK K n) (hn : n ≠ 0) (u : ι → A) :
    (∑ i, u i)^n = ∑ i, u i ^ n :=
  map_sum (⟨⟨fun a => a^n, zero_pow hn⟩, h hn A⟩ : A →+ A) u _

namespace Roots.Hidden

variable {E : Type} {q : ℕ} {s : Back E K A}

theorem sum {u : ι → A} (hq : CutOK K q) (h : ∀ i, Hidden q s (u i)) :
    Hidden q s (∑ i, u i) := by
  intro hn g hg c
  rw [hq.sum_pow hn u, Finset.sum_mul, map_sum]
  exact Finset.sum_eq_zero fun i _ => h i hn g hg c

theorem mul_left {a : A} (h : Hidden q s a) (b : A) : Hidden q s (b*a) := by
  intro hn g hg c
  rw [mul_pow, mul_comm (b^q), mul_assoc]
  exact h hn g hg _

theorem smul {a : A} (h : Hidden q s a) (b : K) : Hidden q s (b • a) := by
  rw [Algebra.smul_def]
  exact h.mul_left _

end Roots.Hidden
end OAI.NumberTheory.Langlands.Bose
