module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# p-part logarithms

`alog p A` is the valuation at p of the cardinality. On finite groups it
is additive on short exact sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-- The valuation at p of the order. -/
def alog (p : Nat.Primes) (A : Type*) : ℕ := padicValNat p (Nat.card A)

open Function

variable (p : Nat.Primes) {A B C : Type*}

lemma alog_congr (e : A ≃ B) : alog p A = alog p B :=
  congrArg (padicValNat p) (Nat.card_congr e)

lemma alog_of_card {n : ℕ} (h : Nat.card A = p.1 ^ n) : alog p A = n := by
  rw [alog, h, padicValNat.prime_pow]


lemma alog_unique (A : Type*) [Nonempty A] [Subsingleton A] : alog p A = 0 :=
  alog_of_card p (by rw [Nat.card_unique, pow_zero])

lemma alog_prod (A B : Type*) [Nonempty A] [Nonempty B] [Finite A] [Finite B] :
    alog p (A × B) = alog p A + alog p B := by
  rw [alog, Nat.card_prod]
  exact padicValNat.mul Nat.card_pos.ne' Nat.card_pos.ne'

lemma alog_pi {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, Nonempty (A i)] [∀ i, Finite (A i)] :
    alog p ((i : ι) → A i) = ∑ i, alog p (A i) := by
  classical
  simp only [alog, Nat.card_pi]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      padicValNat.mul Nat.card_pos.ne' (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.card_pos.ne'), ih]

section exact
variable [AddGroup B] [AddGroup C]
  {G : Type*} [FunLike G B C] [AddMonoidHomClass G B C]
  {f : A → B} {g : G}

lemma equiv_prod_of_exact (h : Exact f g) (hf : Injective f) (hg : Surjective g) :
    Nonempty (B ≃ A × C) := by
  obtain ⟨s, hs⟩ := hg.hasRightInverse
  refine ⟨(Equiv.ofBijective (fun x : A × C ↦ f x.1 + s x.2) ⟨?_, ?_⟩).symm⟩

  · rintro ⟨a,c⟩ ⟨a',c'⟩ (e : f a + s c = f a' + s c')
    have e' := congrArg g e
    rw [map_add, map_add, h.apply_apply_eq_zero, h.apply_apply_eq_zero, zero_add, zero_add, hs, hs] at e'
    subst c'
    exact Prod.ext (hf (add_right_cancel e)) rfl
  · intro b
    obtain ⟨a, ha⟩ := (h (b - s (g b))).mp (by rw [map_sub, hs, sub_self])
    exact ⟨(a, g b), sub_eq_iff_eq_add.mp ha.symm |>.symm⟩

lemma card_of_exact (h : Exact f g) (hf : Injective f) (hg : Surjective g) :
    Nat.card B = Nat.card A * Nat.card C :=
  (Nat.card_congr (equiv_prod_of_exact h hf hg).some).trans (Nat.card_prod ..)

lemma finite_of_exact [Finite A] [Finite C] (h : Exact f g) (hf : Injective f)
    (hg : Surjective g) : Finite B :=
  Finite.of_equiv _ (equiv_prod_of_exact h hf hg).some.symm

lemma alog_exact [Nonempty A] [Finite A] [Finite C] (h : Exact f g) (hf : Injective f)
    (hg : Surjective g) : alog p B = alog p A + alog p C :=
  (alog_congr p (equiv_prod_of_exact h hf hg).some).trans (alog_prod ..)

end exact

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
