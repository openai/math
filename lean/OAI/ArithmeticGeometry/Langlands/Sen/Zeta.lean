module

public import OAI.NumberTheory.Langlands.QpBar
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# A generator of the Tate module of roots of unity
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

variable (p : ℕ) [Fact p.Prime]

private lemma rootLift (n : ℕ) (x : QpBar p) (hx : IsPrimitiveRoot x (p ^ n)) :
    ∃ y, IsPrimitiveRoot y (p ^ (n + 1)) ∧ y ^ p = x := by
  have hp := Fact.out (p := p.Prime)
  cases n with
  | zero =>
    obtain ⟨y, hy⟩ := HasEnoughRootsOfUnity.prim (M := QpBar p) (n := p)
    refine ⟨y, by simpa using hy, ?_⟩
    rw [hy.pow_eq_one]
    simpa using hx.pow_eq_one.symm
  | succ n =>
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp.pos
    have : orderOf y = p ^ (n + 1 + 1) := by
      apply orderOf_eq_prime_pow
      · rw [pow_succ', pow_mul, hy]
        exact hx.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hp.ne_zero)
          (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self _))
      · rw [pow_succ', pow_mul, hy, hx.pow_eq_one]
    exact ⟨y, this ▸ IsPrimitiveRoot.orderOf y, hy⟩

private opaque rootSystem :
    { z : ℕ → QpBar p // ∀ n, IsPrimitiveRoot (z n) (p ^ n) ∧ z (n + 1) ^ p = z n } := by
  let z : ∀ n, {x : QpBar p // IsPrimitiveRoot x (p ^ n)} :=
    Nat.rec ⟨1, by rw [pow_zero]; exact .one⟩ fun n x ↦
      ⟨(rootLift p n x x.property).choose, (rootLift p n x x.property).choose_spec.1⟩
  exact ⟨_, fun n ↦ ⟨(z n).property, (rootLift p n _ (z n).property).choose_spec.2⟩⟩

/-- A fixed compatible system of primitive `p^n`-th roots. -/
public def zeta (n : ℕ) : QpBar p :=
  (rootSystem p).1 n

public lemma zeta_primitive (n : ℕ) : IsPrimitiveRoot (zeta p n) (p ^ n) :=
  ((rootSystem p).2 n).1

@[simp] public lemma zeta_succ_pow (n : ℕ) : zeta p (n + 1) ^ p = zeta p n :=
  ((rootSystem p).2 n).2

@[simp] public lemma zeta_zero : zeta p 0 = 1 := by
  simpa using (zeta_primitive p 0).pow_eq_one

public lemma zeta_add_pow (m n : ℕ) : zeta p (m + n) ^ (p ^ n) = zeta p m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, zeta_succ_pow, ih]

end OAI.ArithmeticGeometry.Langlands.Sen
