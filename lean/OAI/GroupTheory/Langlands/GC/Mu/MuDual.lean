module

public import OAI.GroupTheory.Langlands.GC.Roots
public import OAI.GroupTheory.Langlands.GC.Character
import OAI.GroupTheory.Langlands.GC.Coprime
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Roots as dualizing group
-/

public section

namespace OAI.GroupTheory.Langlands.GC.Mu

open NumberTheory.Langlands

variable {K : Type} [Field K] (p : ℕ) [hp : Fact p.Prime]

theorem divisible : Divisible (Mu K p) := by
  intro n
  induction n using Nat.recOnMul with
  | zero => exact fun h ↦ (h rfl).elim
  | one => exact fun _ x ↦ ⟨x, one_smul _ x⟩
  | prime q hq =>
    intro _ x
    by_cases he : q = p
    · subst q
      obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (val x) hp.out.pos
      obtain ⟨m,h⟩ := root x
      have hz' : z ^ p ^ (1+m) = 1 := by rw [pow_add,pow_one,pow_mul,hz,h]
      obtain ⟨y,rfl⟩ := exists_val hz'
      exact ⟨y,ext (by rw [val_nsmul,hz])⟩
    · obtain ⟨m,h⟩ := primary x
      exact exists_smul (((Nat.coprime_primes hq hp.out).mpr he).pow_right _) x h
  | mul a b i j =>
    intro hn x
    obtain ⟨y,rfl⟩ := i (left_ne_zero_of_mul hn) x
    obtain ⟨z,rfl⟩ := j (right_ne_zero_of_mul hn) y
    exact ⟨z,mul_smul ..⟩

variable [CharZero K]

theorem good {n m} (h : m ∣ p ^ n) : GoodTorsion (Mu K p) m := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) h⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure K) m
  obtain ⟨k,hk⟩ := h
  have hz' : z ^ p ^ n = 1 := by rw [hk,pow_mul,hz.pow_eq_one,one_pow]
  obtain ⟨x,rfl⟩ := exists_val hz'
  refine ⟨x, Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero
    (ext (by rw [val_nsmul,val_zero,hz.pow_eq_one])))
    (hz.dvd_of_pow_eq_one _ (by rw [← val_nsmul,addOrderOf_nsmul_eq_zero,val_zero])), ?_⟩
  intro y hy
  obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := val y) (by rw [← val_nsmul,hy,val_zero])
  exact ⟨i, ext (by rw [natCast_zsmul,val_nsmul,hi])⟩

end OAI.GroupTheory.Langlands.GC.Mu
