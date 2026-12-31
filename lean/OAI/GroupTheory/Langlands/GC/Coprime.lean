module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Inverting prime-to-p multipliers
-/

public section

namespace OAI.GroupTheory.Langlands.GC

variable {A : Type} [AddCommGroup A] {n m : ℕ}

theorem exists_inv_smul (A : Type) [AddCommGroup A] (h : n.Coprime m) :
    ∃ a : ℤ, ∀ x : A, m • x = 0 → n • (a • x) = x := by
  obtain ⟨a,b,e⟩ := h.isCoprime
  refine ⟨a, fun x hx ↦ ?_⟩
  have u := congrArg (fun z : ℤ ↦ z • x) e
  change (_ + _) • x = (1 : ℤ) • x at u
  rw [add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,hx,smul_zero,add_zero,
    one_smul] at u
  rw [smul_comm,u]

theorem exists_smul (h : n.Coprime m) (x : A) (hx : m • x = 0) :
    ∃ y, n • y = x :=
  let ⟨_,h⟩ := exists_inv_smul A h
  ⟨_,h x hx⟩

theorem eq_zero_coprime (h : n.Coprime m) {x : A} (hx : n • x = 0) (hx' : m • x = 0) :
    x = 0 := by
  obtain ⟨_,h⟩ := exists_inv_smul A h
  rw [← h x hx',smul_comm,hx,smul_zero]

end OAI.GroupTheory.Langlands.GC
