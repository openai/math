module
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Finset

variable {σ I : Type}

/-- Weak composition. -/
@[ext] structure Parts (I : Type) [Fintype I] (n : ℕ) where
  val : I → ℕ
  total : ∑ i, val i = n

variable [Fintype I]

namespace Parts

variable {n : ℕ}

instance : CoeFun (Parts I n) (fun _ => I → ℕ) := ⟨val⟩

def subtypeEquiv : Parts I n ≃ {f : I → ℕ // ∑ i, f i = n} :=
  ⟨fun p => ⟨p.val, p.total⟩, fun f => ⟨f.val, f.property⟩, fun _ => rfl, fun _ => rfl⟩

def symEquiv : Sym I n ≃ Parts I n :=
  (Sym.equivNatSumOfFintype I n).trans subtypeEquiv.symm

instance : Fintype (Parts I n) := Fintype.ofEquiv _ symEquiv

lemma card : Fintype.card (Parts I n) = (Fintype.card I + n - 1).choose n := by
  rw [← Fintype.card_congr symEquiv, Sym.card_sym_eq_choose]

def whole (o : I) (n : ℕ) : Parts I n where
  val i := if o = i then n else 0
  total := by simp

lemma whole_self (o : I) : whole o n o = n := ite_eq_left rfl

lemma whole_ne {o i : I} (h : o ≠ i) : whole o n i = 0 := ite_eq_right h

instance [Nonempty I] : Nonempty (Parts I n) := ⟨whole (Classical.ofNonempty) n⟩

end Parts

/-- Register: assign numbers to slots σ repeated in copies I, with
totals D per slot. -/
abbrev Reg (I : Type) [Fintype I] (D : σ → ℕ) := ∀ s, Parts I (D s)

namespace Reg

variable {D : σ → ℕ}

/-- Multidegree concentrated in one copy. -/
def pure (D : σ → ℕ) (o : I) : Reg I D := fun _ => .whole o _

/-- Row restricted to one copy. -/
def copy (m : Reg I D) (i : I) : σ → ℕ := fun s => m s i

variable [Fintype σ]

/-- Product of multinomial coefficients (valuation will control loss
in averaging). -/
def mult (m : Reg I D) : ℕ := ∏ s, Nat.multinomial univ (m s)

lemma mult_pos (m : Reg I D) : 0 < m.mult := prod_pos fun _ _ => Nat.multinomial_pos ..

/-- Exponents identifying register elements as monomials. -/
def expo (m : Reg I D) : (I × σ) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => m j.2 j.1

@[simp] lemma expo_apply (m : Reg I D) (i : I) (s : σ) : m.expo (i,s) = m s i := by
  simp [expo]

lemma expo_inj : Function.Injective (expo (I := I) (D := D)) := by
  intro a b h
  ext s i
  rw [← expo_apply, ← expo_apply, h]

end Reg
end OAI.NumberTheory.EllipticRank.Apex
