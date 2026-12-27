module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker
public import Mathlib.Topology.Instances.ZMod

/-!
# Census notions

A packet of cyclotomic divisibility data and two finite sets
for proving primitivity at a reference specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Function

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L] {S : Finset Primes}

section

variable {R R' : Type} [CommRing R] [CommRing R'] [TopologicalSpace R] [TopologicalSpace R']

/-- Columns of relative cocycles with a Plücker divisibility ratio h,
computed using some model. -/
structure Deposited (S : Finset Primes) (ρ : RepMat Γ ι R) (z : L → Γ → ι → R) (h : R) :
    Prop where
  rel j : Relative S ρ (z j)
  backed : ∃ D, Model S ρ D ∧ D.Credit (uncurry ∘ z) h

theorem Deposited.push {ρ : RepMat Γ ι R} {z : L → Γ → ι → R} {h : R}
    (H : Deposited S ρ z h) {f : R →+* R'} (hf : Continuous f) :
    Deposited S (pushM f ρ) (fun j g i => f (z j g i)) (f h) where
  rel j := (H.rel j).push hf
  backed := by
    obtain ⟨_,m,c⟩ := H.backed
    exact ⟨_,m.map f,c.map f⟩

end

variable {p : Primes}

/-- The finite-test solutions. -/
abbrev Shot (S : Finset Primes) (ρ : RepMat Γ ι ℤ_[p]) (n : ℕ) :=
  {z : Γ → ι → ZMod (p.val ^ n) // Relative S (pushM (PadicInt.toZModPow n) ρ) z}

section
omit [Fintype ι] [DecidableEq ι]

/-- The finite-test relations on columns. -/
def knot (z : L → Γ → ι → ℤ_[p]) (n : ℕ) :
    Submodule (ZMod (p.val ^ n)) (L → ZMod (p.val ^ n)) where
  carrier := {a | ∀ g i, ∑ j, a j * PadicInt.toZModPow n (z j g i) = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb g i => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha g i, hb g i, zero_add]
  smul_mem' := fun x _ ha g i => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha g i, mul_zero]

theorem mem_knot (z : L → Γ → ι → ℤ_[p]) (n : ℕ) (a) :
    a ∈ knot z n ↔ ∀ g i, ∑ j, a j * PadicInt.toZModPow n (z j g i) = 0 :=
  Iff.rfl
end

variable {ρ : RepMat Γ ι ℤ_[p]} {D : Screen ℤ_[p] (Γ × ι)}

def Model.shotEquiv (H : Model S ρ D) (n : ℕ) :
    Shot S ρ n ≃ (D.map (PadicInt.toZModPow n)).space (ZMod (p.val ^ n)) where
  toFun z := ⟨uncurry z.val, ((H.map _).finite _).mpr (smallRel_iff.mpr z.property)⟩
  invFun z := ⟨curry z.val, smallRel_iff.mp (((H.map _).finite _).mp z.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Model.finite_shot (H : Model S ρ D) (n : ℕ) : Finite (Shot S ρ n) :=
  Finite.of_equiv _ (H.shotEquiv n).symm

theorem Deposited.finite_shot {z : L → Γ → ι → ℤ_[p]} {h : ℤ_[p]}
    (H : Deposited S ρ z h) (n : ℕ) : Finite (Shot S ρ n) :=
  H.backed.choose_spec.1.finite_shot n

/-- Sufficient count estimates for primitivity. -/
def Census {B : Type} [Fintype B] (S : B → Finset Primes) (ρ : B → RepMat Γ ι ℤ_[p])
    (z : B → L → Γ → ι → ℤ_[p]) : Prop :=
  ∃ n : ℕ,
    (∏ b, Nat.card (knot (z b) n)) < p.val ^ n ∧
    ((∀ b, Finite (Shot (S b) (ρ b) n)) →
      ∏ b, ((p.val ^ n) ^ Fintype.card ι * Nat.card (knot (z b) n)) ≤
        ∏ b, Nat.card (Shot (S b) (ρ b) n))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
