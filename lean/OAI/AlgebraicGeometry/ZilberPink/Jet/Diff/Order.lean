module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Abstract differential operators: order

Part of Jet for Effective Zilber–Pink. For conceptually related symbol arguments with differential operators
in generation, compare OAI.NumberTheory.Transcendence.Schanuel.Osculation.Knots.

We do a dimension argument for differential operators over a field F of
characteristic zero, in possibly multiple representations by flat
connections. To streamline we just use any ring receiving scalars
and derivations with the usual commutation rules.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.Op
open Module

variable {F R : Type*} [Field F] [CharZero F] [Ring R]
    [Module F R] [IsScalarTower F R R]

section
omit [CharZero F]

/-- Commutator with scalar. -/
def cut (b : F) : End F R :=
  LinearMap.mulRight F (b • 1) - b • LinearMap.id

theorem cut_def (b : F) (T : R) : cut b T = T * (b • 1) - b • T := rfl

theorem cut_one (b : F) : cut b (1 : R) = 0 := by
  rw [cut_def, one_mul, sub_self]

theorem cut_mul (b : F) (S T : R) :
    cut b (S*T) = cut b S * T + S * cut b T := by
  simp only [cut_def, sub_mul, mul_sub, mul_assoc, smul_mul_assoc, one_mul]
  abel

end

abbrev Dir (F : Type*) [Field F] [CharZero F] := Derivation ℚ F F

structure OperatorSystem (F R : Type*) [Field F] [CharZero F] [Ring R]
    [Module F R] [IsScalarTower F R R] where
  X : Dir F →ₗ[F] R
  scalar (b : F) (D) : cut b (X D) = D b • 1
  flat (D E) : X D * X E - X E * X D = X ⁅D,E⁆

namespace OperatorSystem

variable (p : OperatorSystem F R) {n : ℕ} {T : R}

/-- Operators of order at most n. -/
def orderSpan : ℕ → Submodule F R
  | 0 => F ∙ (1 : R)
  | n+1 => orderSpan n ⊔ ⨆ D, Submodule.map (LinearMap.mulRight F (p.X D)) (orderSpan n)

theorem orderSpan_le : p.orderSpan n ≤ p.orderSpan (n+1) := by
  rw [orderSpan]
  exact le_sup_left

theorem orderSpan_mono : Monotone p.orderSpan := monotone_nat_of_le_succ fun _ => p.orderSpan_le

theorem mem_zero : T ∈ p.orderSpan 0 ↔ ∃ a : F, a • 1 = T := by
  rw [orderSpan, Submodule.mem_span_singleton]

theorem one (n : ℕ) : 1 ∈ p.orderSpan n :=
  p.orderSpan_mono (Nat.zero_le n) <| p.mem_zero.mpr ⟨1, one_smul _ _⟩

theorem right (h : T ∈ p.orderSpan n) (D) : T * p.X D ∈ p.orderSpan (n+1) := by
  rw [orderSpan]
  exact Submodule.mem_sup_right <| Submodule.mem_iSup_of_mem D ⟨T, h, rfl⟩

theorem entryMatrix (D) : p.X D ∈ p.orderSpan 1 := by
  simpa using p.right (p.one 0) D

theorem orderSpan_cases {motive : R → Prop} (h : T ∈ p.orderSpan (n+1))
    (low : ∀ T ∈ p.orderSpan n, motive T)
    (term : ∀ S ∈ p.orderSpan n, ∀ D, motive (S * p.X D))
    (add : ∀ S T, motive S → motive T → motive (S+T)) :
    motive T := by
  rw [orderSpan] at h
  obtain ⟨S,hs,T,ht,rfl⟩ := Submodule.mem_sup.mp h
  refine add _ _ (low _ hs) <|
    Submodule.iSup_induction _ (motive := motive) ht ?_ (low 0 (zero_mem _)) add
  rintro D _ ⟨V,hV,rfl⟩
  exact term V hV D

theorem rhs (h : T ∈ p.orderSpan n) (b : F) : T * (b • 1) ∈ p.orderSpan n := by
  induction n generalizing T b with
  | zero =>
    obtain ⟨a,rfl⟩ := p.mem_zero.mp h
    rw [smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (p.one 0))
  | succ n ih =>
    apply p.orderSpan_cases h
    · exact fun _ ht => p.orderSpan_le (ih ht b)
    · intro S hs D
      rw [mul_assoc, sub_eq_iff_eq_add.mp ((cut_def _ _).symm.trans (p.scalar b D)), mul_add]
      refine add_mem (p.orderSpan_le (ih hs _)) ?_
      simpa only [mul_assoc, smul_mul_assoc, one_mul] using p.right (ih hs b) D
    · intro _ _ hs ht
      rw [add_mul]
      exact add_mem hs ht

theorem mul {S : R} {m : ℕ} (hs : S ∈ p.orderSpan m) (ht : T ∈ p.orderSpan n) :
    S*T ∈ p.orderSpan (m+n) := by
  induction n generalizing T with
  | zero =>
    obtain ⟨_,rfl⟩ := p.mem_zero.mp ht
    exact p.rhs hs _
  | succ n ih =>
    apply p.orderSpan_cases ht
    · exact fun _ ht => p.orderSpan_le (ih ht)
    · intro T ht D
      rw [← mul_assoc]
      exact p.right (ih ht) D
    · intro _ _ hu hv
      rw [mul_add]
      exact add_mem hu hv

theorem left (D) (ht : T ∈ p.orderSpan n) : p.X D * T ∈ p.orderSpan (n+1) := by
  rw [Nat.add_comm]
  exact p.mul (p.entryMatrix D) ht

theorem cut_zero (h : T ∈ p.orderSpan 0) (b : F) : cut b T = 0 := by
  obtain ⟨_,rfl⟩ := p.mem_zero.mp h
  rw [map_smul, cut_one, smul_zero]

theorem cut_mem (h : T ∈ p.orderSpan (n+1)) (b : F) : cut b T ∈ p.orderSpan n := by
  induction n using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    apply p.orderSpan_cases h
    · intro S hs
      rw [cut_def]
      exact sub_mem (p.rhs hs _) (Submodule.smul_mem _ _ hs)
    · intro S hs D
      rw [cut_mul, p.scalar]
      refine add_mem ?_ (p.rhs hs _)
      cases n with
      | zero => rw [p.cut_zero hs, zero_mul]; exact zero_mem _
      | succ n => exact p.right (ih n (Nat.lt_succ_self n) hs) D
    · simp only [map_add]; exact fun _ _ => add_mem

end OperatorSystem
end OAI.AlgebraicGeometry.ZilberPink.Jet.Op
