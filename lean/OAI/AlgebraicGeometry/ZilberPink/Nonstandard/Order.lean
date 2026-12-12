module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Algebra
public import Mathlib.Algebra.Order.Ring.Defs

/-!
# Order structures
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open Filter
universe u

class HasPreorder (M : World) (K : Type u) [Core.Fits.{u}] [Preorder K] : Prop where
  le_refl : ∀ x : ★ K, x ≤ x
  le_trans : ∀ x y z : ★ K, x ≤ y → y ≤ z → x ≤ z
  lt_iff_le_not_ge : ∀ x y : ★ K, x < y ↔ x ≤ y ∧ ¬y ≤ x

scoped instance starPreorder [M : World] {K : Type u} [Core.Fits.{u}] [Preorder K]
    [HasPreorder M K] : Preorder (★ K) where
  toLE := inferInstance
  toLT := inferInstance
  le_refl := HasPreorder.le_refl
  le_trans := HasPreorder.le_trans
  lt_iff_le_not_ge := HasPreorder.lt_iff_le_not_ge

theorem HasPreorder.event (K : Type u) [Core.Fits.{u}] [Preorder K] :
    ∀ᶠ M in World.good, HasPreorder M K := by
  eventually M =>
  constructor
  · transfer; exact _root_.le_refl
  · transfer; exact Preorder.le_trans
  · transfer; exact Preorder.lt_iff_le_not_ge

class HasPartialOrder (M : World) (K : Type u) [Core.Fits.{u}] [PartialOrder K] : Prop
    extends HasPreorder M K where
  le_antisymm : ∀ x y : ★ K, x ≤ y → y ≤ x → x = y

scoped instance starPartialOrder [M : World] {K : Type u} [Core.Fits.{u}] [PartialOrder K]
    [HasPartialOrder M K] : PartialOrder (★ K) where
  toPreorder := inferInstance
  le_antisymm := HasPartialOrder.le_antisymm

theorem HasPartialOrder.event (K : Type u) [Core.Fits.{u}] [PartialOrder K] :
    ∀ᶠ M in World.good, HasPartialOrder M K := by
  eventually M =>
  refine {
    toHasPreorder := ‡(HasPreorder.event K)
    le_antisymm := ?_ }
  · transfer; exact PartialOrder.le_antisymm

open scoped Classical

class HasLinearOrder (M : World) (K : Type u) [Core.Fits.{u}] [LinearOrder K] : Prop
    extends HasPartialOrder M K where
  le_total : ∀ x y : ★ K, x ≤ y ∨ y ≤ x
  min_def : ∀ x y : ★ K, min x y = if x ≤ y then x else y
  max_def : ∀ x y : ★ K, max x y = if x ≤ y then y else x

scoped instance starLinearOrder [M : World] {K : Type u} [Core.Fits.{u}] [LinearOrder K]
    [HasLinearOrder M K] : LinearOrder (★ K) where
  toPartialOrder := inferInstance
  toMin := inferInstance
  toMax := inferInstance
  toDecidableLE := fun _ _ => Classical.propDecidable _
  le_total := HasLinearOrder.le_total
  min_def := HasLinearOrder.min_def
  max_def := HasLinearOrder.max_def

theorem HasLinearOrder.event (K : Type u) [Core.Fits.{u}] [LinearOrder K] :
    ∀ᶠ M in World.good, HasLinearOrder M K := by
  eventually M =>
  refine {
    toHasPartialOrder := ‡(HasPartialOrder.event K)
    le_total := ?_
    min_def := ?_
    max_def := ?_ }
  · transfer; exact _root_.le_total
  · intro x y
    by_cases h : x ≤ y
    · rw [ite_eq_left h]
      transfer [h]
      exact min_eq_left h
    · rw [ite_eq_right h]
      transfer [h]
      exact min_eq_right (le_of_not_ge h)
  · intro x y
    by_cases h : x ≤ y
    · rw [ite_eq_left h]
      transfer [h]
      exact max_eq_right h
    · rw [ite_eq_right h]
      transfer [h]
      exact max_eq_left (le_of_not_ge h)

theorem strictOrdered_event (K : Type u) [Core.Fits.{u}]
    [Semiring K] [PartialOrder K] [IsStrictOrderedRing K] :
    (World.good).Eventually fun [M : World] =>
      ∀ [HasSemiring M K] [HasPartialOrder M K], IsStrictOrderedRing (★ K) := by
  eventually M =>
  intro _ _
  have := ‡(HasNontrivial.event K)
  refine {
    add_le_add_left := ?_
    le_of_add_le_add_left := ?_
    zero_le_one := ?_
    mul_lt_mul_of_pos_left := ?_
    mul_lt_mul_of_pos_right := ?_ }
  · transfer; exact IsOrderedAddMonoid.add_le_add_left
  · transfer; exact IsOrderedCancelAddMonoid.le_of_add_le_add_left
  · transfer; exact zero_le_one
  · transfer; exact PosMulStrictMono.mul_lt_mul_of_pos_left
  · transfer; exact MulPosStrictMono.mul_lt_mul_of_pos_right

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
