/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Algebra.Group.Defs
Copyright (c) 2014 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura, Simon Hudon, Mario Carneiro
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Operations

/-!
# Algebra structures

For ★K to carry an algebraic structure externally, we certify those
operations with the corresponding laws. The certification is an
eventual fact for each fixed K.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open Filter
universe u

private theorem bump [M : World] (n : ℕ) :
    Core.num M (n+1) = ☆((⬡(Core.num M n)).succ) :=
  Core.num_succ M n

private theorem bump' [M : World] (n : ℕ) :
    Core.num M n.succ = ☆((⬡(Core.num M n)).succ) :=
  bump n

private theorem zpos [M : World] (n : ℕ) :
    Core.znum M n = (Core.num M n : ★ ℤ) :=
  Core.znum_pos M n

private theorem zneg [M : World] (n : ℕ) :
    Core.znum M (.negSucc n) = ☆(Int.negSucc ⬡(Core.num M n)) :=
  Core.znum_neg M n

class HasMonoid (M : World) (K : Type u) [Core.Fits.{u}] [Monoid K] : Prop where
  mul_assoc : ∀ x y z : ★ K, x*y*z = x*(y*z)
  one_mul : ∀ x : ★ K, 1*x = x
  mul_one : ∀ x : ★ K, x*1 = x
  npow_zero : ∀ x : ★ K, x^0 = 1
  npow_succ : ∀ (n : ℕ) (x : ★ K), x^(n+1) = x^n*x

scoped instance starMonoid [M : World] {K : Type u} [Core.Fits.{u}] [Monoid K] [HasMonoid M K] :
    Monoid (★ K) where
  toMul := inferInstance
  toOne := inferInstance
  toNPow := inferInstance
  mul_assoc := HasMonoid.mul_assoc
  one_mul := HasMonoid.one_mul
  mul_one := HasMonoid.mul_one
  npow_zero := HasMonoid.npow_zero
  npow_succ := HasMonoid.npow_succ

theorem HasMonoid.event (K : Type u) [Core.Fits.{u}] [Monoid K] :
    ∀ᶠ M in World.good, HasMonoid M K := by
  eventually M =>
  constructor
  · transfer; exact _root_.mul_assoc
  · transfer; exact _root_.one_mul
  · transfer; exact _root_.mul_one
  · transfer; exact pow_zero
  · intro n x
    transfer [bump n]
    subst_vars
    exact pow_succ _ _

class HasCommMonoid (M : World) (K : Type u) [Core.Fits.{u}] [CommMonoid K] : Prop
    extends HasMonoid M K where
  mul_comm : ∀ x y : ★ K, x*y = y*x

scoped instance starCommMonoid [M : World] {K : Type u} [Core.Fits.{u}] [CommMonoid K]
    [HasCommMonoid M K] : CommMonoid (★ K) where
  toMonoid := inferInstance
  mul_comm := HasCommMonoid.mul_comm

theorem HasCommMonoid.event (K : Type u) [Core.Fits.{u}] [CommMonoid K] :
    ∀ᶠ M in World.good, HasCommMonoid M K := by
  eventually M =>
  refine {
    toHasMonoid := ‡(HasMonoid.event K)
    mul_comm := ?_ }
  · transfer; exact _root_.mul_comm

class HasAddCommMonoid (M : World) (K : Type u) [Core.Fits.{u}] [AddCommMonoid K] : Prop where
  add_assoc : ∀ x y z : ★ K, x+y+z = x+(y+z)
  zero_add : ∀ x : ★ K, 0+x = x
  add_zero : ∀ x : ★ K, x+0 = x
  nsmul_zero : ∀ x : ★ K, 0 • x = 0
  nsmul_succ : ∀ (n : ℕ) (x : ★ K), (n+1) • x = n • x + x
  add_comm : ∀ x y : ★ K, x+y = y+x

scoped instance starAddCommMonoid [M : World] {K : Type u} [Core.Fits.{u}] [AddCommMonoid K]
    [HasAddCommMonoid M K] : AddCommMonoid (★ K) where
  toAdd := inferInstance
  toZero := inferInstance
  toNSMul := inferInstance
  add_assoc := HasAddCommMonoid.add_assoc
  zero_add := HasAddCommMonoid.zero_add
  add_zero := HasAddCommMonoid.add_zero
  nsmul_zero := HasAddCommMonoid.nsmul_zero
  nsmul_succ := HasAddCommMonoid.nsmul_succ
  add_comm := HasAddCommMonoid.add_comm

theorem HasAddCommMonoid.event (K : Type u) [Core.Fits.{u}] [AddCommMonoid K] :
    ∀ᶠ M in World.good, HasAddCommMonoid M K := by
  eventually M =>
  constructor
  · transfer; exact _root_.add_assoc
  · transfer; exact _root_.zero_add
  · transfer; exact _root_.add_zero
  · transfer; exact zero_nsmul
  · intro n x
    transfer [bump n]
    subst_vars
    exact succ_nsmul _ _
  · transfer; exact _root_.add_comm

class HasAddCommGroup (M : World) (K : Type u) [Core.Fits.{u}] [AddCommGroup K] : Prop
    extends HasAddCommMonoid M K where
  sub_eq_add_neg : ∀ x y : ★ K, x - y = x + -y
  zsmul_zero' : ∀ x : ★ K, (0 : ℤ) • x = 0
  zsmul_succ' : ∀ (n : ℕ) (x : ★ K), (n.succ : ℤ) • x = (n : ℤ) • x + x
  zsmul_neg' : ∀ (n : ℕ) (x : ★ K), Int.negSucc n • x = -((n.succ : ℤ) • x)
  neg_add_cancel : ∀ x : ★ K, -x + x = 0

scoped instance starAddCommGroup [M : World] {K : Type u} [Core.Fits.{u}] [AddCommGroup K]
    [HasAddCommGroup M K] : AddCommGroup (★ K) where
  toAddCommMonoid := inferInstance
  toNeg := inferInstance
  toSub := inferInstance
  toZSMul := inferInstance
  sub_eq_add_neg := HasAddCommGroup.sub_eq_add_neg
  zsmul_zero' := HasAddCommGroup.zsmul_zero'
  zsmul_succ' := HasAddCommGroup.zsmul_succ'
  zsmul_neg' := HasAddCommGroup.zsmul_neg'
  neg_add_cancel := HasAddCommGroup.neg_add_cancel

theorem HasAddCommGroup.event (K : Type u) [Core.Fits.{u}] [AddCommGroup K] :
    ∀ᶠ M in World.good, HasAddCommGroup M K := by
  eventually M =>
  refine {
    toHasAddCommMonoid := ‡(HasAddCommMonoid.event K)
    sub_eq_add_neg := ?_
    zsmul_zero' := ?_
    zsmul_succ' := ?_
    zsmul_neg' := ?_
    neg_add_cancel := ?_ }
  · transfer; exact _root_.sub_eq_add_neg
  · transfer; exact SubNegMonoid.zsmul_zero'
  · intro n x
    transfer [zpos n.succ, zpos n, bump' n]
    subst_vars
    exact SubNegMonoid.zsmul_succ' _ _
  · intro n x
    transfer [zneg n, zpos n.succ, bump' n]
    subst_vars
    exact SubNegMonoid.zsmul_neg' _ _
  · transfer; exact _root_.neg_add_cancel

class HasSemiring (M : World) (K : Type u) [Core.Fits.{u}] [Semiring K] : Prop
    extends HasAddCommMonoid M K, HasMonoid M K where
  zero_mul : ∀ x : ★ K, 0*x = 0
  mul_zero : ∀ x : ★ K, x*0 = 0
  left_distrib : ∀ x y z : ★ K, x*(y+z) = x*y+x*z
  right_distrib : ∀ x y z : ★ K, (x+y)*z = x*z+y*z
  natCast_zero : ((0 : ℕ) : ★ K) = 0
  natCast_succ : ∀ n : ℕ, (↑(n+1) : ★ K) = ↑n+1

scoped instance starSemiring [M : World] {K : Type u} [Core.Fits.{u}] [Semiring K]
    [HasSemiring M K] : Semiring (★ K) where
  toAddCommMonoid := inferInstance
  toMonoid := inferInstance
  toNatCast := inferInstance
  zero_mul := HasSemiring.zero_mul
  mul_zero := HasSemiring.mul_zero
  left_distrib := HasSemiring.left_distrib
  right_distrib := HasSemiring.right_distrib
  natCast_zero := HasSemiring.natCast_zero
  natCast_succ := HasSemiring.natCast_succ

theorem HasSemiring.event (K : Type u) [Core.Fits.{u}] [Semiring K] :
    ∀ᶠ M in World.good, HasSemiring M K := by
  eventually M =>
  refine {
    toHasAddCommMonoid := ‡(HasAddCommMonoid.event K)
    toHasMonoid := ‡(HasMonoid.event K)
    zero_mul := ?_
    mul_zero := ?_
    left_distrib := ?_
    right_distrib := ?_
    natCast_zero := ?_
    natCast_succ := ?_ }
  · transfer; exact MulZeroClass.zero_mul
  · transfer; exact MulZeroClass.mul_zero
  · transfer; exact mul_add
  · transfer; exact add_mul
  · transfer; exact Nat.cast_zero
  · intro n
    transfer [bump n]
    subst_vars
    exact Nat.cast_succ _

class HasCommSemiring (M : World) (K : Type u) [Core.Fits.{u}] [CommSemiring K] : Prop
    extends HasSemiring M K, HasCommMonoid M K

scoped instance starCommSemiring [M : World] {K : Type u} [Core.Fits.{u}] [CommSemiring K]
    [HasCommSemiring M K] : CommSemiring (★ K) where
  toSemiring := inferInstance
  mul_comm := HasCommMonoid.mul_comm

theorem HasCommSemiring.event (K : Type u) [Core.Fits.{u}] [CommSemiring K] :
    ∀ᶠ M in World.good, HasCommSemiring M K := by
  eventually M =>
  exact {
    toHasSemiring := ‡(HasSemiring.event K)
    __ := ‡(HasCommMonoid.event K) }

class HasRing (M : World) (K : Type u) [Core.Fits.{u}] [Ring K] : Prop
    extends HasSemiring M K, HasAddCommGroup M K where
  intCast_ofNat : ∀ n : ℕ, ((n : ℤ) : ★ K) = n
  intCast_negSucc : ∀ n : ℕ, (Int.negSucc n : ★ K) = -(↑(n+1) : ★ K)

scoped instance starRing [M : World] {K : Type u} [Core.Fits.{u}] [Ring K]
    [HasRing M K] : Ring (★ K) where
  toSemiring := inferInstance
  __ := starAddCommGroup
  toIntCast := inferInstance
  intCast_ofNat := HasRing.intCast_ofNat
  intCast_negSucc := HasRing.intCast_negSucc

theorem HasRing.event (K : Type u) [Core.Fits.{u}] [Ring K] :
    ∀ᶠ M in World.good, HasRing M K := by
  eventually M =>
  refine {
    toHasSemiring := ‡(HasSemiring.event K)
    __ := ‡(HasAddCommGroup.event K)
    intCast_ofNat := ?_
    intCast_negSucc := ?_ }
  · intro n
    transfer [zpos n]
    subst_vars
    exact AddGroupWithOne.intCast_ofNat _
  · intro n
    transfer [zneg n, bump n]
    subst_vars
    exact AddGroupWithOne.intCast_negSucc _

class HasCommRing (M : World) (K : Type u) [Core.Fits.{u}] [CommRing K] : Prop
    extends HasRing M K, HasCommSemiring M K

scoped instance starCommRing [M : World] {K : Type u} [Core.Fits.{u}] [CommRing K]
    [HasCommRing M K] : CommRing (★ K) where
  toRing := inferInstance
  mul_comm := HasCommMonoid.mul_comm

theorem HasCommRing.event (K : Type u) [Core.Fits.{u}] [CommRing K] :
    ∀ᶠ M in World.good, HasCommRing M K := by
  eventually M =>
  exact {
    toHasRing := ‡(HasRing.event K)
    __ := ‡(HasCommSemiring.event K) }

class HasNontrivial (M : World) (K : Type u) [Core.Fits.{u}] [Nontrivial K] : Prop where
  exists_pair_ne : ∃ x y : ★ K, x ≠ y

scoped instance starNontrivial [M : World] {K : Type u} [Core.Fits.{u}] [Nontrivial K]
    [HasNontrivial M K] : Nontrivial (★ K) where
  exists_pair_ne := HasNontrivial.exists_pair_ne

theorem HasNontrivial.event (K : Type u) [Core.Fits.{u}] [Nontrivial K] :
    ∀ᶠ M in World.good, HasNontrivial M K := by
  eventually M =>
  constructor
  · transfer; exact Nontrivial.exists_pair_ne

class HasField (M : World) (K : Type u) [Core.Fits.{u}] [Field K] : Prop
    extends HasCommRing M K, HasNontrivial M K where
  div_eq_mul_inv : ∀ x y : ★ K, x / y = x * y⁻¹
  zpow_zero' : ∀ x : ★ K, x ^ (0 : ℤ) = 1
  zpow_succ' : ∀ (n : ℕ) (x : ★ K), x ^ (n.succ : ℤ) = x ^ (n : ℤ) * x
  zpow_neg' : ∀ (n : ℕ) (x : ★ K), x ^ (Int.negSucc n) = (x ^ (n.succ : ℤ))⁻¹
  mul_inv_cancel : ∀ x : ★ K, x ≠ 0 → x*x⁻¹ = 1
  inv_zero : (0 : ★ K)⁻¹ = 0

scoped instance starField [M : World] {K : Type u} [Core.Fits.{u}] [Field K]
    [HasField M K] : Field (★ K) where
  toCommRing := inferInstance
  toNontrivial := inferInstance
  toInv := inferInstance
  toDiv := inferInstance
  toZPow := inferInstance
  toNNRatCast := inferInstance
  toRatCast := inferInstance
  nnqsmul q x := (q : ★ K) * x
  qsmul q x := (q : ★ K) * x
  div_eq_mul_inv := HasField.div_eq_mul_inv
  zpow_zero' := HasField.zpow_zero'
  zpow_succ' := HasField.zpow_succ'
  zpow_neg' := HasField.zpow_neg'
  mul_inv_cancel := HasField.mul_inv_cancel
  inv_zero := HasField.inv_zero

theorem HasField.event (K : Type u) [Core.Fits.{u}] [Field K] :
    ∀ᶠ M in World.good, HasField M K := by
  eventually M =>
  refine {
    toHasCommRing := ‡(HasCommRing.event K)
    toHasNontrivial := ‡(HasNontrivial.event K)
    div_eq_mul_inv := ?_
    zpow_zero' := ?_
    zpow_succ' := ?_
    zpow_neg' := ?_
    mul_inv_cancel := ?_
    inv_zero := ?_ }
  · transfer; exact _root_.div_eq_mul_inv
  · transfer; exact DivInvMonoid.zpow_zero'
  · intro n x
    transfer [zpos n.succ, zpos n, bump' n]
    subst_vars
    exact DivInvMonoid.zpow_succ' _ _
  · intro n x
    transfer [zneg n, zpos n.succ, bump' n]
    subst_vars
    exact DivInvMonoid.zpow_neg' _ _
  · transfer; exact DivisionRing.mul_inv_cancel
  · transfer; exact DivisionRing.inv_zero

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
