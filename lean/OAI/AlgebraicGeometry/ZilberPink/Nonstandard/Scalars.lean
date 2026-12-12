module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Order
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Map
public import Mathlib.Analysis.Complex.Basic

/-!
# Core arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open Filter

class BaseArith (M : World) : Prop where
  N : HasCommSemiring M ℕ
  Z : HasCommRing M ℤ
  Q : HasField M ℚ
  R : HasField M ℝ
  C : HasField M ℂ
  orderN : HasLinearOrder M ℕ
  orderZ : HasLinearOrder M ℤ
  orderQ : HasLinearOrder M ℚ
  orderR : HasLinearOrder M ℝ
  NZ : HasAlgebra M ℕ ℤ
  NQ : HasAlgebra M ℕ ℚ
  NR : HasAlgebra M ℕ ℝ
  NC : HasAlgebra M ℕ ℂ
  ZQ : HasAlgebra M ℤ ℚ
  ZR : HasAlgebra M ℤ ℝ
  ZC : HasAlgebra M ℤ ℂ
  QR : HasAlgebra M ℚ ℝ
  QC : HasAlgebra M ℚ ℂ
  RC : HasAlgebra M ℝ ℂ

attribute [scoped instance]
  BaseArith.N
  BaseArith.Z
  BaseArith.Q
  BaseArith.R
  BaseArith.C
  BaseArith.orderN
  BaseArith.orderZ
  BaseArith.orderQ
  BaseArith.orderR
  BaseArith.NZ
  BaseArith.NQ
  BaseArith.NR
  BaseArith.NC
  BaseArith.ZQ
  BaseArith.ZR
  BaseArith.ZC
  BaseArith.QR
  BaseArith.QC
  BaseArith.RC

theorem BaseArith.event : ∀ᶠ M in World.good, BaseArith M := by
  eventually M =>
  exact {
    N := ‡(HasCommSemiring.event ℕ)
    Z := ‡(HasCommRing.event ℤ)
    Q := ‡(HasField.event ℚ)
    R := ‡(HasField.event ℝ)
    C := ‡(HasField.event ℂ)
    orderN := ‡(HasLinearOrder.event ℕ)
    orderZ := ‡(HasLinearOrder.event ℤ)
    orderQ := ‡(HasLinearOrder.event ℚ)
    orderR := ‡(HasLinearOrder.event ℝ)
    NZ := ‡(HasAlgebra.event ℕ ℤ)
    NQ := ‡(HasAlgebra.event ℕ ℚ)
    NR := ‡(HasAlgebra.event ℕ ℝ)
    NC := ‡(HasAlgebra.event ℕ ℂ)
    ZQ := ‡(HasAlgebra.event ℤ ℚ)
    ZR := ‡(HasAlgebra.event ℤ ℝ)
    ZC := ‡(HasAlgebra.event ℤ ℂ)
    QR := ‡(HasAlgebra.event ℚ ℝ)
    QC := ‡(HasAlgebra.event ℚ ℂ)
    RC := ‡(HasAlgebra.event ℝ ℂ)
  }

@[coe, implicit_reducible] def rcast [World] (x : ★ ℝ) : ★ ℂ :=
  ☆((x : ℂ))

scoped instance starCoeReal [World] : CoeTail (★ ℝ) (★ ℂ) := ⟨rcast⟩

variable [M : World] [BaseArith M]

scoped instance algNZ : Algebra (★ ℕ) (★ ℤ) := starAlgebra ℕ ℤ
scoped instance algNQ : Algebra (★ ℕ) (★ ℚ) := starAlgebra ℕ ℚ
scoped instance algNR : Algebra (★ ℕ) (★ ℝ) := starAlgebra ℕ ℝ
scoped instance algNC : Algebra (★ ℕ) (★ ℂ) := starAlgebra ℕ ℂ
scoped instance algZQ : Algebra (★ ℤ) (★ ℚ) := starAlgebra ℤ ℚ
scoped instance algZR : Algebra (★ ℤ) (★ ℝ) := starAlgebra ℤ ℝ
scoped instance algZC : Algebra (★ ℤ) (★ ℂ) := starAlgebra ℤ ℂ
scoped instance algQR : Algebra (★ ℚ) (★ ℝ) := starAlgebra ℚ ℝ
scoped instance algQC : Algebra (★ ℚ) (★ ℂ) := starAlgebra ℚ ℂ
scoped instance algRC : Algebra (★ ℝ) (★ ℂ) := starAlgebra ℝ ℂ

-- Casts as algebra maps.
lemma coeNZ (a : ★ ℕ) : (a : ★ ℤ) = algebraMap (★ ℕ) (★ ℤ) a := rfl
lemma coeNQ (a : ★ ℕ) : (a : ★ ℚ) = algebraMap (★ ℕ) (★ ℚ) a := rfl
lemma coeNR (a : ★ ℕ) : (a : ★ ℝ) = algebraMap (★ ℕ) (★ ℝ) a := rfl
lemma coeNC (a : ★ ℕ) : (a : ★ ℂ) = algebraMap (★ ℕ) (★ ℂ) a := rfl
lemma coeZQ (a : ★ ℤ) : (a : ★ ℚ) = algebraMap (★ ℤ) (★ ℚ) a := rfl
lemma coeZR (a : ★ ℤ) : (a : ★ ℝ) = algebraMap (★ ℤ) (★ ℝ) a := rfl
lemma coeZC (a : ★ ℤ) : (a : ★ ℂ) = algebraMap (★ ℤ) (★ ℂ) a := rfl
lemma coeQR (a : ★ ℚ) : (a : ★ ℝ) = algebraMap (★ ℚ) (★ ℝ) a := rfl
lemma coeQC (a : ★ ℚ) : (a : ★ ℂ) = algebraMap (★ ℚ) (★ ℂ) a := rfl
lemma coeRC (a : ★ ℝ) : (a : ★ ℂ) = algebraMap (★ ℝ) (★ ℂ) a := rfl

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
