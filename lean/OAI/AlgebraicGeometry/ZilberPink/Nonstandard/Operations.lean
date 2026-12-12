module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.World
public import Mathlib.Algebra.Field.Defs

/-!
# Arithmetic operations

These primitive operations are available at all worlds.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

universe u v

variable [M : World] [Core.Fits.{u}] {K : Type u}

/-- Internal types preserve inhabitance. -/
scoped instance starNE [Nonempty K] : Nonempty (★ K) :=
  Core.simple_ne K inferInstance _

scoped instance starZero [Zero K] : Zero (★ K) := ⟨☆(0 : K)⟩
scoped instance starOne [One K] : One (★ K) := ⟨☆(1 : K)⟩
scoped instance starNeg [Neg K] : Neg (★ K) := ⟨fun x => ☆(-x)⟩
scoped instance starInv [Inv K] : Inv (★ K) := ⟨fun x => ☆(x⁻¹)⟩

scoped instance starAdd [Add K] : Add (★ K) := ⟨fun x y => ☆(x + y)⟩
scoped instance starMul [Mul K] : Mul (★ K) := ⟨fun x y => ☆(x * y)⟩
scoped instance starSub [Sub K] : Sub (★ K) := ⟨fun x y => ☆(x - y)⟩
scoped instance starDiv [Div K] : Div (★ K) := ⟨fun x y => ☆(x / y)⟩
scoped instance starLE [LE K] : LE (★ K) := ⟨fun x y => ☆(x ≤ y)⟩
scoped instance starLT [LT K] : LT (★ K) := ⟨fun x y => ☆(x < y)⟩
scoped instance starMin [Min K] : Min (★ K) := ⟨fun x y => ☆(min x y)⟩
scoped instance starMax [Max K] : Max (★ K) := ⟨fun x y => ☆(max x y)⟩

section
variable [Core.Fits.{v}] {L : Type v}

scoped instance starPow [Pow K L] : Pow (★ K) (★ L) := ⟨fun x y => ☆(x ^ y)⟩
scoped instance starSMul [SMul K L] : SMul (★ K) (★ L) := ⟨fun x y => ☆(x • y)⟩

end

/-! ### Internal casts -/

@[coe, implicit_reducible] def ncast [NatCast K] (n : ★ ℕ) : ★ K :=
  letI : Nonempty K := ⟨Nat.cast 0⟩
  ☆((n : K))

scoped instance starCoeNat [NatCast K] : CoeTail (★ ℕ) (★ K) := ⟨ncast⟩

@[coe, implicit_reducible] def zcast [IntCast K] (z : ★ ℤ) : ★ K :=
  letI : Nonempty K := ⟨Int.cast 0⟩
  ☆((z : K))

scoped instance starCoeInt [IntCast K] : CoeTail (★ ℤ) (★ K) := ⟨zcast⟩

@[coe, implicit_reducible] def qcast [RatCast K] (q : ★ ℚ) : ★ K :=
  letI : Nonempty K := ⟨Rat.cast 0⟩
  ☆((q : K))

scoped instance starCoeRat [RatCast K] : CoeTail (★ ℚ) (★ K) := ⟨qcast⟩

/-! ### External numerosities

Iterated operations use the same numeral construction.
-/

scoped instance starNPow [Pow K ℕ] : NPow (★ K) :=
  ⟨fun n x => x ^ Core.num M n⟩

scoped instance starNSMul [SMul ℕ K] : NSMul (★ K) :=
  ⟨fun n x => Core.num M n • x⟩

scoped instance starZPow [Pow K ℤ] : ZPow (★ K) :=
  ⟨fun z x => x ^ Core.znum M z⟩

scoped instance starZSMul [SMul ℤ K] : ZSMul (★ K) :=
  ⟨fun z x => Core.znum M z • x⟩

scoped instance starNatCast [NatCast K] : NatCast (★ K) :=
  ⟨fun n => ncast (Core.num M n)⟩

scoped instance starIntCast [IntCast K] : IntCast (★ K) :=
  ⟨fun z => zcast (Core.znum M z)⟩

scoped instance starRatCast [Field K] : RatCast (★ K) :=
  ⟨fun q => (q.num : ★ K) / q.den⟩

scoped instance starNNRatCast [Field K] : NNRatCast (★ K) :=
  ⟨fun q => (q.num : ★ K) / q.den⟩

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
