module

public import OAI.NumberTheory.HeckeWeil.T.Core.Fold

/-! “General” and “perfect” price books. This type factors some of the rules
of `OAI.NumberTheory.HeckeWeil.T.Price` to work on arbitrary (not necessarily Euclidean) site types. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot

open HeckeWeil.T Transcendence.Tensor

variable {E K : Type} [Field K]

/-- Pricing rules except direct sums. -/
structure General (d : E → E → ℝ) (C : Tariff K) (p : Book E K) : Prop where
  val_eq_bot {X : Type} [Finite X] {L : Layout E X} {T : X → K} : p.val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    p.val (L.prod M) (tmul T U) = p.val L T + p.val M U
  val_smul {X : Type} [Finite X] (L : Layout E X) (a : K) (T) :
    p.val L (a • T) = C.scalar a + p.val L T
  val_mv {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
      {A : Matrix Y X K} (h : IsLocal L M A) (T) :
    p.val M (mv A T) ≤ p.val L T + C.feeOp A
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout E Y) (a b : E) (T) :
    p.val ((Layout.atom b X).prod L) T ≤
      p.val ((Layout.atom a X).prod L) T + ↑(d a b * Real.log (Nat.card X))

/-- Price with direct sum formula at its endogenous rate. -/
structure Perfect (d : E → E → ℝ) (C : Tariff K) (p : Book E K) : Prop
    extends General d C p where
  split {s : Finset E} : s.Nonempty → Split p s (p.rate s)

end OAI.NumberTheory.BSD.C02.Rot
