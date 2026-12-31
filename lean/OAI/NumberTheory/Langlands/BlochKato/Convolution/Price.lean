module

public import Mathlib.Data.EReal.Operations
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
public import OAI.NumberTheory.Langlands.CutObs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space

/-!
# Price interface for convolution

The arithmetic part of FC9 sw-prices:D8 (`Price`, subobject convention).
A price is height corrected by Busemann pairings against references on
marker factors. We work with bounded approximants to the references; see
`Price.Sound` for the precise lower bound used.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open ArithmeticIntersections.Packet
open scoped Pointwise

namespace Price

variable {S : Space}

/-- Basic laws of price on finite cuts. -/
structure Core (p : Cut S → EReal) : Prop where
  ne_bot (X) : p X ≠ ⊥
  bot : p ⊥ = 0
  submod (X Y) : p (X ⊔ Y) + p (X ⊓ Y) ≤ p X + p Y
  prod (X Y) : p (X.prod Y) = p X + p Y

/-- Price with bounded references on the marker set `u`. -/
structure Sound (p : Cut S → EReal) (h : S.Gauge) (u : Set Wire) (C : ℝ) : Prop
    extends Core p where
  local_set : Local u
  nonneg : 0 ≤ C
  neutral {X} : Apart u X → h.Flat X → p X = 0
  lower {A X} : Apart u A → h.Flat A → A ≤ X →
    ((-C * (X.rk - A.rk) : ℝ) : EReal) ≤ p X

/-- Passive lower stability of price at any fixed cut `Y`: in particular
lsc in the original interval (if passive includes the unit). -/
def Reset (p : Cut S → EReal) (h : S.Gauge) (u : Set Wire)
    (passive : Ivl S → Prop) : Prop :=
  ∀ ⦃I : Ivl S⦄, I.Bare → Apart u I → h.FlatI I →
    ∀ ⦃Y⦄, I.Has Y → ∀ a : ℝ, a < p Y → ∃ K : ℝ, 0 ≤ K ∧
      ∀ ⦃P : Ivl S⦄, P.Bare → Apart (u, I, Y) P → h.FlatI P → passive P →
        ∀ ⦃X⦄, (I ⊗ᵥ P).Has X →
          ((P.rk * a - K * dist X (I.rect P Y P.hi) : ℝ) : EReal) ≤ p X

/-- Exact tensor pricing of a cross (sum of cylinders) with separate
references. Here `p` is product price, `q, r` the factor prices, and
`u, v` disjoint marker-wire sets (all local). -/
def SumLaw (p q r : Cut S → EReal) (u v : Set Wire) : Prop :=
  ∀ ⦃K L : Finset Key⦄, ∀ A B : Cut S, A = Cut.axis K → B = Cut.axis L →
    A.Bare → B.Bare →
    ∀ ⦃X Y⦄, X ≤ A → Y ≤ B → Apart (u, A, X) (v, B, Y) →
      q X ≠ ⊤ → r Y ≠ ⊤ →
        p (X ⊗ᵤ B ⊔ A ⊗ᵤ Y) =
          q X * ((B.rk - Y.rk : ℝ) : EReal) + ((A.rk - X.rk : ℝ) : EReal) * r Y

end Price
end OAI.NumberTheory.Langlands.BlochKato.Convolution

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution.Price

open ArithmeticIntersections.Packet
open scoped Pointwise

noncomputable section

variable {S : Space}

/-- Price corrected by the real-valued total reference pairing J. -/
def adjust (h : S.Gauge) (J : Cut S → ℝ) (X : Cut S) : EReal :=
  h.cut X - (J X : EReal)

/-- Tensor law on a sum of cylinders, for combined references J
and the separate references J₁ and J₂. -/
def CorrectCross (h : S.Gauge) (J J₁ J₂ : Cut S → ℝ) (u v : Set Wire) : Prop :=
  ∀ A B X Y : Cut S, X ≤ A → Y ≤ B → A.Bare → B.Bare →
    Apart (u, A, X) (v, B, Y) →
    h.cut A ≠ ⊤ → h.cut B ≠ ⊤ → h.cut X ≠ ⊤ → h.cut Y ≠ ⊤ →
      J (X ⊗ᵤ B ⊔ A ⊗ᵤ Y) =
        J₁ X * (B.rk - Y.rk) + (A.rk - X.rk) * J₂ Y + J₁ A * Y.rk + X.rk * J₂ B

/-- Inputs needed to deduce the price rules from reference pairings. -/
structure Correct (h : S.Gauge) (J : Cut S → ℝ) (u : Set Wire) (C : ℝ) : Prop where
  local_set : Local u
  nonneg : 0 ≤ C
  submod (X Y) : adjust h J (X ⊔ Y) + adjust h J (X ⊓ Y) ≤ adjust h J X + adjust h J Y
  prod (X Y) : J (X.prod Y) = J X + J Y
  axis (K) : J (Cut.axis K) = 0
  lipschitz (X Y) : |J X - J Y| ≤ C * dist X Y
  neutral {X} : Apart u X → h.Flat X → J X = 0
  passive : CorrectCross h J J (fun _ => 0) u ∅

end

end OAI.NumberTheory.Langlands.BlochKato.Convolution.Price
