module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config

/-!
# Common coefficients: variable scheme and bills

Abstract variable and request indices; site plan and price weights. Shapes
independent of placement. The scores on requests are obtained by multiplying
these weights by step. Sensors I, side clauses J, record indices W.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

/-- Oscillators. Wire = sensor, sign, then cut (`none`) or strip (`some j`). -/
abbrev Wire (I J : Type) := I × Bool × Option J

/-- Requests on one strip. Center (`none`), side (inl), records. -/
abbrev Arm (W : Type) := Option (W ⊕ W)

/-- Requests: special or strip. -/
abbrev Request (I J W : Type) := I ⊕ (I × Bool × J × Arm W)

/-- Sites, one for the ticket and one for each record or request. Kept distinct
until placement. -/
abbrev Symbol (I J W : Type) := Option (W ⊕ Request I J W)

/-- Price weights for a realization. Rows and powers each pay the specified
*signed* price times normalized exponent; each request `ask` times normalized
exponent, plus `extra` on the special request (small-leg index).

Can also be used for archimedean estimates. -/
@[ext]
structure Price (I J W L : Type) where
  row : Wire I J → ℝ
  pow : Wire I J → ℝ
  ask : Request I J W → ℝ
  ticket : L → ℝ
  extra : I → ℕ → ℝ

namespace Config

variable {I J W L : Type} (r : Config I J W)

def requestPoint : Request I J W → Plane
  | .inl _ => r.point
  | .inr (_, _, _, none) => 0
  | .inr (i, s, j, some (.inl w)) => (r.side i s j w).1
  | .inr (_, _, _, some (.inr w)) => r.w w

def sites : Symbol I J W → Plane
  | none => 0
  | some (.inl w) => r.w w
  | some (.inr x) => r.requestPoint x

def price (degree : I → ℕ) (n : ℕ) (ticket : L → ℝ) (penalty : I → ℕ → ℝ) :
    Price I J W L where
  row
    | (i, _, none) => -r.cut i - r.span n * r.far + r.bonus i
    | (i, s, some j) => -r.d i s j - r.span n * r.near
  pow
    | (i, _, none) => r.cut i - r.span n * r.far + r.bonus i
    | (i, s, some j) => r.d i s j - r.span n * r.far
  ask
    | .inl i => degree i * r.h i
    | .inr (i, s, j, none) => r.d i s j
    | .inr (i, s, j, some (.inl w)) => (r.side i s j w).2
    | .inr (i, s, j, some (.inr _)) => r.d i s j
  ticket := ticket
  extra i k := -penalty i k

end Config

namespace Price

variable {I J W L : Type} (p : Price I J W L)

/-- Added charge, per small exponent index. -/
def correction : Request I J W → ℕ → ℝ := Sum.elim p.extra 0

def inRate (w : Wire I J) : ℝ := if w.2.1 then p.row w else p.pow w

def outRate (w : Wire I J) : ℝ := if w.2.1 then p.pow w else p.row w

end Price

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
