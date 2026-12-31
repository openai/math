module

public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.NumberTheory.Langlands.Meter.Mul

/-!
# Label cocycles

Definitions corresponding to P2 `fc:lev:cocycle`, for whole wires. In a complete
independent wire system and with standard Borel targets the triangle test encodes
the usual cocycle condition. We do not require a separate test on each finite tuple:
the triangle identities tensor to larger position sets. Reversal follows by cancellation.
Any two edges commute (for disjoint positions by independence, and for overlapping
positions by reversal and triangles), so on any finite set they admit a joint meter;
on its readings, the cocycle equations hold a.s. We use just triangle tests, with
commutation built in locally via `Meter.HasMul`. Likewise `Connects` encodes a joint
cocycle on two kinds of positions (assuming cocycles on each separately); the two tests
give all mixed triangles by reversal.

`S : WireSys C`.
* `S.IsCocycle X p`: label cocycle on nonzero wire `X`.
* `u.edge`: relative labels of a unary label `u`, forming a cocycle.
  `S.Splits X p u` means `p = u.edge`.
* `S.Connects X Y p q r`: connector `r` between cocycles `p`, `q`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C)
  {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

namespace WireSys

variable (X Y Z : C)

/-- Triangle identity for three edges. -/
def Triangle (p : S.Label (X ⊗ₒ Y) G) (q : S.Label (Y ⊗ₒ Z) G)
    (r : S.Label (X ⊗ₒ Z) G) : Prop :=
  (p.cyl12 Z).HasMul (q.lcyl X) (r.cyl13 Y)

/-- A label cocycle on wire X. -/
structure IsCocycle (p : S.Label (X ⊗ₒ X) G) : Prop where
  pos : 0 < S.mass X
  triangle : S.Triangle X X X p p p

/-- Connector (assuming p, q are cocycles). -/
structure Connects (p : S.Label (X ⊗ₒ X) G) (q : S.Label (Y ⊗ₒ Y) G)
    (r : S.Label (X ⊗ₒ Y) G) : Prop where
  left : S.Triangle X X Y p r r
  right : S.Triangle X Y Y r q r

end WireSys

variable [MeasurableInv G]

namespace Meter
variable {S} {X Y : C}

/-- Mixed edge, label u times inverse of label v (on separate positions). -/
def cross (u : S.Label X G) (v : S.Label Y G) : S.Label (X ⊗ₒ Y) G :=
  u.cyl Y * (v.lcyl X)⁻¹

/-- Self-edge of a label: the cocycle split by that unary label. -/
abbrev edge (u : S.Label X G) : S.Label (X ⊗ₒ X) G := u.cross u

end Meter

/-- Splitting of a cocycle. -/
def WireSys.Splits (X : C) (p : S.Label (X ⊗ₒ X) G) (u : S.Label X G) : Prop :=
  p = u.edge

/-- Existence of splitting (in this wire system). -/
def WireSys.CanSplit (X : C) (p : S.Label (X ⊗ₒ X) G) : Prop :=
  ∃ u, S.Splits X p u

end OAI.NumberTheory.Langlands
