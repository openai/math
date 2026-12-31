module

public import OAI.Geometry.PlaneColoring.LocalPalettes
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Tangents, through tangents, beams and contacts

The beams and contacts at a crown are described using real lifts of tangent angles,
measured in sixths of a turn.
-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable (H : Cover)

/-- `ray t` is a tangent direction. -/
def Tangent (x : ℂ) (a : Color) (t : ℝ) : Prop :=
  ∃ᶠ y in beam x t, y ∈ H a

/-- `ray t` is a through tangent. -/
def ThroughTangent (x : ℂ) (a : Color) (t : ℝ) : Prop :=
  ∃ᶠ y in beam x t, y ∈ connectedComponentIn (H a) x

def Through (x : ℂ) (a : Color) : Prop :=
  ∃ t, H.ThroughTangent x a t

def Solid (x : ℂ) (a : Color) : Prop :=
  ∃ t s, H.ThroughTangent x a t ∧ H.ThroughTangent x a s ∧
    ray t ≠ ray s ∧ ray t ≠ -ray s

def Tame (x : ℂ) (a : Color) : Prop :=
  a ∈ H.M x ∧ ∃ c, ∀ t, H.Tangent x a t → 0 ≤ ⟪ray c, ray t⟫_ℝ

def Pointed (x : ℂ) (a : Color) : Prop :=
  a ∈ H.M x ∧ ∃ c, ∀ t, H.Tangent x a t → 0 < ⟪ray c, ray t⟫_ℝ

/-- Binary opposite beams. We require both colors to be present even after
arbitrary narrowing, as sufficient for the applications. -/
def R (x : ℂ) (a b : Color) : Prop :=
  a ≠ b ∧ ∃ t, ∀ c, (H.Tangent x c t ∨ H.Tangent x c (t + 3)) ↔ c = a ∨ c = b

/-- Binary opposite beams at a neighbor. -/
def O (x : ℂ) (a b : Color) : Prop :=
  a ∈ H.M x ∧ b ∈ H.M x ∧ ∃ y, dist x y = 1 ∧ H.R y a b

def Contact (x y : ℂ) (a : Color) : Prop :=
  dist x y = 1 ∧ a ∈ H.M x ∧ a ∈ H.M y

/-- Near sign (at x). -/
def Near (x y : ℂ) (a : Color) : Prop :=
  H.Contact x y a ∧ ∃ z ∈ connectedComponentIn (H a) x, dist z y < 1

/-- Far sign (at x). -/
def Far (x y : ℂ) (a : Color) : Prop :=
  H.Contact x y a ∧ ∃ z ∈ connectedComponentIn (H a) x, 1 < dist z y

/-- Tangent hull membership (intended for pointed colors). -/
def Hull (x : ℂ) (a : Color) (t : ℝ) : Prop :=
  ∃ l r, H.Tangent x a l ∧ H.Tangent x a r ∧ l ≤ t ∧ t ≤ r ∧ r < l + 3

/-- Through hull membership (intended for pointed colors). -/
def ThroughHull (x : ℂ) (a : Color) (t : ℝ) : Prop :=
  ∃ l r, H.ThroughTangent x a l ∧ H.ThroughTangent x a r ∧
    l ≤ t ∧ t ≤ r ∧ r < l + 3

/-!
## Blocker parity classification

At a point with four colors, the blocker pairs form a nonempty matching. At a point
with five colors, they follow a cyclic ordering. Consecutive pairs are blockers with
at most one exception. If that exception occurs, its colors share no edge and all
five colors are solid there.
-/

/-- Conclusion of the parity classification: no sixfold points, blockers at fourfold points
form a nonempty matching, and pair blockers at fivefold points form a pentagon
(possibly minus one edge). -/
class HasParity (H : Cover) : Prop where
  card_le (H) (x : ℂ) : (H.M x).card ≤ 5
  four_exists (H) (x : ℂ) : (H.M x).card = 4 → ∃ p, H.Blocker x p
  four_pair (H) (x : ℂ) : (H.M x).card = 4 → ∀ p, H.Blocker x p → p.card = 2
  four_matching (H) (x : ℂ) : (H.M x).card = 4 →
    ∀ p q, H.Blocker x p → H.Blocker x q → p ≠ q → Disjoint p q
  five (H) (x : ℂ) : (H.M x).card = 5 →
    ∃ a b c d e : Color, H.M x = {a,b,c,d,e} ∧ [a,b,c,d,e].Nodup ∧
      (∀ p : Palette, p.card = 2 → p ≠ {a,e} →
        (H.Blocker x p ↔ p ∈ [{a,b},{b,c},{c,d},{d,e}])) ∧
      (¬ H.Blocker x {a,e} → ¬ H.Edge x a e ∧ ∀ i ∈ H.M x, H.Solid x i)

end OAI.Geometry.PlaneColoring.Cover
