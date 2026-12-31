module

public import OAI.Geometry.PlaneColoring.Cover.BeamDefinitions
public import Mathlib.Data.Int.ModEq

/-!
# Crowns, seams and sectors
-/

@[expose] public section

noncomputable section

open Set

namespace OAI.Geometry.PlaneColoring.Cover

variable (H : Cover)

/-- Type D, i.e., a fourfold point with two distinct blockers. -/
def D (x : ℂ) : Prop :=
  (H.M x).card = 4 ∧ ∃ p q, p ≠ q ∧ H.Blocker x p ∧ H.Blocker x q

def Crown (x : ℂ) : Prop :=
  H.D x ∨ (H.M x).card = 5

structure Seam (x : ℂ) (a b : Color) (K : Set ℂ) : Prop where
  mem : x ∈ K
  subset : K ⊆ H a ∩ H b
  compact : IsCompact K
  preconnected : IsPreconnected K
  nontrivial : K.Nontrivial

/-- Sector data. `angle i` is the start of the sector of `color i`. -/
structure Sectors (x : ℂ) where
  n : ℕ
  n_eq : n = (H.M x).card
  crown : H.Crown x
  color : ℤ → Color
  eq_iff {i j} : color i = color j ↔ i ≡ j [ZMOD n]
  mem_iff {a} : a ∈ H.M x ↔ ∃ i, color i = a
  edge_iff {a b} : H.Edge x a b ↔ ∃ i, ({a,b} : Palette) = {color i, color (i+1)}
  angle : ℤ → ℝ
  ang_mono : StrictMono angle
  short (i) : angle (i+1) < angle i + 3
  per (i) : angle (i+n) = angle i + 6
  inHull (i) : ∀ t ∈ Icc (angle i) (angle (i+1)), H.ThroughHull x (color i) t

/-!
## Separation of residual palettes

Take two uncrowned four-color points at distance one. Removing a blocker from each
palette leaves residual palettes that must differ.
-/

/-- At adjacent points of type S, the remaining pairs (what is left
of their palettes after removing the blocker) are different. -/
class ResidualPaletteSeparation (H : Cover) : Prop where
  residual_off_blockers (H) {x y : ℂ} {p q : Palette} :
    dist x y = 1 →
    (H.M x).card = 4 → (H.M y).card = 4 →
    ¬ H.Crown x → ¬ H.Crown y →
    H.Blocker x p → H.Blocker y q →
    H.M x \ p ≠ H.M y \ q

end OAI.Geometry.PlaneColoring.Cover
