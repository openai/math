module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Scale
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring

/-!
# Sections and measurements: ABI
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

/-- Carrier with radius tests; for real radii, used on positive radii. -/
structure Tin (E : Point) where
  X : Type
  [add : AddCommGroup X]
  [mod : Module E.R X]
  B : ℝ → Set X

attribute [instance] Tin.add Tin.mod

variable {E : Point}

/-- Family of rectangles with spectator-width twists.
We allow junk at nonpositive width and for malformed map inputs. -/
structure Reel (E : Point) where
  T : Pin → Tin E
  i (u v : Pin) : (T u).X →ₗ[E.R] (T v).X
  cut (v u p : Pin) : (T v).X →ₗ[E.R] (T u).X

namespace Reel
variable (R : Reel E)

/-- Sections split in the specified way, matching restriction at any cut. -/
structure Splits : Prop where
  refl (u) : 0 < span u → ∀ x, R.i u u x = x
  transit {u v w} : 0 < span u → u ≤ v → v ≤ w → ∀ x, R.i v w (R.i u v x) = R.i u w x
  left {v u p} : Clip v u p → ∀ x, R.cut v u p (R.i u v x) = x
  zero {v u p} : Clip v u p → 0 < span (v - p) → ∀ x, R.cut v u p x = 0 ↔ ∃ y, R.i (v-p) v y = x

/-- Unary cube estimates, in units of a fixed volume multiplier in spectator directions. -/
structure Price (K : ℕ) (m : ℝ) : Prop where
  /-- Projection to a critical piece: cost in terms of target width. -/
  cut {v u p} : Clip v u p → ∀ r H : ℝ, 0 < r → 2 ≤ H →
    E.h ((R.T v).B r) ((R.cut v u p) ⁻¹' (R.T u).B (H ^ K * r)) ≤
      .ofReal (m * span u / H)
  /-- Rise preserves bounds (allowing fixed inflation). -/
  rise {u v} : 0 < span u → u ≤ v → ∀ r : ℝ, 0 < r →
    Set.MapsTo (R.i u v) ((R.T u).B r) ((R.T v).B (2 ^ K * r))

/-- Unary CRT estimate at a full disjoint set of unit cuts, in a simple form:
we're given an actual solution at a spectator-width enlargement and we bound
the cost of gaining control there from control on the inputs. -/
def Stamp (K : ℕ) (m : ℝ) : Prop :=
  ∀ W : ℕ, 2 ≤ W → ∀ (v : Pin), span v = W →
  ∀ p : Fin W → Pin, (∀ j, Clip v 0 (p j)) → (∀ i j, i ≠ j → p i ⊓ p j = 0) →
  ∀ r H : ℝ, 0 < r → 2 ≤ H →
    E.h {x | ∀ j, R.cut v 0 (p j) x ∈ (R.T 0).B r}
      ((R.T v).B (H ^ K * r)) ≤ .ofReal (m * span v / H)

/-- y-prefix measurements and stream rows; commute with spectator changes. -/
abbrev Readout (Y : Reel E) :=
  ∀ v, (R.T v).X →ₗ[E.R] (Y.T v).X

def Natural (Y : Reel E) (f : R.Readout Y) : Prop :=
  ∀ u v, 0 < span u → u ≤ v → ∀ x, f v (R.i u v x) = Y.i u v (f u x)

end Reel
