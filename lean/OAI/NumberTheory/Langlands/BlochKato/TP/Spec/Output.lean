module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Model
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring

/-!
# The packet algebra output

For the engine producing outputs, see `Engine` in `Spec.Engine`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

/-- Mass of a positive band, in positive dimension. -/
@[expose] def bandMass (I : Band) (d : ℕ) : ℝ :=
  ((I.lo ^ d)⁻¹ - (I.hi ^ d)⁻¹) / d

variable {ι C T : Type} [AddCommGroup C] [Lattice C] [Module ℝ C] [Fintype ι]

/-- Spectral packet output: a unital, reduced budget ring in an entropy context.

`bits` is true for the final algebra, false in a preliminary pass (plain frame).
The lengths are specified initially just in plain boxes.
-/
structure Output (F : Frame ι C) (charge : T → C) (eqs : Set (Word T)) (bits : Prop) where
  E : Point
  X : Type
  [ring : CommRing X]
  [mod : Module E.R X]
  M : Model C T X
  valid : M.Valid F charge eqs bits
  stone : E.Stone X
  one : ∀ m : E.M, m • (1 : X) = 1
  mul : ∀ (m : E.M) (x y : X), m • (x*y) = (m • x) * (m • y)
  cut_equivar : ∀ b, E.Equivar (M.B.cut b)
  actor_fixed : ∀ (m : E.M) t, m • M.actor t = M.actor t
  compact : ∀ p, E.Compact (M.B.box p : Set X)
  price_plain : ∀ I : Band, I.Pos → ∀ p, E.h (M.B.wire I (F.j p) : Set X) {0} =
    ENNReal.ofReal (F.vol (F.j p) * bandMass I (Fintype.card ι))
  lift : bits → ∀ p q : Plain ι, 0 ≤ q → p ≤ (1/2 : ℝ) • q →
    ∀ x ∈ M.B.wire .high (F.j p),
      ∃ e, M.B.cut 1 e = e ∧ M.B.cut 1 (e*e) = e ∧ M.B.slice .high e = x ∧
        ∀ b : ℝ, 0 < b → b ≤ 1 → M.B.cut b e ∈ M.B.box (b • F.j q)

attribute [instance] Output.ring Output.mod

variable {F : Frame ι C} {charge : T → C} {eqs : Set (Word T)} {bits : Prop}

/-- Enough static units at width-zero charges.
This permits calculating all prices from plain prices. -/
@[expose] def Output.Motion (O : Output F charge eqs bits) : Prop :=
  ∀ p, (∀ i, F.width i p = 0) →
    ∃ x ∈ O.M.B.box p,
      IsUnit x ∧ O.M.B.Static x ∧ ∀ m : O.E.M, m • x = x

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
