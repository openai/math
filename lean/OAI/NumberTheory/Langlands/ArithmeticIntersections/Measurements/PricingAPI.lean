module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Game

/-!
# Activated and box prices, increment comparison

Pricing API for `Game.Play`. Assumption `[Pricing]`.

References: measurements:W:act and W:box. For W:activation see `ActivateAPI`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory

namespace Game.Play

variable [VerticalSystem]
variable {p : ℕ} [Fact p.Prime] {X D N : Type} [Finite X]
variable [Finite D] [Nontrivial N]
variable {G : Game p X D} {c : LocalScene p N} {ap : Apt N}

class Laws : Prop where
  integrable [Nonempty X] {s g j d} (h : G.Play c ap s g j d) (hv : G.Valid) :
    Integrable g G.μ ∧ Integrable j G.μ ∧ Integrable d G.μ
  /-- Standalone price on the full alphabet. -/
  price [Nonempty X] {s g j d} (h : G.Play c ap s g j d) (hv : G.Valid) :
    s.val.price = G.bill g j d
  /-- Increment upper bound for adding a second pattern to the first.
  Probe inequality, hence robust under relabeling, multiplication etc.
  (For monotonicity, use state order.) -/
  increment [Nonempty X] {s g j d} (h : G.Play c ap s g j d) {s' g' j' d'}
      (h' : G.Play c ap s' g' j' d') (hv : G.Valid) :
    s'.val ≤ s.val.shift ((G.bill (g ⊔ g') (j ⊔ j') (d ⊔ d') - G.bill g j d : ℝ) : EReal)
  /-- W:between: supports here lie between supports of a previous
  pattern and reference supports, which need only be integrable. -/
  between [Nonempty X] {s g j d} (h : G.Play c ap s g j d) {s' g' j' d'}
      (h' : G.Play c ap s' g' j' d') (hv : G.Valid)
      {g₀ j₀ d₀ : Plane → ℝ} (hi : Integrable g₀ G.μ ∧ Integrable j₀ G.μ ∧ Integrable d₀ G.μ)
      (hg : ∀ᵐ q ∂G.μ, g q ∈ Set.uIcc (g' q) (g₀ q))
      (hj : ∀ᵐ q ∂G.μ, j q ∈ Set.uIcc (j' q) (j₀ q))
      (hd : ∀ᵐ q ∂G.μ, d q ∈ Set.uIcc (d' q) (d₀ q)) :
    s'.val ≤ s.val.shift ((G.bill (g' ⊔ g₀) (j' ⊔ j₀) (d' ⊔ d₀) -
      G.bill (g ⊔ g₀) (j ⊔ j₀) (d ⊔ d₀) : ℝ) : EReal)

export Laws (integrable price increment between)

end Game.Play

class Pricing [VerticalSystem] : Prop where
  laws : ∀ {p : ℕ} [Fact p.Prime] {X D N : Type} [Finite X] [Finite D]
    [Nontrivial N] (G : Game p X D) (c : LocalScene p N) (ap : Apt N),
    Game.Play.Laws (G := G) (c := c) (ap := ap)

attribute [instance] Pricing.laws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
