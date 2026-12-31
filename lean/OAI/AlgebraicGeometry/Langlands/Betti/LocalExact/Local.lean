module

public import OAI.AlgebraicGeometry.Langlands.Betti.Agreement

/-! Statement of local Poincaré lemma for form germs. -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.Betti

open Topology Form

/-- Germ version, using global forms closed near a point.
The primitive can itself be taken global. -/
structure LocalExact : Prop where
  const {X : Type} [TopologicalSpace X] [PlotSpace X] [Nice X]
    {a : Form X} {x} (ha : a ∈ grade X 0)
    (h : ∀ᶠ y in 𝓝 x, Agree (d a) 0 y) :
    ∃ c : ℂ, ∀ᶠ y in 𝓝 x, Agree (c • 1) a y
  exact {X : Type} [TopologicalSpace X] [PlotSpace X] [Nice X]
    {a : Form X} {n : ℕ} {x} (ha : a ∈ grade X (n+1))
    (h : ∀ᶠ y in 𝓝 x, Agree (d a) 0 y) :
    ∃ b ∈ grade X n, ∀ᶠ y in 𝓝 x, Agree (d b) a y

end OAI.AlgebraicGeometry.Langlands.Betti
