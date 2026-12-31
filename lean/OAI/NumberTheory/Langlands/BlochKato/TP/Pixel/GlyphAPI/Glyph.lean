module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Letter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# Pixel: Rotor matrix letters

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



variable (K : Type) [Group K] [TopologicalSpace K]

structure GlyphAPI : Prop where
  letter {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
      {R : Rotor K p J} {l : LieQuotient K} :
    R.Sound → R.Lesser l → ∀ i j, Letter l (fun z => R.X z i j)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
