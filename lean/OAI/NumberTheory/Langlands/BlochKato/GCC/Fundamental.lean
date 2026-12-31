module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.TiltAPI
public import OAI.LieTheory.Langlands.SubTor.RootDefs

/-!
# Fundamental characters on preimages of maximal tori
-/

set_option autoImplicit false

public section

open Classical

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open LieTheory.Langlands

class Fundamental : Prop where
  lift (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [T2Space L] [CompactSpace L] (hl : ProjectiveLift L)
    {H : Type} [Group H] [TopologicalSpace H] [IsCompactLie H] [ConnectedSpace H]
    (φ : L →ₜ* H) (hφ : Function.Surjective φ)
    {T : SubTor H} (hT : T.IsMax) (C : T.Chamber) (a : T.h) (ha : a ∈ C.simple) :
    ∃ θ : (T.S.comap φ.toMonoidHom) →ₜ* Circle,
      (∀ (g : L) (t u : T.S.comap φ.toMonoidHom), (u : L) = g * (t : L) * g⁻¹ → φ t = 1 → θ u = θ t) ∧
      ∀ b ∈ C.simple, ∀ (g : L) (t u : T.S.comap φ.toMonoidHom), (u : L) = g * (t : L) * g⁻¹ →
      T.Represents (φ g) (T.refl b) →
      (θ u : ℂ) = (θ t : ℂ) * (if b = a then (T.char b ⟨φ t, t.property⟩)⁻¹ else 1)

end OAI.NumberTheory.Langlands.BlochKato.GCC
