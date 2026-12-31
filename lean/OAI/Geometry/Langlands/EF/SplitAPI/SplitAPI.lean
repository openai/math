module

public import OAI.Geometry.Langlands.EF.Post
public import OAI.Geometry.Langlands.EF.TagDefs
public import OAI.Geometry.Langlands.EF.Word
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Radix splitting and packing interfaces

Part of the Euclidean flats proof.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.Geometry.Langlands.EF

open Filter

/-- Tag combinatorial identities needed in the Euclidean flats proof. -/
class SplitAPI : Prop where
  /-- Radix splitting by large constant `S`. At most a fixed constant times `S`
  times the original pin count in new tile pins. -/
  radix (S W : ℕ) (hS : 1 ≤ S) (hW : 4 ≤ W) :
    ∃ C : ℕ, ∀ᶠ u : ℕ in atTop,
      let g := S * u
      let I := Fin (2 ^ 16 * S * 2 ^ (g - u))
      ∃ X : TagPins g (W * g) × (I → TagPins u (2 * W * g)) → ℤ,
        TV (C * u * 2 ^ g) X ∧
        ∀ x : TagPins g (W * g), tag x = ∑ᶠ y, X (x, y) * ∏ᶠ i, tag (y i)
  /-- Packing sparse posts across tiles of the whole pool. Promise of small total load
  is used to ensure vacant space. -/
  pack (W V c : ℕ) (hW : V + 3 ≤ W) :
    ∃ C : ℕ, ∀ᶠ u : ℕ in atTop, ∀ B : ℕ, B.log2 ≤ 2 ^ u →
      ∃ X : (Fin B → Post u c (V * u)) × (Fin (128 * B) → TagPins u (W * u)) → ℤ,
        TV (C * B * u * 2 ^ u) X ∧
        ∀ x : Fin B → Post u c (V * u), ∑ᶠ i, (x i).load ≤ 64 * B * 2 ^ u →
          iv (∀ i, (x i).Matches) = ∑ᶠ y, X (x, y) * ∏ᶠ j, tag (y j)

end OAI.Geometry.Langlands.EF
