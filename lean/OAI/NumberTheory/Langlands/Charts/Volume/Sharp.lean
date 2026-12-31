module

public import OAI.NumberTheory.Langlands.Charts.Volume.Recovery

/-!
# Sharp cube property of a realization
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Charts.Volume
open Filter

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}

/-- Gap error is little-o of √(number of copies),
uniform in strike. -/
def Realization.Sharp (r : V.Realization) : Prop :=
  ∀ {A} (x y : H A) (e : A.Iso A),
    V.W.Iso x e y → V.W.Iso y e x →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ t : ℝ,
      V.gap (H.sq x k) (H.shift (H.sq y k) t) ≤
        Langlands.gap (r.point (H.sq x k)) (BT.shift (r.point (H.sq y k)) t) +
          ε * Real.sqrt (2 ^ k)

/-- Existence with sharp cube property. See SharpClosure. -/
class SharpAPI : Prop where
  sharp {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} (V : H.Volume)
    (h : V.W.Bounded) : ∃ r : V.Realization, r.Sharp

end OAI.NumberTheory.Langlands.Charts.Volume
