module
public import OAI.NumberTheory.BSD.C04.G.I.Game
public import OAI.NumberTheory.BSD.C04.G.P.Bin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G
open HeckeWeil.AR ShaFiniteness Real
open scoped BigOperators

class MaxTailFinite : Prop where
  bound {E b C} (g : Game E b C) {xs : Finset ℝ}
      (card : xs.card = g.r.count 0)
      (sep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 ≤ |x-y|)
      {z : ℝ} (hz : exp |z| ≤ g.r.k)
      {B : ℝ} (hB : 1 ≤ B) (hB' : B ≤ g.r.k)
      {f f' : F g.A.L} (hf : InCap (-B) B f) (hf' : InCap (-B) B f') :
    ∃ err : g.r.J → ℝ,
      (∀ j, 0 ≤ err j) ∧ (𝔼 j, err j) ≤ (g.r.k : ℝ) ^ (-0.09 : ℝ) ∧
      ∀ j,
        let R := g.join j (g.r.initialFamily xs) z
        g.r.a j 0 * exp (-z) * (B - len (f ⊔ f') - 2 * B * err j) ≤
          ∫ t in (-B)..B,
            len R - max (len (R ⊓ cut (g.H j f) t)) (len (R ⊓ cut (g.H j f') t))

end OAI.NumberTheory.BSD.C04.G
