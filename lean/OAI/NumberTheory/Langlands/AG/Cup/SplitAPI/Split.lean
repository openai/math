module

public import OAI.NumberTheory.Langlands.AG.Cup.Stroke
public import OAI.NumberTheory.Langlands.AG.GD.Airy
public import OAI.NumberTheory.Langlands.AG.IsoAbove

/-!
# Splitting a pair of divisors
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Space GD

/-- Divisibility maneuver: after a modification, two effective divisors
admit a 'gcd' such that subtracting leaves disjoint divisors. -/
class SplitAPI (k : Type) [Field k] : Prop where
  split {X : Space k} {G : GD X} (hx : Charted X) (ha : G.Airy)
      (U : Set X.Pt) (ho : IsOpen U) (hd : Dense U) (D E : Stroke G)
      (hD : Disjoint U D.zeros) (hE : Disjoint U E.zeros) :
    ∃ (X' : Space k) (f : X' ⟶ X) (P : G.Action f) (A B C : Stroke P.gd),
      Charted X' ∧ PQPProper f ∧ IsoAbove f U ∧ Dense (ptMap f ⁻¹' U) ∧
      (A.mul C).Same (D.pull P.map) ∧ (B.mul C).Same (E.pull P.map) ∧
      Disjoint A.zeros B.zeros

end Cup
end OAI.NumberTheory.Langlands.AG
