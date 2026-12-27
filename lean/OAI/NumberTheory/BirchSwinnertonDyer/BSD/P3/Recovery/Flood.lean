module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Arcs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Block.Widen

/-!
# Rectangle schedule

A campaign (like a lifting spine for the remote argument) includes
two powerful windows. We ask regularity on the small one at the two
endpoints enlarged by h, and on the large one at endpoints enlarged
by k (≥ h). Then we can lift on our test beat at endpoints enlargement h.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

open scoped NNReal

structure Campaign {C : Context} (B : Block C) (D : Sheet C) (F : Level) (v : Place ℚ) where
  h : ℝ≥0
  k : ℝ≥0
  le : h ≤ k
  test : Window
  small : Window
  large : Window
  nest : small ≤ large
  dominates : test ≤ large
  beat : Beat B (B.widen D v fun _ => h) F test
  strength : ∀ γ : F.G, Powerful (B.bound (B.widen D v fun _ => k)) (ink γ small)
  strength' : ∀ γ : F.G, Powerful (B.bound (B.widen D v fun _ => k)) (ink γ large)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
