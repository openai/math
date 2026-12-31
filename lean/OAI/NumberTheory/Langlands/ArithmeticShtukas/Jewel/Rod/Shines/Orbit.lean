module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Braid
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LibrationRise

/-! # The aglet-through-vacancy API -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Bench

namespace Rod
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I}
  (U : UFrame I) (x : Years K S) (F : Face) (m : S.Records)

structure Shines : Prop where
  step {r R : Thread.Coast x.waters} (hr : x.Sounding U r) (hR : x.Sounding U R)
    (disj : ∀ᶠ i in U.f, Disjoint (r i) (R i))
    {a b : Aglet I} (ha : Live U x F m a) (hb : Live U x F m b) (e : a.width = b.width)
    (f : Shoot (x.machine m) (a.root _) (b.root _)) (hf : f.Rises U R) :
    ∃ j : ha.littoral .direct hr ≅ hb.littoral .direct hr,
      ∀ X : Cord U x,
        let Y := tUnit _ ⊗ₒ X
        ∃ g : (net U x F m).edge (seed ha Y) (seed hb Y),
          g.shoot = f.spectate X.1 ∧ (gen U x F m).map g = j.hom.app Y

end Rod
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
