module

public import OAI.NumberTheory.Langlands.AG.CArt

/-!
# Thickness comparison
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace WK

open Space

/--
With coefficients from the product thickening, restriction of a Cartier
direct image from the first cut to the second is Koszul tensor.
-/
class Thickness (k : Type) [CommRing k] : Prop where
  formula {X : Space k} {G : GD X} {s t : EStamp G} {v : Set X.Pt}
    {u : Set (s.mul t).cut.Pt} {w : Set t.cut.Pt}
    (h : G.CanNet) (sharp : s.Sharp)
    (js : ptMap (EStamp.cutSlice (s.mul_le_left t)) ⁻¹' u ⊆ s.trace v)
    (jt : ptMap (EStamp.cutSlice (s.mul_le_right t)) ⁻¹' u ⊆ w)
    (m : (s.pull t.incGD).supp ∩ w ⊆ t.trace v)
    (x : WK u (s.mul t).cutGD.steps) :
    pullG t.incGD (Set.Subset.refl (t.trace v))
        (cPush s v (pullG (EStamp.cutSliceGD (s.mul_le_left t)) js x)) =
      mul m (koszE (s.pull t.incGD) .rfl) (pullG (EStamp.cutSliceGD (s.mul_le_right t)) jt x)

end WK

end OAI.NumberTheory.Langlands.AG
