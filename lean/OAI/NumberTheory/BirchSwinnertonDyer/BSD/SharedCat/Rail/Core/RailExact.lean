module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RailDiff
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation

/-!
# Cell cohomology of zigzag kernels

Vanishing criterion via SES of the difference map.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rail.Core
open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {n : ℕ}

set_option backward.isDefEq.respectTransparency false


/-- Vanishing for an exact functor into complexes. -/
lemma complex_exact {r : Rail n C} {K : C} {d : r.Legs K} (h : Core d)
    (epi : ∀ a, Epi (r.right a))
    (F : C ⥤ CochainComplex D ℤ)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (i : ℤ)
    (piece : ∀ a, (F.obj (r.piece a)).ExactAt i)
    (overlap : ∀ a, (F.obj (r.overlap a)).ExactAt (i-1)) :
    (F.obj K).ExactAt i := by
  have := F.additive_of_preserves_binary_products
  let e : Parts r.piece _ := Parts.product .finite
  let o : Parts r.overlap _ := Parts.product .finite
  apply ((h.ses e o epi).map F).les.exactAt₁
  all_goals rw [exactAt_iff_isZero_homology]
  · exact (o.map (F ⋙ homologyFunctor D _ (i-1))).isZero_iff.mpr
      (fun a => (overlap a).isZero_homology)
  · exact (e.map (F ⋙ homologyFunctor D _ i)).isZero_iff.mpr
      (fun a => (piece a).isZero_homology)

/-- Vanishing for finite cell cohomology. -/
lemma cell_exact {I : Type*} [Preorder I] [Finite I]
    {r : Rail n (I ⥤ C)} {K} {d : r.Legs K} (h : Core d)
    (epi : ∀ a, Epi (r.right a))
    (c : Cell I) (i : ℤ)
    (piece : ∀ a, (c.cochain (r.piece a)).ExactAt i)
    (overlap : ∀ a, (c.cochain (r.overlap a)).ExactAt (i-1)) :
    (c.cochain K).ExactAt i :=
  h.complex_exact epi c.cochainFunctor i piece overlap

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rail.Core
