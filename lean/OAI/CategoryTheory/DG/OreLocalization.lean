import OAI.CategoryTheory.DG.InverseAttachments

/-!
We specify the strict localization property for Ore families of homogeneous classes.
-/

/-! `Morita.OreSystem` localization denominators. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open DGLocalization

/-- Supplies chain-level fraction localization primitives. -/
class HasOreLocalization : Prop where
  strict {I : Type} {A : Morita.IndexedCategory I} {S : Set (Morita.EndFamily A)} (ore : Morita.OreSystem S) :
    ∃ (B : Morita.IndexedCategory I) (f : FunctorOver A.toCategory B.toCategory (fun i => i)), Morita.IsLocalization S (Morita.toQuasiFunctor f.map)
  fractions : Nonempty Morita.FractionCalculus

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}

/-- Components of families, with any compatible degrees. -/
def familyDenoms (S : Set (Morita.EndFamily A)) : Denominators A.toCategory :=
  {x | ∃ s ∈ S, ∃ (i : I) (d : Degree) (h : Morita.Homogeneous d (s i).val),
    (⟨i, i, d, (s i).val, h⟩ : HomogeneousClass A.toCategory) = x}

theorem invertsClasses_familyDenoms {S : Set (Morita.EndFamily A)}
    (ore : Morita.OreSystem S) (f : Morita.DGFunctor A B) :
    InvertsClasses (familyDenoms S) f ↔ Morita.InvertsAll S (Morita.toQuasiFunctor f) := by
  have e (s : Morita.EndFamily A) i d h :
      ((⟨i, i, d, (s i).val, h⟩ : HomogeneousClass A.toCategory).map f).Invertible ↔
        IsUnit ((Morita.toQuasiFunctor f).onEnd i (s i)) := by
    change Morita.IsInvertible (mapH (f.map i i) (s i).val) ↔ _
    rw [← Morita.toQuasiFunctor_cohomology]
    exact Morita.invertible_iff_isUnit _
  constructor
  · intro hf s hs i
    obtain ⟨n, hn⟩ := ore.degree hs
    exact (e s i _ (hn i)).mp (hf _ ⟨s, hs, i, _, hn i, rfl⟩)
  · rintro h _ ⟨s, hs, i, d, g, rfl⟩
    exact (e s i d g).mpr (h s hs i)

end

end OAI.CategoryTheory.DG
