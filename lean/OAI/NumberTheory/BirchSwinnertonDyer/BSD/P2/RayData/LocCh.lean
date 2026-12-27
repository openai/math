module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ExactColimits

/-!
# Localization of diagrams of complexes
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2.RayData
open SharedCat HomologicalComplex Functor
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut

variable {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {W : Type} [AddCommGroup W] [PartialOrder W] (r : RayData I W T)
variable {C : Type*} [Category* C] [Abelian C]

lemma exactAt_colimit {J : Type*} [Category* J]
    [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
    {F : ChDiagram J C} {s : Cocone F} (hs : IsColimit s) (n)
    (h : ∀ j, (F.obj j).ExactAt n) : s.pt.ExactAt n := by
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  apply (isColimitOfPreserves (homologyFunctor _ _ n) hs).hom_ext
  exact fun j => (h j).isZero_homology.eq_of_src ..

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]

/-- Loc commutes with cohomology. -/
def locCohom (R : ChDiagram T C) (n) :
    (Sh.push (homologyFunctor _ _ n)).obj (r.loc R) ≅ r.loc (cohom R n) :=
  isoWhiskerLeft r.paths ((whiskeringRight _ _ _).mapIso
    (isoWhiskerLeft ((whiskeringRight _ _ _).obj R)
      (preservesColimitNatIso (homologyFunctor _ _ n))))

variable {r} {R : ChDiagram T C}

lemma loc_exact {n : ℤ} (h : ∀ᶠ t in r.high, (R.obj t).ExactAt n) (d c) :
    (((r.loc R).obj d).obj c).ExactAt n := by
  obtain ⟨u,hu,h⟩ := r.path_final h d c
  exact exactAt_colimit ((Functor.Final.isColimitWhiskerEquiv u _).symm
    (colimit.isColimit (r.path d c ⋙ R))) n h

lemma inZero_loc (h : r.ConcentratedHigh R) (d c) :
    InZero (((r.loc R).obj d).obj c) :=
  ⟨(CochainComplex.isGE_iff _ _).mpr (fun i hi => loc_exact (h.mono fun _ h =>
      (CochainComplex.isGE_iff _ _).mp h.1 i hi) d c),
    (CochainComplex.isLE_iff _ _).mpr (fun i hi => loc_exact (h.mono fun _ h =>
      (CochainComplex.isLE_iff _ _).mp h.2 i hi) d c)⟩

end BSD.P2.RayData

end OAI.NumberTheory.BirchSwinnertonDyer
