import OAI.CategoryTheory.DG.SegalKernel.DerivedPairings
import OAI.Geometry.ExoticSphere.EasternComparison.KernelCompatibility

/-!
Gluing marked kernels is compatible with their composition.
-/

/-! Splicing by derived composition of linear kernels. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

section
open OAI.CategoryTheory.DG.SegalKernel

variable {V W : Type} {j : V → W} {A : AlgebraDiagram V DGCat}
  {B : AlgebraDiagram W DGCat} {a : AlgebraDiagram.Map j A B}
  {X Y Z : ModuleDiagram A} {X' Y' Z' : ModuleDiagram B}
  {u : ModuleDiagram.Map a X X'} {w : ModuleDiagram.Map a Y Y'} {d : ModuleDiagram.Map a Z Z'}
  {P : SegalKernel X Y} {P' : SegalKernel X' Y'}
  {Q : SegalKernel Y Z} {Q' : SegalKernel Y' Z'}

lemma iso_panel (t : MapOver u w P P') (v : V) :
    IsIso (evalOver t (.one v)) ↔ IsIso (t.atVertex v) := by
  rw [evalOver, isIso_comp_right_iff]
  exact isIso_iff_of_reflects_iso _ (Kernel.derivedEquivalence (X.atVertex v)
      (Y.atVertex v)).functor

lemma iso_join (hy : Y.Segal) (hy' : Y'.Segal)
    (t : MapOver u w P P') (s : MapOver w d Q Q')
    (v : V) (hw : DGCat.MoritaEquivalence (w.atVertex v))
    (ht : IsIso (t.atVertex v)) (hs : IsIso (s.atVertex v)) :
    IsIso ((SegalKernel.join hy hy' t s).atVertex v) := by
  have cm :
      IsIso (ho (MoritaObj.Restriction.cmp (componentFunctor u (.one v))
            (componentFunctor w (.one v)) (componentFunctor d (.one v))
      (bimoduleAt P' ((VertexString.one v).relabel j)) (bimoduleAt Q' ((VertexString.one v).relabel j)))) :=
    (MoritaObj.cmp_weakEq (u.atVertex v) (d.atVertex v) hw _ _).isIso
  rw [←iso_panel] at ht hs ⊢
  rw [← isIso_comp_left_iff (f := compComparison hy P Q (.one v)), evalOver_join]
  rw [isIso_comp_right_iff, isIso_comp_right_iff]
  exact (MoritaObj.bicategory.mapIso (asIso (evalOver t (.one v)))
      (asIso (evalOver s (.one v)))).isIso_hom

end

private lemma markedClass_kernelClass {Y X : DGCat} {i : Y.Obj} {j : X.Obj}
    (P Q : Kernel Y X) (m : PureMark (P.C (i, j))) (n : PureMark (Q.C (i, j)))
    (e : markedClass P m = markedClass Q n) :
    kernelClass P.bimodule (i := i) (j := j) m = kernelClass Q.bimodule (i := i) (j := j) n := by
  obtain ⟨d, r, k⟩ := markedClass_eq_iff.mp e
  exact kernelClass_eq_iff.mpr ⟨_, (Kernel.derivedEquivalence Y X).functor.map_isIso d,
    (Kernel.grassmann_mapModuleH d m.val).trans k⟩

theorem restrictionProperties : ComposeKernel.RestrictionProperties where
  reflectsIso := fun f h => SegalRep.isIso_of_atVertex f fun _ => h
  preservesKernelClass {_ _ _ _ _ F F'} p :=
    markedClass_kernelClass F'.underlyingKernel F.underlyingKernel _ _ p.moduleClass_eq

namespace KernelGluing
variable {V : Type} {A : AlgebraDiagram V DGCat} {v : V}
  {X W Y : PointedAction A v} (sw : W.moduleDiagram.Segal)

/-- Horizontal composition. -/
def glue (F : MarkedKernel X W) (G : MarkedKernel W Y) : MarkedKernel X Y where
  segalKernel := SegalKernel.compose sw G.segalKernel F.segalKernel
  mark := ⟨SegalKernel.pairVertexClasses sw G.markedComponent F.markedComponent, by
    have h :=
      SegalKernel.plain_pairVertexClasses sw (p := G.markedComponent) (q := F.markedComponent)
        G.mark.pure F.mark.pure
    rw [zero_add] at h
    exact h⟩

lemma bimoduleClass (F : MarkedKernel X W) (G : MarkedKernel W Y) :
    (glue sw F G).bimoduleClass = G.bimoduleClass ≫ᶜ F.bimoduleClass := by
  rw [MarkedKernel.bimoduleClass, MarkedKernel.bimoduleClass, MarkedKernel.bimoduleClass,
      ← kernelClass_join]
  symm
  apply kernelClass_eq (SegalKernel.compComparison sw G.segalKernel F.segalKernel (.one v))
  rfl

def composition (X Y : PointedAction A v) : ComposeKernel X W Y where
  op := glue sw
  bimoduleClass := bimoduleClass sw
  next {F F' G G'} hf hg := by
    obtain ⟨f, fk⟩ := hf
    obtain ⟨g, gk⟩ := hg
    exact ⟨SegalKernel.horizComp sw g f, (SegalKernel.mapVertexClass_horizComp sw g f
          G.markedComponent F.markedComponent).trans
      (congrArg₂ (SegalKernel.pairVertexClasses sw) gk fk)⟩

lemma glue_compatible (sw' : W.restrictPoint.moduleDiagram.Segal)
    {F : MarkedKernel X W} {F' : MarkedKernel X.restrictPoint W.restrictPoint}
      (f : F'.CompatibleRestriction F)
    {G : MarkedKernel W Y} {G' : MarkedKernel W.restrictPoint Y.restrictPoint}
      (g : G'.CompatibleRestriction G) :
    (glue sw' F' G').CompatibleRestriction (glue sw F G) := by
  obtain ⟨u, ui, uk⟩ := f
  obtain ⟨t, ti, tk⟩ := g
  exact ⟨SegalKernel.join sw' sw t u,
    iso_join sw' sw t u () (WeakEq.id W.category) ti ui,
    (SegalKernel.mapVertexClass_join sw' sw t u G'.markedComponent F'.markedComponent).trans
      (congrArg₂ (SegalKernel.pairVertexClasses sw) tk uk)⟩

def compositionCompatible (X Y : PointedAction A v) :
    (composition sw X Y).RestrictionCompatible where
  restrictPoint := composition (RestrictPoint.segal_row _ _ sw) X.restrictPoint Y.restrictPoint
  restrictionMap hf hg := glue_compatible sw _ hf hg

end KernelGluing
end EasternComparison

end

end OAI.Geometry.ExoticSphere
