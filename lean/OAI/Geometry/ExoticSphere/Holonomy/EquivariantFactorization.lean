import OAI.CategoryTheory.FilteredDG.ComparisonDiagram
import OAI.Geometry.ExoticSphere.Holonomy.MarkedLifts

/-!
An extension of the disk comparison carries marked lifts compatible with reflection.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK
open OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.DG.SplitDiagram AnnularWords
  Skein.EnhancedSewing

structure EquivariantFactorization
    {B C : SplitDiagram (AtlasContexts diskAtlas) DGCat} {Y : MarkedDiagram phasedWordLabel}
    {P Q : CategoryTheory.BigradedDG.Morita.IndexedCategory (Word .lifted)}
    {T : SplitDiagram (AtlasContexts diskAtlas) (FilteredCat .bigraded)}
    (a : DerivedHom B Y.base)
    (b : DerivedHom B C)
    (windC : DerivedReflection diskReflections C)
    (windY : DerivedReflection diskReflections Y.base)
    (badge : (markedWords Y).indexed ⟶ Q.indexed)
    (goal : P.indexed ⟶ Q.indexed)
    (rise : DerivedHom C (postObj (FilteredCat.weightZero _) T)) where
  extension : DerivedHom C Y.base
  marks : (i : nonemptyWord .lifted) → (C.obj (phasedWordLabel i)).Obj
  markedExtension : DerivedHom (MarkedDiagram.mk C marks) Y
  via : forgetLabels markedExtension = extension
  liftsComparison : LiftsComparison markedExtension badge goal
  frame : b ≫ extension = a
  reflectionEquivariant : ReflectionEquivariant windC windY extension
  compatibleMotion : FilteredCat.ComparisonFactorization extension rise

end Holonomy

end

end OAI.Geometry.ExoticSphere
