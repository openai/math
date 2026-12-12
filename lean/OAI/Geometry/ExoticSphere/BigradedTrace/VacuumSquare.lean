import OAI.CategoryTheory.BigradedDG.Morita.BimoduleFractions
import OAI.Geometry.ExoticSphere.BigradedTrace.GenericLocalization

/-!
The comparison at a vacuum leg commutes with localization.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.Decomposition
  OAI.Geometry.ExoticSphere.Charge.Collar
open OAI.Geometry.ExoticSphere.Incidence OAI.Geometry.Manifold.TorusGluing
  OAI.Geometry.Manifold.Gluing

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose PhasedCategories.post

namespace CategoryTheory.DG.DerivedBimodule

theorem represents_transportFiltration_localizes (b : BigradedDG.Morita.FractionCalculus)
    {A B C D : BigradedDG.Morita.DGAlgebra} {n : DerivedHom A B} {w : DerivedHom A C}
      {e : DerivedHom B D} {s : DerivedHom C D}
    {N : BigradedDG.Morita.AlgebraMorphism A B} {W : BigradedDG.Morita.AlgebraMorphism A C}
      {E : BigradedDG.Morita.AlgebraMorphism B D} {S : BigradedDG.Morita.AlgebraMorphism C D}
      {d : Set (BigradedDG.Morita.EndFamily A)}
    (square : n ≫ e = w ≫ s)
    (p : BigradedDG.Morita.IsLocalization d N)
    (hn : Represents n N) (hw : Represents w W) (hs : Represents s S)
    (sq : Nonempty ((N.compose E).MarkedIso (W.compose S))) :
    Represents e E := by
  apply p.cancel_algebraClass b
  rw [← BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp,
      BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_eq.mpr sq, hw.comp hs, hn, ← square,
      quasiFunctorClass_comp]

end CategoryTheory.DG.DerivedBimodule

namespace Geometry.ExoticSphere.BigradedTrace

@[reassoc] lemma DiagramMap.run_square
    {σ v} {A B : SlotAction.VertexColor σ v → CategoryTheory.BigradedDG.Morita.DGAlgebra}
      {x : LabeledDiagram A} {y : LabeledDiagram B}
    (q : DiagramMap x y) {a b : SlotAction.VertexColor σ v} {f : ctx⟦a⟧ ⟶ ctx⟦b⟧}
    (hf : Active f) :
    q.run a ≫ y.run hf = x.run hf ≫ q.run b := by
  simp only [DiagramMap.run, LabeledDiagram.run, assoc, IsIso.hom_inv_id_assoc]
  rw [← assoc (ho (q.f.app _)), ← ho_comp, ← q.f.natural, ho_comp, assoc]

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {b : CylinderOps}
  {R : PhasedCategories} {m : AnnularWords.Models}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (AnnularWords.vacuumEnd m R) ()}
variable {F : CollarData H b pin P}

abbrev GenericLocalization.ofLocalization (B : CategoryTheory.BigradedDG.Morita.FractionCalculus)
    {raw : LabeledDiagram (rawTargets F)} {generic : LabeledDiagram (genericTargets F)}
    (rinse : DiagramMap raw generic)
    (slot : DerivedBimodule.Represents (rinse.run .band) (F.annular.slot.endMap emptyTangle))
    (vertex : ∀ i, DerivedBimodule.Represents (rinse.run (SlotAction.vertex i))
        ((F.v i).vertex.endMap emptyTangle))
    (turn : ∀ u, DerivedBimodule.Represents (generic.turn u) (F.annular.turn u))
    (leg : ∀ (i : Incidence.Seam) (d : Decomposition.IncidentSlots i),
      DerivedBimodule.Represents (raw.leg i trivial d) (R.post _ _ _ ((F.v i).lay d).rightEmbedding)) :
    GenericLocalization F where
  raw := raw
  generic := generic
  localize := rinse
  slot := slot
  vertex := vertex
  turn := turn
  raw_leg i d := by
    refine Eq.trans ?_ ((F.v i).degreeShift d).symm
    rw [← (leg i d).hmap]
    rfl
  leg i d :=
    DerivedBimodule.represents_transportFiltration_localizes B (rinse.run_square (leg_active true Set.univ i trivial d))
      (F.annular.slot.endMap_isLocalization emptyTangle) slot (leg i d) (vertex i) ((F.v i).compatible d)

end Geometry.ExoticSphere.BigradedTrace

end

end OAI
