import OAI.CategoryTheory.DG.DerivedBimodule.GraphTensor
import OAI.CategoryTheory.PointedTensorProduct
import OAI.Geometry.ExoticSphere.BigradedTrace.JointIncidence

/-!
The inclusions into a joint agree with the corresponding maps into its ordered tensor product.
-/

/-! Bridge inlet paths to symmetric monoidal notation. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DGCat OAI.CategoryTheory.DGCat.TensorUnit
  OAI.CategoryTheory.DG.DerivedBimodule

private abbrev includeLeft (A B : Morita.DGAlgebra) : A ⟶ A ⊗ B where
  obj := id
  map _ _ := (A.leftFactor B ()).map () ()
  map_unit _ := (A.leftFactor B ()).map_unit ()
  map_comp _ _ := (A.leftFactor B ()).map_comp ..

private abbrev includeRight (A B : Morita.DGAlgebra) : B ⟶ A ⊗ B where
  obj := id
  map _ _ := (A.rightFactor B ()).map () ()
  map_unit _ := (A.rightFactor B ()).map_unit ()
  map_comp _ _ := (A.rightFactor B ()).map_comp ..

theorem first_ho (A B : Morita.DGAlgebra) (u : 𝟙_ _ ⟶ B) :
    quasiFunctorClass (ho ((ρ_ _).inv ≫ A ◁ u)) = (Morita.includeLeft A B).algebraClass := by
  have e : ((ρ_ _).inv ≫ A ◁ u) = includeLeft A B := by
    apply Morita.DGAlgebra.hom_ext
    intro a
    change Tensor.map (A.complex.id) (u.map () ())
      ((rightUnitorIso A.complex).inv a) = _
    erw [rightUnitor_inv, Tensor.map_prod]
    exact congrArg (fun z => (product A.complex B.complex).e a z) (u.map_unit ())
  rw [e, quasiFunctorClass_ho]
  rfl

theorem last_ho (A B : Morita.DGAlgebra) (u : 𝟙_ _ ⟶ A) :
    quasiFunctorClass (ho ((λ_ _).inv ≫ u ▷ B)) = (Morita.includeRight A B).algebraClass := by
  have e : ((λ_ _).inv ≫ u ▷ B) = includeRight A B := by
    apply Morita.DGAlgebra.hom_ext
    intro b
    change Tensor.map (u.map () ()) (B.complex.id)
      ((leftUnitorIso B.complex).inv b) = _
    erw [leftUnitor_inv, Tensor.map_prod]
    exact congrArg (fun z => (product A.complex B.complex).e z b) (u.map_unit ())
  rw [e, quasiFunctorClass_ho]
  rfl

section
variable {I : Type} {A B : Morita.DGAlgebra}

def tensorAlong (f : DerivedHom A B) (l : List I) :
    DerivedHom (Morita.tensorList (fun _ => A) l) (Morita.tensorList (fun _ => B) l) :=
  match l with
  | [] => 𝟙 _
  | _ :: t => DerivedHom.tensor f (tensorAlong f t)

abbrev tensorPowerMap (I : Type) [Fintype I] (f : DerivedHom A B) :
    DerivedHom (Morita.tensorPower A I) (Morita.tensorPower B I) :=
  tensorAlong f _

lemma tensorPowerMap_denotes (I : Type) [Fintype I]
    {f : DerivedHom A B} {F} (h : Represents f F) :
    Represents (tensorPowerMap I f) (Morita.tensorPowerMap I F) := by
  suffices ∀ l : List I,
    Represents (tensorAlong f l) (Morita.tensorMapList (g := fun _ => A) (k := fun _ => B)
      (fun _ => F) l) from this _
  intro l; induction l with
  | nil => exact Represents.id Morita.scalarAlgebra
  | cons _ _ ih => exact h.tensor ih

end

open Joint

variable {A B : HandleColors → Morita.DGAlgebra} {x : LabeledDiagram A} {y : LabeledDiagram B}

namespace DiagramMap
variable (q : DiagramMap x y)

lemma label_run (b) :
    x.label b ≫ q.run b = ho (q.f.app _) ≫ y.label b := by
  rw [run, IsIso.hom_inv_id_assoc]

lemma unpack {I : Type} (l : List I) :
    x.unpack l ≫ tensorAlong (q.run .band) l =
      ho (q.f.app _) ≫ y.unpack l := by
  induction l with
  | nil =>
    rw [LabeledDiagram.unpack, LabeledDiagram.unpack, tensorAlong, comp_id, ← ho_comp, q.f.unit]
  | cons _ t ih =>
    rw [LabeledDiagram.unpack, LabeledDiagram.unpack, tensorAlong, assoc,
      ← DerivedHom.tensor_comp, q.label_run, ih, DerivedHom.tensor_comp, DerivedHom.tensor_ho,
      ← assoc, ← ho_comp, ← q.f.split, ho_comp, assoc]

theorem joins (i hi) :
    x.join i hi ≫ q.run (.vertex i hi) =
      tensorPowerMap (IncidentSlots i) (q.run .band) ≫ y.join i hi := by
  rw [← cancel_epi (x.unpack (incidentSlots i)), LabeledDiagram.join,
    assoc, IsIso.hom_inv_id_assoc,
    assoc, q.label_run, ← assoc, ← ho_comp, q.f.natural, ho_comp, assoc,
    ← assoc (x.unpack _), q.unpack, assoc, LabeledDiagram.join, IsIso.hom_inv_id_assoc]

end DiagramMap

namespace LabeledDiagram

open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
attribute [local irreducible] Morita.includeLeft Morita.includeRight Morita.QuasiFunctor.compose

variable (x : LabeledDiagram A)

lemma key_unpack {I : Type} (l : List I) (d : l.Nodup) (j : Fin l.length) :
    quasiFunctorClass (ho (x.diagram.map (active_inclusion j)) ≫ x.unpack l) =
      quasiFunctorClass (x.label .band) ≫ₜ
        (Morita.includeFactorList (fun _ => A .band) (l.get j) l (l.get_mem j)).algebraClass := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons a t ih =>
    obtain ⟨ha, dt⟩ := List.nodup_cons.mp d
    rw [unpack, ← _root_.CategoryTheory.Category.assoc, ← ho_comp]
    cases j using Fin.cases with
    | zero =>
      rw [split_zero x.diagram, quasiFunctorClass_comp, first_ho, quasiFunctorClass_tensor,
          OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.first_tensor]
      change _ = _ ≫ₜ (Morita.includeFactorList _ a (a::t) _).algebraClass
      simp only [Morita.includeFactorList]
      split
      · rfl
      · contradiction
    | succ j =>
      rw [split_succ x.diagram,
        ho_comp, _root_.CategoryTheory.Category.assoc, quasiFunctorClass_comp,
        quasiFunctorClass_comp, last_ho, quasiFunctorClass_tensor, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.last_tensor,
        ← Morita.AlgebraMorphismClass.assoc, ← quasiFunctorClass_comp, ih dt j, Morita.AlgebraMorphismClass.assoc]
      change _ = _ ≫ₜ (Morita.includeFactorList _ (t.get j) (a::t) _).algebraClass
      have e : t.get j ≠ a := fun h => ha (h ▸ t.get_mem j)
      simp only [Morita.includeFactorList]
      split
      · contradiction
      · exact congrArg _ (OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp _ _).symm

theorem legInclusion_join (i hi) (l : IncidentSlots i) :
    (Morita.includePowerFactor _ l).algebraClass ≫ₜ quasiFunctorClass (x.join i hi) =
      quasiFunctorClass (x.leg i hi l) := by
  obtain ⟨j, rfl⟩ := (incidentSlot i).surjective l
  have h : (Morita.includePowerFactor (A .band) (incidentSlot i j)).algebraClass =
      quasiFunctorClass (inv (x.label .band) ≫ ho (x.diagram.map (active_inclusion j)) ≫
        x.unpack (incidentSlots i)) := by
    rw [quasiFunctorClass_comp, x.key_unpack _ (Finset.nodup_toList _), ← Morita.AlgebraMorphismClass.assoc,
      ← quasiFunctorClass_comp, IsIso.inv_hom_id, quasiFunctorClass_id, Morita.AlgebraMorphismClass.id_comp]
    rfl
  rw [h, ← quasiFunctorClass_comp, _root_.CategoryTheory.Category.assoc,
      _root_.CategoryTheory.Category.assoc, join, IsIso.hom_inv_id_assoc,
    ← _root_.CategoryTheory.Category.assoc (ho _), ← ho_comp, map_inclusion_op]
  rfl

end LabeledDiagram
end BigradedTrace

end

end OAI.Geometry.ExoticSphere
