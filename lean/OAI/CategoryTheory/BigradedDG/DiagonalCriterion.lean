import OAI.CategoryTheory.BigradedDG.MarkedFamilies
import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.Geometry.Skein.DiskAgreement

/-!
Agreement between the two sides of a marked diagram reduces to a comparison on their diagonal
classes.
-/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open DG.DGCat
attribute [local instance] DGCat.relativeDK

namespace Lift
open OAI.Algebra.BigradedComplex BigradedDG

variable {I : Type}

abbrev MarkedClasses (I : Type) := DG.MarkedFamily (fun _ : I => MarkedDG.Q)

theorem stable (Z : MarkedClasses I) : RightRoof.AdmitsFractions Z := by
  apply MarkedFamily.stable
  · exact fun _ _ _ h _ => ((MarkedDG.Q_dk _).mpr h).1
  · intro M N f h

    unfold Limits.coprod.map WeakEq
    apply MorphismProperty.colimMap
    rintro ⟨_ | _⟩
    · exact h
    · exact WeakEq.id _

def eval {J : Type} [SmallCategory J] [HasProjections J] (x : J) :
    DiagramMarks (fun _ : I => x) ⥤ MarkedClasses I where
  obj b := ⟨b.base.obj x, b.mark⟩
  map f := ⟨f.base.app x, f.weakEq x, f.arrowUnit, f.representsIso⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {D A B T : DG.DGCat} {x : I → D.Obj}

def image {a b : A.Obj} {t : ArrowUnit A.marked.dg} (h : ArrowUnit.RepresentsIso a b t) :
    GrassmannHomH A a b :=
  GrassmannH.pure h.iso.val

lemma image_eq {a b : A.Obj} {t : ArrowUnit A.marked.dg} (h : ArrowUnit.RepresentsIso a b t)
    (p : Morita.CohomologyIso A.marked.dg a b) (e : ArrowUnit.ofIso p = t) :
    image h = GrassmannH.pure p.val := by
  rw [image, ArrowUnit.ofIso_inj (h.arrowUnit_iso.trans e.symm)]

lemma image_wire {a b : A.Obj} {t : ArrowUnit A.marked.dg} (h : ArrowUnit.RepresentsIso a b t)
    (ab : a = b) (e : t = 1) :
    image h = wire ab := by
  subst t; cases ab
  rw [image_eq h _ (ArrowUnit.ofIso_refl a)]
  rfl

lemma image_map (f : A ⟶ B)
    {a a' b b'} {t : ArrowUnit A.marked.dg} {t' : ArrowUnit B.marked.dg}
    (h : ArrowUnit.RepresentsIso a a' t) (h' : ArrowUnit.RepresentsIso b b' t')
    (e : f.obj a = b) (e' : f.obj a' = b')
    (p : (MarkedDG.strict f).arrowUnit t = t') :
    send f e e' (image h) = image h' := by
  cases e; cases e'
  have k := congrArg Units.val p
  rw [MarkedDG.Hom.val_arrowUnit, ← h.arrowUnit_iso, ← h'.arrowUnit_iso,
      ArrowUnit.val_ofIso, ArrowUnit.val_ofIso, MarkedDG.Hom.monoidMap_tag, MarkedDG.strict_map] at k
  rw [image, image, ← ArrowMonoid.tag_inj k]
  exact GrassmannH.map_pure (Morita.CohomologyMap.ofMap (f.map _ _)) _

variable (p : D ⟶ B ⊗ opp.obj A)

abbrev reach (l : A ⟶ T) (r : B ⟶ T) : D ⟶ T ⊗ opp.obj T :=
  p ≫ (r ⊗ₘ opp.map l)

abbrev Path (x : I → D.Obj) :=
  RightRoof
    (⟨A, fun i => (p.obj (x i)).2⟩ : MarkedClasses I)
    (⟨B, fun i => (p.obj (x i)).1⟩ : MarkedClasses I)

def range (r : Path p x) : MarkedRepresentation.MarkedFamily x :=
  MarkedFamily.diagonal (reach p r.left.base r.right.base)
    (fun i => image (MarkedFamily.representsIso_roofComponent r i))

lemma range_le {r s : Path p x} (e : r.Refines s) : (range p r).Same (range p s) := by
  obtain ⟨g, w, hl, hr, h⟩ := (MarkedFamily.le_iff r s).mp e
  refine MarkedFamily.diagonal_ff _ _ g w.1 ?_ ?_
  · unfold reach
    rw [Category.assoc, tensorHom_comp_tensorHom, ← Functor.map_comp, hl, hr]
  · exact fun i => image_map _ _ _ _ _ (h i)

theorem via (r s : Path p x) (e : r.toHomotopy = s.toHomotopy) : (range p r).Same (range p s) := by
  apply (Lift.stable _).respects (fun t => (range p r).Same (range p t)) _ e (.refl _)
  exact fun l => ⟨fun k => k.trans (range_le p l), fun k => k.trans (range_le p l).symm⟩

end Lift

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open DG.DGCat Lift DG.RoofComparison
open OAI.Algebra.BigradedComplex BigradedDG
attribute [local instance] DGCat.relativeDK

variable {J : Type} [SmallCategory J] [HasProjections J]
variable {W : SplitDiagram J DG.DGCat}

def DiagonalCriterion (k : RoofPair W) (j : J) : Prop :=
  ∀ {I D} (p : D ⟶ k.rightDiagram.obj j ⊗ opp.obj (k.leftDiagram.obj j)) (x : I → D.Obj)
    (c : ∀ i, Morita.CohomologyIso (k.lowerDiagram.obj j).marked.dg
      ((k.lowerLeft.app j).obj (p.obj (x i)).2)
      ((k.lowerRight.app j).obj (p.obj (x i)).1))
    (rel : ∀ i, k.relation (p.obj (x i)).2 (p.obj (x i)).1 (ArrowUnit.ofIso (c i))),
    MarkedFamily.Same
      (MarkedFamily.diagonal (x := x) (reach p (k.lowerLeft.app j) (k.lowerRight.app j))
        (fun i => GrassmannH.pure (c i).val))
      (MarkedFamily.twist (reach p (k.upperLeft.app j) (k.upperRight.app j))
        (fun i => k.match_up (rel i)))

namespace Lift
variable {D A B T : DG.DGCat} {I : Type} {x : I → D.Obj} (p : D ⟶ B ⊗ opp.obj A)

lemma via_image (r s : Lift.Path p x) (e : r.toHomotopy = s.toHomotopy)
    (c : ∀ i, Morita.CohomologyIso r.tip.base.marked.dg
      (r.left.base.obj (p.obj (x i)).2) (r.right.base.obj (p.obj (x i)).1))
    (m : ∀ i, s.left.base.obj (p.obj (x i)).2 = s.right.base.obj (p.obj (x i)).1)
    (hc : ∀ i, MarkedFamily.roofComponent r i = ArrowUnit.ofIso (c i))
    (hm : ∀ i, MarkedFamily.roofComponent s i = 1) :
    MarkedFamily.Same
      (MarkedFamily.diagonal (x := x) (reach p r.left.base r.right.base)
          (fun i => GrassmannH.pure (c i).val))
      (MarkedFamily.twist (reach p s.left.base s.right.base) m) := by
  have h := via p r s e
  unfold range at h
  rw [show (fun i => image (MarkedFamily.representsIso_roofComponent r i)) =
      (fun i => GrassmannH.pure (c i).val) from
      funext (fun i => image_eq _ _ (hc i).symm),
    show (fun i => image (MarkedFamily.representsIso_roofComponent s i)) =
      (fun i => wire (m i)) from
      funext (fun i => image_wire _ _ (hm i))] at h
  exact h

end Lift

lemma via_diagonalCriterion (k : RoofPair W) (j : J)
    (h : ∀ {I : Type} (d : I → k.RelatedPair j),
      (k.upperFraction (x := fun _ => j) d).toHomotopy = (k.lowerFraction (x := fun _ => j) d).toHomotopy) :
    DiagonalCriterion k j := by
  intro I D p x c rel
  let a : I → J := fun _ => j
  let d : ∀ i, k.RelatedPair (a i) := fun i => ⟨_, _, _, rel i⟩
  have u : Homotopical (Lift.eval (I := I) j) := fun _ _ _ _ => MarkedFamily.weakEq _
  exact via_image p ((k.lowerFraction d).send u) ((k.upperFraction d).send u)
    (RightRoof.send_congr u (h d).symm) c _
    (fun i => show ArrowUnit.ofIso (c i) * 1⁻¹ = _ from by rw [inv_one, mul_one])
    (fun i => show 1 * 1⁻¹ = _ from by rw [inv_one, mul_one])

open OAI.Geometry.Skein.DiskDescent OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder

variable {I : Type} {Y : I → Geometry.Manifold.Collars.OrientedManifold 2} {h : PhaseMode}
variable {F : SplitDiagram (SurfaceContexts h Y) DG.DGCat}

theorem litmus_diagonalCriterion (l : SingletonAgreement.{0} F)
    (k : RoofPair F) (r : AgreesOnDisks k) (p : LaunchedContexts h Y)
    (b : p.base = .op Topology.Prism.unit) (c : p.fiber.obj.len = 1) :
    DiagonalCriterion k (inclusion.obj p) :=
  via_diagonalCriterion (k.pull inclusionMap) p (fun d =>
    l k r (fun _ => p) (fun _ => b) (fun _ => c) d)

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation
