import OAI.Geometry.Skein.DiskEnhancement.GradedLabels
import OAI.Geometry.Skein.DiskEnhancement.VerticalEvaluation

/-!
Identifying the vertical action with the family enhancement gives uniqueness of the lifted
operations.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.FramedFamily
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CylinderReparam
  OAI.Geometry.Skein.CylinderMovie
open OAI.Geometry.Skein.CouponArray OAI.Geometry.Skein.SpatialAlgebra

lemma Geometry.Skein.DiskEnhancement.appoint {Z : ∀ {P : Topology.Prism}, EdgeColor P → Sort*}
    (D : ∀ {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x
          y), Z (Geometry.Skein.DiskEnhancement.familyColor p) → Prop)
    (h : ∀ {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x
          y), ∃ z, D p z) :
    ∃ z : ∀ {P : Topology.Prism} (c : EdgeColor P), Z c,
      ∀ {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x
          y), D p (z (Geometry.Skein.DiskEnhancement.familyColor p)) := by
  suffices ∀ {P} (c : EdgeColor P), ∃ z :
      Z c, ∀ x y (p : Geometry.Skein.DiskEnhancement.Feasible x y) (e : c =
          Geometry.Skein.DiskEnhancement.familyColor p),
      D p (e ▸ z) by
    choose z q using @this
    exact ⟨@z, fun p => q _ _ _ p rfl⟩
  intro P c
  obtain ⟨x, y, p, rfl⟩ := Geometry.Skein.DiskEnhancement.visits c
  obtain ⟨z, hz⟩ := h p
  refine ⟨z, ?_⟩
  intro x' y' q e
  have i : (x, y) = (x', y') := congrArg Subtype.val
    ((LabelPair.colorEquiv _ _).injective (a₁ := ⟨_, p⟩) (a₂ := ⟨_, q⟩) e)
  cases i; exact hz

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {P Q R : Topology.Prism}

variable {A : (Geometry.Skein.DiskEnhancement.point C).Lift}
  (E : Geometry.Skein.DiskEnhancement.FamilyEnhancement o A)

structure Geometry.Skein.DiskEnhancement.VerticalIdentification
    (X : Geometry.Skein.DiskEnhancement.VerticalEvaluation o) where
  compareCell {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x y) :
    X.cat (Geometry.Skein.DiskEnhancement.familyColor p) ⟶ (E.enhancement P).cat x y
  mat {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x y) :
    (compareCell p).cohomology ≫ ((E.enhancement P).cell x y).link.hom = X.cohomologyIdentification.link (Geometry.Skein.DiskEnhancement.familyColor p)
  composeVertical {P : Topology.Prism} {x y z : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x y) (q : Geometry.Skein.DiskEnhancement.Feasible y z) :
    X.composeVertical p q ≫ compareCell (Geometry.Skein.DiskEnhancement.feasible_comp p q) = (compareCell p ⊗ₘ compareCell q) ≫ (E.enhancement P).mul x y z
  pull {P Q : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x y) (r : Q ⟶ P) :
    X.pull (Geometry.Skein.DiskEnhancement.familyColor p) r ≫ compareCell (Geometry.Skein.DiskEnhancement.feasible_pull p r) = compareCell p ≫ (E.pull r).cell x y

private structure Geometry.Skein.DiskEnhancement.InitialIdentification where
  X : EnhancedFamily (Rectangles .plain)
  identification : Trace o X
  key {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x y) :
    X.cat (Geometry.Skein.DiskEnhancement.familyColor p) ⟶ (E.enhancement P).cat x y
  iso {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x y) : IsIso (key p)
  mat {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x y) :
    (key p).cohomology ≫ ((E.enhancement P).cell x y).link.hom = identification.link (Geometry.Skein.DiskEnhancement.familyColor p)
  pull {P Q : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x y) (r : Q ⟶ P) :
    X.pull (Geometry.Skein.DiskEnhancement.familyColor p) r ≫ key (Geometry.Skein.DiskEnhancement.feasible_pull p r) = key p ≫ (E.pull r).cell x y

private lemma Geometry.Skein.DiskEnhancement.at_initialIdentification
    (T : EnhancedFamily (Rectangles .plain))
    (j : ∀ {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x
          y),
      T.cat (Geometry.Skein.DiskEnhancement.familyColor p) ⟶ (E.enhancement P).cat x y)
    (iso : ∀ {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible
          x y), IsIso (j p))
    (obj : ∀ {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible
          x y), (j p).obj = ObjectFamily.out)
    (comm : ∀ {P Q : Topology.Prism} {x y : VertexLabel P}
        (p : Geometry.Skein.DiskEnhancement.Feasible x y) (r : Q ⟶ P),
      T.pull (Geometry.Skein.DiskEnhancement.familyColor p) r ≫ j (Geometry.Skein.DiskEnhancement.feasible_pull p r) = j p ≫ (E.pull r).cell x y) :
    Nonempty (Geometry.Skein.DiskEnhancement.InitialIdentification E) := by
  obtain ⟨m, eq⟩ :=
    Geometry.Skein.DiskEnhancement.appoint (Z := fun c => (T.dg c).asBimoduleObject ⟶ o.mat c.out)
    (fun {P x y} p m => (j p).cohomology ≫ ((E.enhancement P).cell x y).link.hom = m)
    (fun p => ⟨_, rfl⟩)
  let pattern : Trace.FiberIso o T := {
    image := m
    obj := by
      intro P c
      obtain ⟨x, y, p, rfl⟩ := Geometry.Skein.DiskEnhancement.visits c
      rw [← eq p, CohomologyCat.comp_obj, ((E.enhancement P).cell x y).label,
          MarkedDG.Hom.cohomology_obj, obj]
      intro; rfl
    iso := by
      intro P c
      obtain ⟨x, y, p, rfl⟩ := Geometry.Skein.DiskEnhancement.visits c
      rw [← eq p]
      let : IsIso (j p).cohomology := inferInstanceAs (IsIso (MarkedDG.cohomology.map (j p)))
      infer_instance
    pull := by
      intro P Q c r
      obtain ⟨x, y, p, rfl⟩ := Geometry.Skein.DiskEnhancement.visits c
      erw [← eq (Geometry.Skein.DiskEnhancement.feasible_pull p r), ← assoc,
          ← MarkedDG.comp_cohomology, comm, MarkedDG.comp_cohomology, ← eq p, assoc, assoc]
      exact congrArg ((j p).cohomology ≫ ·) ((E.pull r).over x y)
  }
  exact ⟨⟨T, pattern.etch, j, iso,
    fun p => (eq p).trans (pattern.link (Geometry.Skein.DiskEnhancement.familyColor p)).symm, comm⟩⟩

omit [IntervalOperations] in
private lemma Geometry.Skein.DiskEnhancement.sqcomp {X Y Z A B D : MarkedDG}
    (j : X ⟶ A) (k : Y ⟶ B) (l : Z ⟶ D) [IsIso l]
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ D}
    (u : f ≫ k = j ≫ a)
    (v : g ≫ l = k ≫ b)
    (w : h ≫ l = j ≫ c) (e : a ≫ b = c) :
    h = f ≫ g := by
  rw [← cancel_mono l, w, assoc, v, ← assoc, u, assoc, e]

private lemma Geometry.Skein.DiskEnhancement.set_initialIdentification
    (d : ∀ {P : Topology.Prism} (c : EdgeColor P), Morita.IndexedCategory (ObjectFamily c))
    (j : ∀ {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x
          y),
      (d (Geometry.Skein.DiskEnhancement.familyColor p)).indexed ⟶ (E.enhancement P).cat x y)
    (iso : ∀ {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible
          x y), IsIso (j p))
    (obj : ∀ {P : Topology.Prism} {x y : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible
          x y), (j p).obj = ObjectFamily.out) :
    Nonempty (Geometry.Skein.DiskEnhancement.InitialIdentification E) := by
  obtain ⟨f, g⟩ := Geometry.Skein.DiskEnhancement.appoint
    (Z := fun {P} c => ∀ {Q} (r : Q ⟶ P), (d c).indexed ⟶ (d (c.pull r)).indexed)
    (fun {P x y} p f => ∀ {Q} (r : Q ⟶ P),
      f r ≫ j (Geometry.Skein.DiskEnhancement.feasible_pull p r) = j p ≫ (E.pull r).cell x y)
    (fun p => ⟨fun r => (j p ≫ (E.pull r).cell _ _) ≫ inv (j (Geometry.Skein.DiskEnhancement.feasible_pull p r)),
      fun r => by rw [assoc,IsIso.inv_hom_id,comp_id]⟩)
  let T : EnhancedFamily (Rectangles .plain) := {
    dg := d
    pull c r := f c r
    pull_obj := by
      intro P Q c r i
      obtain ⟨x, y, p, rfl⟩ := Geometry.Skein.DiskEnhancement.visits c
      have h := congrArg (fun k => k.obj) (g p r)
      rw [MarkedDG.comp_obj, MarkedDG.comp_obj, obj, obj] at h
      exact ObjectFamily.out.injective ((congrFun h i).trans (E.pull_obj r x y _))
    pull_id := by
      intro P c
      obtain ⟨x, y, p, rfl⟩ := Geometry.Skein.DiskEnhancement.visits c
      erw [← cancel_mono (j p), g p (𝟙 P), E.pull_id, id_comp, comp_id]
    pull_comp := by
      intro P Q R c r s
      obtain ⟨x, y, p, rfl⟩ := Geometry.Skein.DiskEnhancement.visits c
      exact Geometry.Skein.DiskEnhancement.sqcomp (j p)
        (j (Geometry.Skein.DiskEnhancement.feasible_pull p r))
        (j (Geometry.Skein.DiskEnhancement.feasible_pull
            (Geometry.Skein.DiskEnhancement.feasible_pull p r) s))
        (g p r) (g (Geometry.Skein.DiskEnhancement.feasible_pull p r) s) (g p (s ≫ r)) (E.pull_comp r s x y)
  }
  exact Geometry.Skein.DiskEnhancement.at_initialIdentification E T j iso obj (fun p r => g p r)

private lemma Geometry.Skein.DiskEnhancement.initialIdentification :
    Nonempty (Geometry.Skein.DiskEnhancement.InitialIdentification E) := by
  obtain ⟨d, t⟩ :=
    Geometry.Skein.DiskEnhancement.appoint (Z := fun c => Morita.IndexedCategory (ObjectFamily c))
    (fun {P x y} _ d =>
      ∃ j : d.indexed ⟶ (E.enhancement P).cat x y, IsIso j ∧ j.obj = ObjectFamily.out)
    (by
      intro P x y p
      let G := ((E.enhancement P).cell x y).dg
      let b :
          ObjectFamily (Geometry.Skein.DiskEnhancement.familyColor p) →
            Geometry.Skein.DiskEnhancement.TangleFamily x y :=
        ObjectFamily.out
      exact ⟨G.restrict b, (G.inclusion b).markedMap, (Geometry.Skein.DiskEnhancement.DGModel.ff_pick G b).isIso ObjectFamily.out.bijective, rfl⟩)
  choose j iso obj using @t
  exact Geometry.Skein.DiskEnhancement.set_initialIdentification E d j iso obj

lemma Geometry.Skein.DiskEnhancement.verticalIdentification_exists :
    ∃ X, Nonempty (Geometry.Skein.DiskEnhancement.VerticalIdentification E X) := by
  obtain ⟨s⟩ := Geometry.Skein.DiskEnhancement.initialIdentification E
  let := @s.iso
  let b {P} {x y z : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x y)
      (q : Geometry.Skein.DiskEnhancement.Feasible y z) :=
    (s.key p ⊗ₘ s.key q) ≫ (E.enhancement P).mul x y z ≫ inv (s.key (Geometry.Skein.DiskEnhancement.feasible_comp p q))
  have be {P} {x y z : VertexLabel P} (p : Geometry.Skein.DiskEnhancement.Feasible x y)
      (q : Geometry.Skein.DiskEnhancement.Feasible y z) :
      b p q ≫ s.key (Geometry.Skein.DiskEnhancement.feasible_comp p q) = (s.key p ⊗ₘ s.key q) ≫ (E.enhancement P).mul x y z := by
    simp only [b, assoc, IsIso.inv_hom_id, comp_id]
  let X : Geometry.Skein.DiskEnhancement.VerticalEvaluation o := {
    toEnhancedFamily := s.X
    cohomologyIdentification := s.identification
    composeVertical := b
    composeVertical_pull p q r := by
      erw [← cancel_mono (s.key (Geometry.Skein.DiskEnhancement.feasible_pull
              (Geometry.Skein.DiskEnhancement.feasible_comp p q) r)), assoc, s.pull,
        ← assoc, be, assoc, (E.pull r).mul,
        assoc (s.X.pull _ r ⊗ₘ _), be,
        ← assoc, ← assoc (s.X.pull _ r ⊗ₘ _), tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, s.pull, s.pull]
  }
  exact ⟨X, ⟨⟨s.key, s.mat, be, s.pull⟩⟩⟩

namespace Geometry.Skein.DiskEnhancement.VerticalIdentification

variable {E} {X : VerticalEvaluation o} (b : VerticalIdentification E X)
variable {x y z : VertexLabel P}

instance (p : Feasible x y) : IsIso (b.compareCell p) := by
  apply iso_of_mat
  rw [show (b.compareCell p).cohomology = _ from (Iso.eq_comp_inv
        ((E.enhancement P).cell x y).link).mpr (b.mat p)]
  infer_instance

def evaluateOperand (p : Feasible x y) (t : P) :
    X.cat (familyColor p) ⟶ A.cat (x.conf t) (y.conf t) :=
  b.compareCell p ≫ (E.evaluate t).cell x y

lemma evaluateOperand_mat (p : Feasible x y) (t : P) :
    (b.evaluateOperand p t).cohomology ≫ (A.cell (x.conf t) (y.conf t)).link.hom =
      X.cohomologyIdentification.evaluateAt (familyColor p) t := by
  have o := (E.evaluate t).over x y
  unfold DGModel.Over at o
  erw [evaluateOperand, MarkedDG.comp_cohomology, assoc, o, ← assoc, b.mat]
  rfl

lemma composeVertical_evaluateOperand (p : Feasible x y) (q : Feasible y z) (t : P) :
    X.composeVertical p q ≫ b.evaluateOperand (feasible_comp p q) t =
      (b.evaluateOperand p t ⊗ₘ b.evaluateOperand q t) ≫ A.mul _ _ _ := by
  erw [evaluateOperand, ← assoc, b.composeVertical, assoc, (E.evaluate t).mul, ← assoc,
      tensorHom_comp_tensorHom]
  rfl

end Geometry.Skein.DiskEnhancement.VerticalIdentification

universe w

omit [IntervalOperations] in
lemma CategoryTheory.DG.TensorProducts.map_evalFamily {I : Type} [Finite I] {X Y : I → MarkedDG}
    (B : IndexedTensor X) (D : IndexedTensor Y) (f : ∀ i, X i ⟶ Y i)
    (s : Set I) (F : LaxLabels.{w} MarkedDG) (a : ∀ i, F.obj (X i)) :
    F.map ((B.map D f).app s) (TensorProducts.evalFamily B s F a) =
      TensorProducts.evalFamily D s F (fun i => F.map (f i) (a i)) := by
  unfold TensorProducts.evalFamily
  rw [← LaxLabels.Input.push_get, IndexedTensor.push_map]
  simp

open OAI.Geometry.Skein.DiskEnhancement.ParallelComposition OAI.CategoryTheory.DG.TensorProducts
  OAI.Geometry.Skein.DiskEnhancement.VerticalEvaluation OAI.CategoryTheory.DG.MarkedDG

namespace Geometry.Skein.DiskEnhancement.VerticalIdentification

variable {I : Type} {x y z : DiskEnhancement.BoundaryFamily I P}

abbrev system (P : Topology.Prism) := (E.enhancement P).composition (familyUnits o P)

lemma feasibleFamily (p : ParallelComposition.Feasible (system E P) x y) : FeasibleFamily x y :=
  fun i t => ⟨(p i).some.get t⟩

lemma feasible (v : ArrayAction) (p : FeasibleFamily x y) :
    ParallelComposition.Feasible (system E P) x y :=
  fun i => ⟨ObjectFamily.out (v.available (familyColor (p i))).some⟩

variable [Finite I]

abbrev tensorFamily : Collection (system E P) I := fun _ _ _ => IndexedTensor.choose _

variable {E} {X : VerticalEvaluation o} (b : VerticalIdentification E X)

def tensorComparison (p : ParallelComposition.Feasible (system E P) x y) (s : Set I) :
    block (tensorFamily E x y p) s ≅ X.tensorBlock (feasibleFamily E p) s :=
  (SubsetDiagram.ev s).mapIso
    ((tensorFamily E x y p).iso (IndexedTensor.choose (X.factors (feasibleFamily E p)))
      (fun i => (asIso (b.compareCell (feasibleFamily E p i))).symm))

abbrev slide (p : ParallelComposition.Feasible (system E P) x y) (F : LaxLabels.{w} MarkedDG)
    (a : ∀ i, F.obj (orderedComposition (system E P) x y i)) :
    ∀ i, F.obj (X.factors (feasibleFamily E p) i) :=
  fun i => F.map (inv (b.compareCell _)) (a i)

lemma tensorComparison_play (p : ParallelComposition.Feasible (system E P) x y) (s : Set I)
    (F : LaxLabels.{w} MarkedDG) (a : ∀ i, F.obj (orderedComposition (system E P) x y i)) :
    F.map (b.tensorComparison p s).hom (evalFamily _ _ _ a) = evalFamily _ _ _ (b.slide p F a) :=
  map_evalFamily (tensorFamily E x y p) (IndexedTensor.choose (X.factors (feasibleFamily E p)))
    (fun i => inv (b.compareCell (feasibleFamily E p i))) s F a

omit [Finite I] in
lemma slide_mul (p : ParallelComposition.Feasible (system E P) x y)
    (q : ParallelComposition.Feasible (system E P) y z)
    (F : LaxLabels.{w} MarkedDG)
    (a : ∀ i, F.obj (orderedComposition (system E P) x y i))
    (d : ∀ i, F.obj (orderedComposition (system E P) y z i)) :
    b.slide (p.trans q) F (fun i => F.map ((system E P).mul _ _ _) (F.pair (a i) (d i))) =
      X.factorComp (feasibleFamily E p) (feasibleFamily E q) F (b.slide p F a) (b.slide q F d) := by
  funext i
  apply F.map_injective (b.compareCell (feasibleFamily E (p.trans q) i))
  unfold factorComp slide
  erw [← F.map_comp (X.composeVertical ..), b.composeVertical, F.map_comp, F.map_tensor]
  simp only [← F.map_comp, assoc, IsIso.inv_hom_id, F.map_id, comp_id]
  rfl

variable {D : Targets I P} {s : Set I}

abbrev conjugatedOperation (f : Ops X s D) (r : AdmissibleFamily (system E P) I) :
    body (tensorFamily E) s r ⟶ D (feasibleFamily E r.ok) :=
  (b.tensorComparison r.ok s).hom ≫ f (feasibleFamily E r.ok)

lemma realizesComposition {n : TargetComposition D} {f : Ops X s D} (e : PreservesComposition n f)
    (p : ParallelComposition.Feasible (system E P) x y) (q : ParallelComposition.Feasible
        (system E P) y z) :
    RealizesComposition (tensorFamily E) s (n (feasibleFamily E p) (feasibleFamily E q))
      (b.conjugatedOperation f ⟨x, y, p⟩) (b.conjugatedOperation f ⟨y, z, q⟩)
        (b.conjugatedOperation f ⟨x, z, p.trans q⟩) := by
  intro F a d
  unfold conjugatedOperation
  rw [F.map_comp, F.map_comp, F.map_comp, tensorComparison_play, tensorComparison_play,
      tensorComparison_play, slide_mul]
  exact e _ _ F _ _

include b in
lemma locked {d : MapClass} (v : ArrayAction) (s : ∀ P, (system E P).Strong d) :
    X.UniquelyDetermined := by
  intro P I fi D n t f g ef eg mat ff x y p
  have q := feasible E v p
  apply (cancel_epi (b.tensorComparison q t).hom).mp
  refine ParallelComposition.unique (tensorFamily E) t (s P) (f := b.conjugatedOperation f)
    (g := b.conjugatedOperation g)
    ?_ ?_ ?_ ⟨x, y, q⟩
  · intro r
    unfold conjugatedOperation
    rw [MarkedDG.comp_cohomology, MarkedDG.comp_cohomology, mat]
  · exact fun r => (qff_of_iso _).comp (ff _ _ _)
  · exact fun _ _ _ k l => ⟨_, b.realizesComposition ef k l, b.realizesComposition eg k l⟩

end Geometry.Skein.DiskEnhancement.VerticalIdentification

end

end OAI
