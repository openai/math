import OAI.Geometry.Skein.SpatialAlgebra.ActionOnObjects
import OAI.Geometry.Skein.VerticalComparison

/-!
Comparison at points identifies enhanced vertical composition with the geometric disk action.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open SpatialAlgebra CouponArray

def HorizontallyFullyFaithful {v : ArrayAction} (X : BarAlgebra v) : Prop :=
  ∀ {P : Topology.Prism} {n : ℕ} (a : DiskTuple P (Fin n)) (b : HeightTuple P 1)
    {x y} (e : v.Acts (a.hitBar b) x y),
      MarkedDG.QuasiFullyFaithful (X.barAction e (0, 0)).map

variable [IntervalOperations]

abbrev GeometricCell (F : GlobalDiagram .bare) (x y : FrameRow) :=
  (actual F (boundaryPair x y).signature).indexed

abbrev DiskCohomologyMap (C : CylinderAlgebra .bare) (F : GlobalDiagram .bare) :=
  ∀ x y : FrameRow, (GeometricCell F x y).cohomologyObj ⟶ DiskEnhancement.fiber C x y

variable {C : CylinderAlgebra .bare} (A : (point C).Lift)
variable {F : GlobalDiagram .bare} (s : IsLocal F) (l : DiskCohomologyMap C F)

abbrev geometricStack (x y z : FrameRow) :
    GeometricCell F x y ⊗ GeometricCell F y z ⟶ GeometricCell F x z :=
  s.pair (joinOp (e := boundaryPair x y) (d := boundaryPair y z) rfl .half)

structure StackComparison where
  step (x y : FrameRow) : GeometricCell F x y ⟶ A.cat x y
  «over» (x y : FrameRow) :
    (step x y).cohomology ≫ (A.cell x y).link.hom = l x y

  square (x y z : FrameRow) :
    geometricStack s x y z ≫ step x z =
      (step x y ⊗ₘ step y z) ≫ A.mul x y z
  obj (x y : FrameRow) : (step x y).obj = id
  iso (x y : FrameRow) : IsIso (step x y)

variable {A s l}

instance (u : StackComparison A s l) (x y) : IsIso (u.step x y) := u.iso x y

lemma StackComparison.ext {u v : StackComparison A s l}
    (h : ∀ x y, u.step x y = v.step x y) : u = v := by
  cases u; cases v; congr; funext x y; exact h x y

lemma StackComparison.unique (rig : A.Rigid) : Subsingleton (StackComparison A s l) := by
  constructor
  intro u v
  let g x y := inv (u.step x y) ≫ v.step x y
  have h (x y) : u.step x y ≫ g x y = v.step x y :=
    IsIso.hom_inv_id_assoc ..
  let lift : A.Map A (point C).identity := {
    cell := g
    «over» x y := by
      let : IsIso (u.step x y).cohomology :=
        inferInstanceAs (IsIso (MarkedDG.cohomology.map (u.step x y)))
      change (g x y).cohomology ≫ (A.cell x y).link.hom = _ ≫ 𝟙 _
      apply (cancel_epi (u.step x y).cohomology).mp
      rw [comp_id, ← Category.assoc, ← MarkedDG.comp_cohomology, h, v.over, u.over]

    mul x y z := by
      change A.mul x y z ≫ g x z = (g x y ⊗ₘ g y z) ≫ A.mul x y z
      apply (cancel_epi (u.step x y ⊗ₘ u.step y z)).mp
      rw [← Category.assoc, ← u.square, Category.assoc, h, v.square,
        ← Category.assoc (u.step x y ⊗ₘ _), tensorHom_comp_tensorHom, h, h]
  }
  apply StackComparison.ext
  intro x y
  have e : g x y = 𝟙 _ := congrArg (fun f => f.cell x y) (rig.eq lift)
  rw [← h, e, comp_id]

variable {o : PrismExtension C} {v : ArrayAction} (j : StackLayout v)
variable {X : BarAlgebra v} (E : Trace o X.toEnhancedFamily)

variable (s l)

structure PointComparison where
  via {x y : FrameRow} (p : NonemptyFiber x y) : X.cat (pointColor p) ⟶ GeometricCell F x y
  «over» {x y : FrameRow} (p : NonemptyFiber x y) :
    (via p).cohomology ≫ l x y = E.evaluateAt (pointColor p) Topology.Prism.unit.point
  obj {x y : FrameRow} (p : NonemptyFiber x y) (a) : (via p).obj a = a.get Topology.Prism.unit.point
  square {x y z : FrameRow} (p : NonemptyFiber x y) (q : NonemptyFiber y z) :
    j.stack X p q ≫ via (nonemptyFiberComp p q) =
      (via p ⊗ₘ via q) ≫ geometricStack s x y z
  iso {x y : FrameRow} (p : NonemptyFiber x y) : IsIso (via p)

variable {s l j E} {x y z : FrameRow}

namespace PointComparison

variable (m : DiskEnhancement.PointComparison s l j E)

instance (p : NonemptyFiber x y) : IsIso (m.via p) := m.iso p

def toVerticalComparison (u : StackComparison A s l) : VerticalComparison j A E where
  step p := m.via p ≫ u.step ..
  «over» p := by rw [MarkedDG.comp_cohomology,Category.assoc,u.over,m.over]
  square p q := by
    rw [← Category.assoc, m.square, Category.assoc, u.square,
      ← Category.assoc, tensorHom_comp_tensorHom]

omit [IntervalOperations] in
lemma from_empty {S T : MarkedDG} (h : IsEmpty S.Obj) : Nonempty (S ⟶ T) := by
  refine ⟨MarkedDG.strict (?_ : S.dgCat ⟶ T.dgCat)⟩
  constructor
  all_goals intros; exfalso; exact h.false (by assumption)

lemma exists_stackComparison (r : VerticalComparison j A E) :
    ∃ u : StackComparison A s l, ∀ x y (p : NonemptyFiber x y),
      m.via p ≫ u.step x y = r.step p := by
  choose f eq using show ∀ x y, ∃ f : GeometricCell F x y ⟶ A.cat x y,
      ∀ p : NonemptyFiber x y, m.via p ≫ f = r.step p from by
    intro x y
    by_cases h : NonemptyFiber x y
    · exact ⟨inv (m.via h) ≫ r.step h, fun _ => IsIso.hom_inv_id_assoc ..⟩
    · have e : IsEmpty (GeometricCell F x y).Obj := not_nonempty_iff.mp h
      exact ⟨(from_empty e).some, fun p => (h p).elim⟩
  have obj (x y) : (f x y).obj = id := by
    funext a
    let p : NonemptyFiber x y := ⟨a⟩

    let b := (inv (m.via p)).obj a
    have e : (m.via p).obj b = a :=
      congrArg (fun g => g.obj a) (IsIso.inv_hom_id (m.via p))
    change _ = a
    calc
      _ = (m.via p ≫ f x y).obj b := congrArg (f x y).obj e.symm
      _ = (m.via p).obj b := by rw [eq,r.step_obj,m.obj]
      _ = _ := e
  refine ⟨⟨f, ?_, ?_, obj, ?_⟩, eq⟩
  · intro x y
    by_cases h : NonemptyFiber x y
    · let : IsIso (m.via h).cohomology :=
        inferInstanceAs (IsIso (MarkedDG.cohomology.map (m.via h)))
      apply (cancel_epi (m.via h).cohomology).mp
      rw [← Category.assoc, ← MarkedDG.comp_cohomology, eq, r.over, m.over]
    exact CohomologyCat.ext (fun a => (h ⟨a⟩).elim) (fun a => (h ⟨a⟩).elim)
  · intro x y z
    rcases isEmpty_or_nonempty (GeometricCell F x y ⊗ GeometricCell F y z).Obj with e|⟨⟨⟨a,b⟩⟩⟩
    · exact MarkedDG.empty_ext e ..
    have p : NonemptyFiber x y := ⟨a⟩
    have q : NonemptyFiber y z := ⟨b⟩
    apply (cancel_epi (m.via p ⊗ₘ m.via q)).mp
    rw [← Category.assoc, ← m.square, Category.assoc, eq, r.square,
      ← Category.assoc (m.via p ⊗ₘ _), tensorHom_comp_tensorHom, eq, eq]

  · intro x y
    by_cases h : NonemptyFiber x y
    · rw [show f x y = inv (m.via h) ≫ r.step h by rw [← eq, IsIso.inv_hom_id_assoc]]
      infer_instance
    have ff : MarkedDG.QuasiFullyFaithful (f x y) := fun a => (h ⟨a⟩).elim
    exact ff.isIso (by rw [obj]; exact Function.bijective_id)

lemma compare (m : DiskEnhancement.PointComparison s l j E) :
    Nonempty (StackComparison A s l) ↔ Nonempty (VerticalComparison j A E) :=
  ⟨fun ⟨u⟩ => ⟨m.toVerticalComparison u⟩, fun ⟨r⟩ => ⟨(m.exists_stackComparison r).choose⟩⟩

end PointComparison

omit [IntervalOperations] in
def forgetColors {P : Topology.Prism} {I : Type} {c : EdgeColor P} {b : I → EdgeColor P}
    (n : Operation b c) : Operation (fun i => (b i).out) c.out :=
  ⟨n.used, n.operationFamily.out⟩

omit [IntervalOperations] in section
variable (s X) in

structure FamilyComparison where
  compareFamily {P : Topology.Prism} (c : EdgeColor P) :
    X.cat c ⟶ (SpatialAlgebra.fiber F c.out).indexed
  iso {P : Topology.Prism} (c : EdgeColor P) : IsIso (compareFamily c)
  obj {P : Topology.Prism} (c : EdgeColor P) (n : ObjectFamily c) : (compareFamily c).obj n = n.out
  pose {P a b} {f : BarFamily P a b} {d d'} (e : v.Acts f d d') (i : Cell b) :
    (X.barAction e i).CommSquare (s.algebra.partialAction (forgetColors (v.induce e i)))
      (fun k => compareFamily (d.edgeColor k)) (compareFamily (d'.edgeColor i))

namespace FamilyComparison
variable (m : FamilyComparison s X)

instance {P : Topology.Prism} (c : EdgeColor P) : IsIso (m.compareFamily c) := m.iso c

abbrev toHead (F : GlobalDiagram .bare) {x y : FrameRow} (p : NonemptyFiber x y) :
    GeometricCell F x y ⟶ (SpatialAlgebra.fiber F (pointColor p).out).indexed :=
  MarkedDG.strict (toVertexFiber F (boundaryPair x y).signature)

instance (p : NonemptyFiber x y) : IsIso (toHead F p) :=
  inferInstanceAs (IsIso (MarkedDG.strict (toVertexFiber F (boundaryPair x y).signature)))

def comparePoint (p : NonemptyFiber x y) : X.cat (pointColor p) ⟶ GeometricCell F x y :=
  m.compareFamily (pointColor p) ≫ inv (toHead F p)

instance (p : NonemptyFiber x y) : IsIso (m.comparePoint p) := by
  unfold comparePoint; infer_instance

lemma comparePoint_toHead (p : NonemptyFiber x y) :
    m.comparePoint p ≫ toHead F p = m.compareFamily (pointColor p) := by
  rw [comparePoint, Category.assoc, IsIso.inv_hom_id, comp_id]

lemma comparePoint_obj (p : NonemptyFiber x y) (a : ObjectFamily (pointColor p)) :
    (m.comparePoint p).obj a = a.get Topology.Prism.unit.point := by
  have h : (toHead F p).obj ((m.comparePoint p).obj a) = a.out :=
    (congrArg (fun g => g.obj a) (m.comparePoint_toHead p)).trans (m.obj ..)
  exact congrArg (fun n => n.get Topology.Prism.unit.point) h

def Aligned (m : FamilyComparison s X) (E : Trace o X.toEnhancedFamily) (l : DiskCohomologyMap C F) :
    Prop :=
  ∀ ⦃x y⦄ (p : NonemptyFiber x y),
    (m.comparePoint p).cohomology ≫ l x y = E.evaluateAt (pointColor p) Topology.Prism.unit.point

end FamilyComparison
end

abbrev composablePair (p : NonemptyFiber x y) (q : NonemptyFiber y z) :=
  stackInputs (feasibleOf p) (feasibleOf q)

abbrev geometricStackGenerator (x y z : FrameRow) :=
  binaryAtVertex (joinOp (e := boundaryPair x y) (d := boundaryPair y z) rfl .half)

def pairVariables (p : NonemptyFiber x y) (q : NonemptyFiber y z) :
    (i : Bool) → Operation (fun k => ((composablePair p q).edgeColor k).out)
      (vertex (inputs (boundaryPair x y) (boundaryPair y z) i)) :=
  Bool.rec (Operation.var (fun k => ((composablePair p q).edgeColor k).out) (0, 0))
    (Operation.var (fun k => ((composablePair p q).edgeColor k).out) (0, 1))

omit [IntervalOperations] in
lemma pairVariables_disjointInputs (p : NonemptyFiber x y) (q : NonemptyFiber y z) :
    DisjointUses (pairVariables p q) := by
  rintro (_|_) (_|_) k h a
  · rfl

  · change k = (0, 0) at h; cases h
    exact absurd (show ((0, 0) : Cell (1, 2)) = (0, 1) from a) (by decide)
  · change k = (0, 0) at a; cases a
    exact absurd (show ((0, 0) : Cell (1, 2)) = (0, 1) from h) (by decide)
  · rfl

abbrev stackTerm (j : StackLayout v) (p : NonemptyFiber x y) (q : NonemptyFiber y z) :=
  forgetColors (v.induce (j.realizesStacking (feasibleOf p) (feasibleOf q)) (0, 0))

def RealizesStack (j : StackLayout v) : Prop :=
  ∀ ⦃x y z⦄ (p : NonemptyFiber x y) (q : NonemptyFiber y z),
    stackTerm j p q = (geometricStackGenerator x y z).useOperations _
      (pairVariables_disjointInputs p q)

omit [IntervalOperations] in
lemma var_id {I : Type} [Finite I] {b : I → Color (allSignatures .bare) Topology.Prism.unit}
    (i : I) :
    s.algebra.partialAction (.var b i) = ((s.algebra.tensorInputs b).var i).post (𝟙 _) := by
  rw [Algebra.partialAction_var]
  apply SupportedMap.ext_eval
  intros; simp

lemma stackTerm_double (c : RealizesStack j) (p : NonemptyFiber x y) (q : NonemptyFiber y z)
    (d : DisjointUnion (s.algebra.partialAction (stackTerm j p q)).support {(0, 0)} {(0, 1)}) :
    (s.algebra.partialAction (stackTerm j p q)).double d = (by have g := s.fiberPair (geometricStackGenerator x y z); exact g) := by
  have u := var_id (s := s) (b := fun k => ((composablePair p q).edgeColor k).out) (0, 0)
  have t := var_id (s := s) (b := fun k => ((composablePair p q).edgeColor k).out) (0, 1)
  have e := s.algebra.double_eq (stackTerm j p q) both_orderedSystem d (geometricStackGenerator x y z)
    (pairVariables p q) (pairVariables_disjointInputs p q) (c p q) _ _ u t
  rw [s.binaryAction] at e
  have h : (𝟙 _ ⊗ₘ 𝟙 _) ≫ s.fiberPair (geometricStackGenerator x y z) = s.fiberPair (geometricStackGenerator x y z) := by simp
  exact e.trans h

namespace FamilyComparison
variable (m : FamilyComparison s X)

lemma stack_compareFamily (c : RealizesStack j) (p : NonemptyFiber x y) (q : NonemptyFiber y z) :
    j.stack X p q ≫ m.compareFamily (pointColor (nonemptyFiberComp p q)) =
      (m.compareFamily (pointColor p) ⊗ₘ m.compareFamily (pointColor q)) ≫
        s.fiberPair (geometricStackGenerator x y z) := by
  have h := m.pose (j.realizesStacking (feasibleOf p) (feasibleOf q)) (0, 0)
  have d := j.cuts X (feasibleOf p) (feasibleOf q)
  have e := (SupportedMap.commSquare_double_iff d (by rw [← h.support]; exact d) both_orderedSystem).mp h

  have d' := d
  rw [h.support] at d'
  have g :=
    congrArg (fun f => (m.compareFamily (pointColor p) ⊗ₘ m.compareFamily (pointColor q)) ≫ f)
    (stackTerm_double c p q d')
  have t := e.trans g
  exact t

lemma geometricStack_toHead (s : IsLocal F) (p : NonemptyFiber x y) (q : NonemptyFiber y z) :
    geometricStack s x y z ≫ toHead F (nonemptyFiberComp p q) =
      (toHead F p ⊗ₘ toHead F q) ≫ s.fiberPair (geometricStackGenerator x y z) := by
  have e := s.pair_enter (joinOp (e := boundaryPair x y) (d := boundaryPair y z) rfl .half)
  exact e

def pointComparison (c : RealizesStack j) (e : m.Aligned E l) :
    DiskEnhancement.PointComparison s l j E where
  via := m.comparePoint
  «over» p := e p
  obj := m.comparePoint_obj
  iso _ := inferInstance
  square p q := by
    rw [← cancel_mono (toHead F (nonemptyFiberComp p q)), Category.assoc, m.comparePoint_toHead,
      m.stack_compareFamily c, Category.assoc, geometricStack_toHead]
    rw [← Category.assoc (m.comparePoint p ⊗ₘ _), tensorHom_comp_tensorHom, m.comparePoint_toHead,
        m.comparePoint_toHead]

end FamilyComparison

end

end OAI.Geometry.Skein.DiskEnhancement
