import OAI.CategoryTheory.DG.SpecializationLift
import OAI.Geometry.Skein.CouponArray.TracedAlgebras
import OAI.Geometry.Skein.VerticalComparison

/-!
Vertical evaluation consists of compatible composition maps and their pullbacks along prism maps.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

lemma visits {P : Topology.Prism} (c : EdgeColor P) :
    ∃ x y, ∃ p : Feasible x y, familyColor p = c := by
  obtain ⟨⟨⟨x, y⟩, p⟩, rfl⟩ := (LabelPair.colorEquiv _ _).surjective c
  exact ⟨x, y, p, rfl⟩

abbrev feasible_pull {P Q : Topology.Prism} {x y : VertexLabel P} (p : Feasible x y) (r : Q ⟶ P) :
    Feasible (x.pull r) (y.pull r) := p.pull r

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {P Q R : Topology.Prism}

structure VerticalEvaluation (o : PrismExtension C) extends EnhancedFamily (Rectangles .plain) where
  cohomologyIdentification : Trace o toEnhancedFamily
  composeVertical {P : Topology.Prism} {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z) :
    toEnhancedFamily.cat (familyColor p) ⊗ toEnhancedFamily.cat (familyColor q) ⟶ toEnhancedFamily.cat (familyColor (feasible_comp p q))
  composeVertical_pull {P Q : Topology.Prism} {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z) (r : Q ⟶ P) :
    composeVertical p q ≫ pull _ r = (pull _ r ⊗ₘ pull _ r) ≫ composeVertical (feasible_pull p r) (feasible_pull q r)

variable {X Y Z : VerticalEvaluation o}

def StackLayout.verticalEvaluation {v : ArrayAction} (j : StackLayout v) (m : TracedAlgebra v o) :
    VerticalEvaluation o where
  toEnhancedFamily := m.image.toEnhancedFamily
  cohomologyIdentification := m.trace
  composeVertical p q := j.half m.image p q
  composeVertical_pull p q r := j.half_pull _ p q r

/-- A comparison over a single base map. -/
structure BaseChangeMap (X Y : VerticalEvaluation o) (r : Q ⟶ P) where
  app (c : EdgeColor P) : X.cat c ⟶ Y.cat (c.pull r)
  «over» (c : EdgeColor P) :
    (app c).cohomology ≫ Y.cohomologyIdentification.link (c.pull r) = X.cohomologyIdentification.link c ≫ o.pull c.out r
  composeVertical {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z) :
    X.composeVertical p q ≫ app _ =
      (app _ ⊗ₘ app _) ≫ Y.composeVertical (feasible_pull p r) (feasible_pull q r)

def VerticalEvaluation.pullbackMap (X : VerticalEvaluation o) (r : Q ⟶ P) :
    BaseChangeMap X X r where
  app c := X.pull c r
  «over» c := X.cohomologyIdentification.pull c r
  composeVertical p q := X.composeVertical_pull p q r

namespace BaseChangeMap
variable {r : Q ⟶ P} (f : BaseChangeMap X Y r)

lemma obj (c : EdgeColor P) (i : ObjectFamily c) :
    (f.app c).obj i = i.pull r :=

  ObjectFamily.out.injective (congrArg (fun k => k.obj i) (f.over c))

lemma dk (c : EdgeColor P) : MarkedDG.DKEquivalence (f.app c) := by
  apply (MarkedDG.cohomology_dk_iff _).mp
  apply (CohomologyCat.dk_of_iso (Y.cohomologyIdentification.link (c.pull r))).of_comp_left
  rw [f.over]
  exact (CohomologyCat.dk_of_iso _).comp (o.dk_pull ..)

lemma same_mat (g : BaseChangeMap X Y r) (c : EdgeColor P) :
    (f.app c).cohomology = (g.app c).cohomology :=
  (cancel_mono (Y.cohomologyIdentification.link (c.pull r))).mp ((f.over c).trans (g.over c).symm)

def seq {s : R ⟶ Q} (g : BaseChangeMap Y Z s) : BaseChangeMap X Z (s ≫ r) where
  app c := f.app c ≫ g.app _
  «over» c := by
    erw [MarkedDG.comp_cohomology, assoc, g.over, ← assoc, f.over, assoc, o.pull_comp]
    rfl
  composeVertical p q := by
    rw [← assoc, f.composeVertical, assoc]
    erw [g.composeVertical, ← assoc, tensorHom_comp_tensorHom]
    rfl

universe w

lemma evalLabels {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z)
    (F : LaxLabels.{w} MarkedDG)
    (i : F.obj (X.cat (familyColor p))) (j : F.obj (X.cat (familyColor q))) :
    F.map (f.app _) (F.map (X.composeVertical p q) (F.pair i j)) =
      F.map (Y.composeVertical (feasible_pull p r) (feasible_pull q r))
        (F.pair (F.map (f.app _) i) (F.map (f.app _) j)) := by
  rw [← F.map_comp, f.composeVertical, F.map_comp, F.map_tensor]

include f in
lemma label {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z)
    (i : ObjectFamily (familyColor p)) (j : ObjectFamily (familyColor q)) :
    ObjectFamily.pull ((X.composeVertical p q).obj (i, j)) r =
      (Y.composeVertical (feasible_pull p r) (feasible_pull q r)).obj (i.pull r, j.pull r) := by
  rw [← f.obj, ← f.obj, ← f.obj]
  exact f.evalLabels p q MarkedDG.objectLabels i j

variable (h : BaseChangeMap X Y (𝟙 Topology.Prism.unit))

include h in
lemma same_label {x y z : VertexLabel P} (p : Feasible x y) (q : Feasible y z)
    (i : ObjectFamily (familyColor p)) (j : ObjectFamily (familyColor q)) :
    (X.composeVertical p q).obj (i, j) = (Y.composeVertical p q).obj (i, j) := by
  apply ObjectFamily.ext
  intro t
  let w := Topology.Prism.const Topology.Prism.unit t
  have e :
      ObjectFamily.pull ((X.composeVertical p q).obj (i, j)) w = ObjectFamily.pull
        ((Y.composeVertical p q).obj (i, j)) w :=
    (((X.pullbackMap w).seq h).label p q i j).trans ((Y.pullbackMap w).label p q i j).symm
  exact congrArg (fun a => a.get Topology.Prism.unit.point) e

include h in
lemma spreads (P : Topology.Prism) : Nonempty (BaseChangeMap X Y (𝟙 P)) := by
  let w := Topology.Prism.const Topology.Prism.unit P.point
  let k := (X.pullbackMap w).seq h
  choose g obj sq using fun c : EdgeColor P =>
    (Y.cohomologyIdentification.dk_pull c w).qff.lift_exists (k.app c) id
      (by intro i; rw [Y.pull_obj, k.obj]; rfl)
  refine ⟨⟨g, ?_, ?_⟩⟩
  · intro c
    rw [o.pull_id c.out, comp_id]
    apply (o.dk_pull c.out w).qff.cancel
    · intro i
      rw [CohomologyCat.comp_obj, Function.comp_apply, MarkedDG.Hom.cohomology_obj, obj]
      rfl

    erw [assoc, ← Y.cohomologyIdentification.pull c w, ← assoc, ← MarkedDG.comp_cohomology, sq]
    exact k.over c
  · intro x y z p q
    change X.composeVertical p q ≫ g _ = (g _ ⊗ₘ g _) ≫ Y.composeVertical p q
    apply (Y.cohomologyIdentification.dk_pull _ w).qff.cancel
    · rintro ⟨i, j⟩
      rw [MarkedDG.comp_obj, MarkedDG.comp_obj, MarkedDG.tensor_obj, obj, obj, obj]
      exact h.same_label p q i j
    rw [assoc, assoc, Y.composeVertical_pull, ← assoc (g _ ⊗ₘ g _), tensorHom_comp_tensorHom, sq,
        sq, sq]
    exact k.composeVertical p q

end BaseChangeMap

def StackLayout.baseChangeMap {v : ArrayAction} (j : StackLayout v) {m n : TracedAlgebra v o}
    (f : TestIso (fun e => StackGenerator _ _ e) m n) :
    BaseChangeMap (j.verticalEvaluation m) (j.verticalEvaluation n) (𝟙 Topology.Prism.unit) where
  app := f.app
  «over» c := by rw [o.pull_id,comp_id]; exact f.over c
  composeVertical p q := by
    have h := (SupportedMap.commSquare_double_iff (j.cuts m.image p q) (j.cuts n.image p q)
      both_orderedSystem).mp (f.barAction_sq StackGenerator.elementary (j.realizesStacking p q) _)
    exact h

abbrev BoundaryFamily (I : Type) (P : Topology.Prism) := I → VertexLabel P

variable {I : Type}

abbrev BoundaryFamily.pull (x : DiskEnhancement.BoundaryFamily I P) (r : Q ⟶ P) :
    DiskEnhancement.BoundaryFamily I Q :=
  fun i => (x i).pull r

abbrev FeasibleFamily (x y : DiskEnhancement.BoundaryFamily I P) := ∀ i, Feasible (x i) (y i)

variable {x y z : DiskEnhancement.BoundaryFamily I P}

abbrev FeasibleFamily.colors (p : FeasibleFamily x y) : I → EdgeColor P :=
  fun i => familyColor (p i)

lemma FeasibleFamily.seq (p : FeasibleFamily x y) (q : FeasibleFamily y z) : FeasibleFamily x z :=
  fun i => feasible_comp (p i) (q i)

omit [IntervalOperations] in
lemma FeasibleFamily.pull (p : FeasibleFamily x y) (r : Q ⟶ P) :
    FeasibleFamily (x.pull r) (y.pull r) :=
  fun i => feasible_pull (p i) r

open OAI.CategoryTheory.DG.TensorProducts OAI.CategoryTheory.DG.MarkedDG

namespace VerticalEvaluation

universe w

abbrev factors (X : VerticalEvaluation o) (p : FeasibleFamily x y) (i : I) := X.cat (p.colors i)

abbrev factorComp (X : VerticalEvaluation o) (p : FeasibleFamily x y) (q : FeasibleFamily y z)
    (F : LaxLabels.{w} MarkedDG) (a : ∀ i, F.obj (X.factors p i)) (b : ∀ i, F.obj (X.factors q i)) :
    ∀ i, F.obj (X.factors (p.seq q) i) :=
  fun i => F.map (X.composeVertical (p i) (q i)) (F.pair (a i) (b i))

abbrev tensorBlock [Finite I] (X : VerticalEvaluation o) (p : FeasibleFamily x y) (s : Set I) :=
  block (IndexedTensor.choose (X.factors p)) s

abbrev Targets (I : Type) (P : Topology.Prism) :=
  ∀ {x y : DiskEnhancement.BoundaryFamily I P}, FeasibleFamily x y → MarkedDG

abbrev TargetComposition (D : Targets I P) :=
  ∀ {x y z : DiskEnhancement.BoundaryFamily I P} (p : FeasibleFamily x y) (q : FeasibleFamily y z),
    D p ⊗ D q ⟶ D (p.seq q)

abbrev Ops [Finite I] (X : VerticalEvaluation o) (s : Set I) (D : Targets I P) :=
  ∀ {x y : DiskEnhancement.BoundaryFamily I P} (p : FeasibleFamily x y), X.tensorBlock p s ⟶ D p

def PreservesComposition [Finite I] {D : Targets I P} (n : TargetComposition D)
    {s : Set I} (f : Ops X s D) : Prop :=
  ∀ {x y z : DiskEnhancement.BoundaryFamily I P} (p : FeasibleFamily x y) (q : FeasibleFamily y z)
    (F : LaxLabels.{1} MarkedDG)
    (a : ∀ i, F.obj (X.factors p i)) (b : ∀ i, F.obj (X.factors q i)),
    F.map (n p q) (F.pair (F.map (f p) (evalFamily _ _ _ a)) (F.map (f q) (evalFamily _ _ _ b))) =
      F.map (f (p.seq q)) (evalFamily _ _ _ (X.factorComp p q F a b))

/-- Parallel rigidity. -/
def UniquelyDetermined (X : VerticalEvaluation o) : Prop :=
  ∀ {P : Topology.Prism} {I : Type} [Finite I] {D : Targets I P} (n : TargetComposition D)
    {s : Set I} {f g : Ops X s D},
    PreservesComposition n f → PreservesComposition n g →
    (∀ x y (p : FeasibleFamily x y), (f p).cohomology = (g p).cohomology) →
    (∀ x y (p : FeasibleFamily x y), QuasiFullyFaithful (f p)) →
    ∀ x y (p : FeasibleFamily x y), f p = g p

lemma UniquelyDetermined.unique (lock : X.UniquelyDetermined) {r : Q ⟶ P}
    (u v : BaseChangeMap X Y r)
    (c : EdgeColor P) : u.app c = v.app c := by
  let D : Targets Unit P := fun p => Y.cat ((p.colors ()).pull r)
  let n : TargetComposition D := fun p q => Y.composeVertical (p.pull r ()) (q.pull r ())
  let w (f : BaseChangeMap X Y r) : Ops X Set.univ D :=
    fun p => (VacuumPlacement.TensorObjects.single (X.factors p)).hom ≫ f.app _
  have ev (f : BaseChangeMap X Y r) {x y : DiskEnhancement.BoundaryFamily Unit P}
      (p : FeasibleFamily x y)
      (F : LaxLabels.{1} MarkedDG) (a : ∀ i, F.obj (X.factors p i)) :
      F.map (w f p) (evalFamily _ _ _ a) = F.map (f.app (p.colors ())) (a ()) := by
    erw [F.map_comp, VacuumPlacement.TensorObjects.single_enumeration F a]
  have doub (f : BaseChangeMap X Y r) : PreservesComposition n (w f) := by
    intro _ _ _ p q F a b
    rw [ev, ev, ev]
    exact (f.evalLabels (p ()) (q ()) F (a ()) (b ())).symm
  obtain ⟨x, y, p, rfl⟩ := visits c
  let d : FeasibleFamily (fun _ : Unit => x) (fun _ => y) := fun _ => p
  apply (cancel_epi (VacuumPlacement.TensorObjects.single (X.factors d)).hom).mp
  refine lock n (doub u) (doub v) ?_ ?_ _ _ d
  · intro _ _ _
    rw [MarkedDG.comp_cohomology, MarkedDG.comp_cohomology, u.same_mat v]
  · exact fun _ _ _ => (qff_of_iso _).comp (u.dk _).qff

end VerticalEvaluation

/-- Comparison across all prisms. -/
structure NaturalComparison (X Y : VerticalEvaluation o) where
  baseChangeMap (P : Topology.Prism) : BaseChangeMap X Y (𝟙 P)
  natural {P Q : Topology.Prism} (c : EdgeColor P) (r : Q ⟶ P) :
    X.pull c r ≫ (baseChangeMap Q).app _ = (baseChangeMap P).app c ≫ Y.pull c r

namespace NaturalComparison

variable (f : NaturalComparison X Y)

abbrev base : X.toEnhancedFamily ⟶ Y.toEnhancedFamily :=
  ⟨fun c => (f.baseChangeMap _).app c, fun c => (f.baseChangeMap _).obj c, f.natural⟩

lemma «over» : X.cohomologyIdentification.PreservedBy Y.cohomologyIdentification f.base :=
  ⟨fun c => ((f.baseChangeMap _).over c).trans (by rw [o.pull_id, comp_id])⟩

lemma extend (h : BaseChangeMap X Y (𝟙 Topology.Prism.unit)) (l : X.UniquelyDetermined) :
    Nonempty (NaturalComparison X Y) := by
  let k P := Classical.choice (h.spreads P)
  exact ⟨⟨k, fun c r => l.unique ((X.pullbackMap r).seq (k _)) ((k _).seq (Y.pullbackMap r)) c⟩⟩

end NaturalComparison

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {P Q R : Topology.Prism}
variable (X : VerticalEvaluation o)
variable {I J : Type} [Finite I] [Finite J]
variable {a b c : EdgeColor P}
variable {u : I → EdgeColor P}

namespace VerticalEvaluation

def mirror (s : SpatialAlgebra.Unary a b) :
    (X.cat a).cohomologyObj ⟶ (X.cat b).cohomologyObj :=
  X.cohomologyIdentification.link a ≫ o.unary s.out ≫ inv (X.cohomologyIdentification.link b)

lemma mirror_link (s : SpatialAlgebra.Unary a b) :
    X.mirror s ≫ X.cohomologyIdentification.link b = X.cohomologyIdentification.link a ≫
      o.unary s.out := by
  erw [VerticalEvaluation.mirror, assoc, assoc, IsIso.inv_hom_id, comp_id]

lemma mirror_obj (s : SpatialAlgebra.Unary a b) (x : ObjectFamily a) :
    (X.mirror s).obj x = s.apply x :=
  ObjectFamily.out.injective (congrArg (fun g => g.obj x) (X.mirror_link s))

lemma mirror_id (a : EdgeColor P) : X.mirror (.id a) = 𝟙 _ := by
  erw [VerticalEvaluation.mirror, Unary.out_id, o.unary_id, id_comp, IsIso.hom_inv_id]

lemma mirror_seq (s : SpatialAlgebra.Unary a b) (t : SpatialAlgebra.Unary b c) :
    X.mirror (s.seq t) = X.mirror s ≫ X.mirror t := by
  erw [← cancel_mono (X.cohomologyIdentification.link c), assoc (X.mirror s), mirror_link,
      mirror_link,
    Unary.out_seq, o.unary_seq, ← assoc (X.mirror _), mirror_link, assoc]

abbrev tensorFamily (u : I → EdgeColor P) :=
  IndexedTensor.choose (fun i => X.cat (u i))

abbrev supportedMap (u : I → EdgeColor P) (c : EdgeColor P) :=
  SupportedMap (X.tensorFamily u).diagram (X.cat c)

end VerticalEvaluation

open OAI.CategoryTheory.DG.MarkedDG

structure Realizes (n : Operation u c) (q : X.supportedMap u c) : Prop where
  inputSupport : q.support = n.used
  onLabels : ∀ x, q.evalLabels objectLabels x = n.evaluate x
  partialMap : ∀ x i (p : i ∈ n.used),
    (q.specialize x (i := i) (inputSupport.symm ▸ p)).cohomology = X.mirror (n.partialApply x p)

namespace Realizes

lemma var (u : I → EdgeColor P) (i : I) :
    DiskEnhancement.Realizes X (.var u i) ((X.tensorFamily u).var i) where
  inputSupport := rfl
  onLabels x := SupportedMap.var_evalLabels _ objectLabels x
  partialMap x k h := by
    obtain rfl : k = i := h
    have e : ((X.tensorFamily u).var k).specialize x rfl = 𝟙 _ := by
      apply SupportedMap.constObj_ext x
      intro F z a
      rw [SupportedMap.specialize_evalLabels _ _ _ z a, SupportedMap.var_evalLabels, F.map_id]
    rw [e, id_cohomology, Operation.partialApply_var, X.mirror_id]

variable {X} {n : Operation u c} {q : X.supportedMap u c}
variable {w : J → EdgeColor P} {m : ∀ i, Operation w (u i)}
variable {k : ∀ i, X.supportedMap w (u i)}

omit [Finite I] in
lemma disjointInputs (h : ∀ i, DiskEnhancement.Realizes X (m i) (k i)) (a : DisjointUses m) :
    SupportedMap.DisjointSupports k := by
  intro i j ne
  rw [(h i).inputSupport, (h j).inputSupport, Set.disjoint_left]
  exact fun _ l r => ne (a l r)

lemma sub (s : DiskEnhancement.Realizes X n q) (h : ∀ i, DiskEnhancement.Realizes X (m i) (k i))
    {a : DisjointUses m} {d : SupportedMap.DisjointSupports k} :
    DiskEnhancement.Realizes X (n.sub m a) ((X.tensorFamily u).substitute k d q) where
  inputSupport := by
    simp_rw [IndexedTensor.substitute_support, s.inputSupport, Operation.used_sub, (h _).inputSupport]
    ext; simp
  onLabels x := by
    rw [SupportedMap.sub_evalLabels, s.onLabels]
    exact congrArg n.evaluate (funext fun i => (h i).onLabels x)
  partialMap x j p := by
    obtain ⟨⟨i, r⟩, t⟩ := p
    have y : j ∈ (k i).support := (h i).inputSupport.symm ▸ t
    rw [SupportedMap.specialize_sub q k d (s.inputSupport.symm ▸ r) y,
        Operation.partialApply_sub n m a r t x,
      comp_cohomology, (h i).partialMap x j t, s.partialMap _ i r, X.mirror_seq]
    simp_rw [(h _).onLabels]

lemma from_chart {v : ArrayAction} (j : StackLayout v) (m : TracedAlgebra v o)
    {a b : ArrayIdx} {f : BarFamily P a b} {x y}
    (e : v.Acts f x y) (t : Cell b) :
    DiskEnhancement.Realizes (j.verticalEvaluation m) (v.induce e t) (m.image.barAction e t) where
  inputSupport := (m.image.scope ..).trans (v.used ..).symm
  onLabels := m.image.obj e t
  partialMap z i p := by
    rw [← cancel_mono ((j.verticalEvaluation m).cohomologyIdentification.link (y.edgeColor t)),
        VerticalEvaluation.mirror_link]
    exact m.preservesBarTrace e t z p

omit [IntervalOperations] in
private lemma spoke {x y : ∀ i, ObjectFamily (u i)} {i : I}
    (same : ∀ k, k ≠ i → x k = y k) (p : i ∈ n.used) :
    n.partialApply x p = n.partialApply y p := by
  apply Unary.atInput_injective (unaryInput (u i)) ()
  rw [Operation.atInput_partialApply, Operation.atInput_partialApply]
  apply Operation.sub_congr₀
  intro k
  by_cases h : k = i
  · subst k; rw [variableSpecialization_self, variableSpecialization_self]
  · rw [variableSpecialization_of_ne _ h, variableSpecialization_of_ne _ h, same k h]

lemma partialMap_obj (e : ∀ x, q.evalLabels objectLabels x = n.evaluate x)
    (x : ∀ i, ObjectFamily (u i)) {i} (d : i ∈ q.support) (p : i ∈ n.used)
    (z : ObjectFamily (u i)) :
    (q.specialize x d).obj z = (n.partialApply x p).apply z := by
  classical
  let y := Function.update x i z
  have same (k) (h : k ≠ i) : y k = x k := Function.update_of_ne h _ _
  rw [← spoke same p, ← show y i = z from Function.update_self ..,
    Operation.emit_partialApply, ← e]
  exact SupportedMap.specialize_evalLabels q x d (F := objectLabels) y same

end Realizes

variable {X} {Y : VerticalEvaluation o}

namespace BaseChangeMap
variable {r : Q ⟶ P} (f : BaseChangeMap X Y r)

lemma mirror_sq (s : SpatialAlgebra.Unary a b) :
    X.mirror s ≫ (f.app b).cohomology =
      (f.app a).cohomology ≫ Y.mirror (s.pull r) := by
  erw [← cancel_mono (Y.cohomologyIdentification.link (b.pull r)), assoc, f.over,
    ← assoc, X.mirror_link, assoc, o.unary_pull,
    assoc (f.app a).cohomology, Y.mirror_link, ← assoc (f.app a).cohomology, f.over, assoc]
  rfl

abbrev inputs (u : I → EdgeColor P) (i : I) := f.app (u i)

abbrev pulls (r : Q ⟶ P) (u : I → EdgeColor P) (i : I) := (u i).pull r

variable {n : Operation u c} {q : X.supportedMap u c} {m : Y.supportedMap (pulls r u) (c.pull r)}

abbrev Fits (q : X.supportedMap u c) (m : Y.supportedMap (pulls r u) (c.pull r)) :=
  q.CommSquare m (f.inputs u) (f.app c)

lemma ff_iff (fit : f.Fits q m) : QuasiFullyFaithful q.map ↔ QuasiFullyFaithful m.map :=
  qff_invariant.supportedMap_sq fit (fun _ => f.dk _) (f.dk c)

lemma onLabels (n : Operation u c) (x : ∀ i, ObjectFamily (u i)) :
    (f.app c).obj (n.evaluate x) =
      (n.pull r).evaluate (fun i => (f.inputs u i).obj (x i)) := by
  simp_rw [BaseChangeMap.inputs, f.obj]
  rfl

lemma through (n : Operation u c) (x : ∀ i, ObjectFamily (u i)) {i} (p : i ∈ n.used) :
    X.mirror (n.partialApply x p) ≫ (f.app c).cohomology =
      (f.inputs u i).cohomology ≫
        Y.mirror ((n.pull r).partialApply (fun j => (f.inputs u j).obj (x j)) p) := by
  simp_rw [BaseChangeMap.inputs, f.obj, f.mirror_sq, Operation.partialApply_pull]

variable (v : ArrayAction)

include v

/-- The H-square always commutes. -/
lemma realizes_mat (s : DiskEnhancement.Realizes X n q) (t : DiskEnhancement.Realizes Y
      (n.pull r) m)
    {g : Set I} (l : q.support = g) (k : m.support = g) :
    ((q.post (f.app c)).atSupport l).cohomology =
      ((m.precompFamily (f.inputs u)).atSupport k).cohomology := by
  refine SupportedMap.cohomology_at_eq (fun i => v.available _) _ _ ?_ ?_
  · intro x
    rw [SupportedMap.post_evalLabels, SupportedMap.precompFamily_evalLabels, s.onLabels, t.onLabels]
    exact f.onLabels n x
  · intro x i p _
    have a : i ∈ n.used := s.inputSupport ▸ (show i ∈ q.support from p)
    rw [SupportedMap.post_specialize, SupportedMap.precompFamily_specialize, comp_cohomology,
        comp_cohomology, s.partialMap x i a, t.partialMap _ i a]
    exact f.through ..

lemma back (t : DiskEnhancement.Realizes Y (n.pull r) m) :
    ∃ q, DiskEnhancement.Realizes X n q ∧ f.Fits q m := by
  obtain ⟨q, h, e⟩ := SupportedMap.qff_lift (m.precompFamily (f.inputs u)) (f.dk c).qff
    (fun _ => v.available _) n.evaluate
    (fun _ _ k => congrArg n.operationFamily.evaluate (funext fun i : n.used => k i
      (show i.val ∈ m.support from t.inputSupport.symm ▸ i.prop)))
    (fun x => (m.precompFamily_evalLabels (f.inputs u) objectLabels x).trans
      ((t.onLabels _).trans (f.onLabels n x).symm))
  have fit : q.CommSquare m (f.inputs u) (f.app c) := h
  refine ⟨q, ⟨fit.support.trans t.inputSupport, e, ?_⟩, fit⟩
  intro x i p
  apply ((cohomology_qff_iff _).mpr (f.dk c).qff).cancel
  · intro z
    rw [X.mirror_obj]
    exact Realizes.partialMap_obj e x (by rw [fit.support, t.inputSupport]; exact p) p z
  rw [← comp_cohomology, fit.specialize, comp_cohomology, t.partialMap _ i p, f.through]

/-- Lift forwards given input splits. -/
lemma fore (s : DiskEnhancement.Realizes X n q)
    (split : ∀ i, Function.Surjective (f.inputs u i).obj) :
    ∃ m, DiskEnhancement.Realizes Y (n.pull r) m ∧ f.Fits q m := by
  have right (i : I) : ∃ k, k ≫ f.inputs u i = 𝟙 _ := by
    choose z h using split i
    obtain ⟨k, -, l⟩ := (f.dk (u i)).qff.lift_exists (𝟙 _) z (fun x => (h x).symm)
    exact ⟨k, l⟩
  choose k h using right
  have ht (x : ∀ i, ObjectFamily (pulls r u i)) :
      (fun i => (f.inputs u i).obj ((k i).obj (x i))) = x :=
    funext fun i => congrArg (fun g => g.obj (x i)) (h i)
  let m := (q.post (f.app c)).precompFamily k
  have t : DiskEnhancement.Realizes Y (n.pull r) m := by
    refine ⟨s.inputSupport, ?_, ?_⟩
    · intro x
      unfold m
      rw [SupportedMap.precompFamily_evalLabels, SupportedMap.post_evalLabels, s.onLabels]
      change (f.app _).obj (n.evaluate (fun i => (k i).obj (x i))) = _
      rw [f.onLabels, ht]
    intro x i p
    unfold m
    rw [SupportedMap.precompFamily_specialize, SupportedMap.post_specialize, comp_cohomology,
        comp_cohomology, s.partialMap _ i p,
      f.through, ht, ← assoc, ← comp_cohomology, h, id_cohomology, id_comp]
  refine ⟨m, t, SupportedMap.raise_split (f.inputs u) (q.post (f.app c))
    (fun _ => f.dk _) k h ?_⟩
  have d := f.realizes_mat v s t rfl rfl
  rw [SupportedMap.atSupport_rfl, SupportedMap.atSupport_rfl] at d
  exact d

end BaseChangeMap

end

end OAI.Geometry.Skein.DiskEnhancement
