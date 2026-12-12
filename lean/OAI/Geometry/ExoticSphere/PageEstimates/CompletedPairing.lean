import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.SeamComparison
import OAI.Geometry.ExoticSphere.PageEstimates.ChamberCompression
import OAI.Geometry.Skein.Collar.HullComparison
import OAI.Geometry.Skein.CutFamilies
import OAI.Geometry.Skein.SeamGrammar.Stacking

/-!
The induced pairing on full subcategories realizes the two page actions and transfers the cofiber
estimate.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace PageEstimates
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.Morita.Pointed OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG Function
open scoped OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctorClass

section
open OAI.CategoryTheory.DG.MarkedDG
variable {S T U : Morita.BundledCategory}

lemma lift_quasiFunctor (d : T ⥤ₕ U) (ff : d.underlying.FullyFaithful)
    (t : S ⥤ₕ U) (p : S → T)
    (c : ∀ i, U.Iso (t.obj i) (d.obj (p i))) :
    ∃ l : Morita.QuasiFunctor S.underlying T.underlying p, Comparison t.underlying.markedMap
      (l.compose d.underlying).markedMap
      (fun i => ArrowUnit.ofIso (c i)) := by
  have e : QuasiFullyFaithful d.underlying.markedMap := ff
  let a := e.lift (relabel t.underlying _ c).markedMap p (fun _ => rfl)
  have ba := (MarkedDG.marked_comp a.rep d.underlying)
  rw [rep_marked, e.lift_comp] at ba
  have v := comparison_relabel t.underlying _ c
  rw [← ba] at v
  exact ⟨a.rep, v⟩

lemma lift_fullyFaithful (d : T ⥤ₕ U) (ff : d.underlying.FullyFaithful)
    (t : S ⥤ₕ U) (tu : t.underlying.FullyFaithful) (p : S → T)
    (c : ∀ i, U.Iso (t.obj i) (d.obj (p i))) :
    ∃ l : Morita.QuasiFunctor S.underlying T.underlying p, l.FullyFaithful ∧
      (QuasiFunctor.mk p l).quasiFunctorClass ≫ᵀ d.quasiFunctorClass = t.quasiFunctorClass ∧
      ∀ {i j : S} (g : S.cohomology i j),
        Morita.CohomologyIso.Square (c i) (c j) (t.mapCohomology g)
          (d.mapCohomology (l.mapCohomology g)) := by
  obtain ⟨l, v⟩ := lift_quasiFunctor d ff t p c
  have fb : (l.compose d.underlying).FullyFaithful :=
    (qff_marked _).mp (v.qff ((qff_marked _).mpr tu))

  refine ⟨l, ?_, ?_, ?_⟩
  · intro i j
    apply (Bijective.of_comp_iff' (ff _ _) _).mp
    erw [comp_def, ← funext (l.compose_h d.underlying)]
    exact fb i j
  · unfold QuasiFunctor.quasiFunctorClass
    rw [← QuasiFunctorClass.marked_comp, ← MarkedDG.marked_comp]
    exact (QuasiFunctorClass.marked_eq.mpr ⟨_, v⟩).symm
  · obtain ⟨q, e, ⟨k⟩⟩ := comparison_marked.mp v
    have s : q = c := funext fun i => ArrowUnit.ofIso_inj (e i)
    rw [s] at k
    intro i j g
    change Morita.CohomologyIso.Square _ _ _ (d.underlying.mapCohomology (l.mapCohomology g))
    rw [← l.compose_h]
    exact (k.nat g).symm

lemma lift_generates (d : T ⥤ₕ U) (ff : d.underlying.FullyFaithful)
    {K : Type} (t : K → U) (tu : U.Generates t)
    (p : K → T)
    (c : ∀ i, U.Isomorphic (t i) (d.obj (p i))) :
    T.Generates p := by
  rw [generates_iff]
  intro x
  apply (BuiltFrom.map_iff d ff).mp
  apply (tu.builtFrom (d.obj x)).bind
  rintro _ ⟨i, rfl⟩
  exact BuiltFrom.isomorphic (.of ⟨p i, ⟨i, rfl⟩, rfl⟩) (c i).symm

end

open Pages Skein.EnhancedSewing
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {a : Page H R} {b : DiagonalSplitting a}

abbrev pairOp (b : DiagonalSplitting a) :
    Bifunctor (sourceOpp a).category (sourceCategory a).category (pairedCategory b).category :=
  ⟨_, b.pair⟩

set_option genInjectivity false in

structure PairingRealization (b : DiagonalSplitting a) {W E Z : Morita.BundledCategory}
    (j : Bifunctor W E Z) where
  left : (sourceOpp a).category ⥤ₕ W
  right : (sourceCategory a).category ⥤ₕ E
  base : (pairedCategory b).category ⥤ₕ Z
  westFullyFaithful : left.underlying.FullyFaithful
  westGenerates : W.Generates left.obj
  eastFullyFaithful : right.underlying.FullyFaithful
  baseFullyFaithful : base.underlying.FullyFaithful
  square : (pairOp b).quasiFunctorClass ≫ᵀ base.quasiFunctorClass = left.quasiFunctorClass.prod right.quasiFunctorClass ≫ᵀ j.quasiFunctorClass

section
variable {S T U : PointedCategory}

private lemma just_functorClass
    (f g : S.category ⥤ₕ T.category)
    (hf : f.obj S.basepoint = T.basepoint) (hg : g.obj S.basepoint = T.basepoint)
    (h : PointedFunctor.of S T f.underlying hf = PointedFunctor.of S T g.underlying hg) :
    f.quasiFunctorClass = g.quasiFunctorClass := by
  apply QuasiFunctorClass.quasiFunctorClass_eq.mpr
  have raw (T : PointedCategory) (f : S.category ⥤ₕ T.category) (hf : f.obj S.basepoint =
        T.basepoint) :
      Nonempty (Morita.DerivedEquivalence f.underlying.bimodule (PointedFunctor.of S T f.underlying hf).kernel.rep.bimodule) := by
    obtain ⟨u, k⟩ := f
    change u S.basepoint = T.basepoint at hf
    induction hf using inductionOnBasepoint
    exact ⟨(KernelClass.eq_iff.mp (k.pointedAt S.basepoint).kernelClass.rep_eq).some.symm.map⟩

  obtain ⟨k⟩ := raw T f hf
  rw [h] at k
  exact ⟨k.trans (raw T g hg).some.symm⟩

private def toFunctorClass (v : PointedFunctor S T) : QuasiFunctorClass S.category T.category :=
  let p := v.exists_present
  (QuasiFunctor.mk p.choose p.choose_spec.choose).quasiFunctorClass

private lemma toFunctorClass_of {u} (f : Morita.QuasiFunctor S.A T.A u)
    (e : u S.basepoint = T.basepoint) :
    toFunctorClass (PointedFunctor.of S T f e) = (QuasiFunctor.mk u f).quasiFunctorClass := by
  let p := (PointedFunctor.of S T f e).exists_present
  obtain ⟨k, h⟩ := p.choose_spec.choose_spec
  exact just_functorClass (S := S) (T := T) _ _ k e h

private lemma toFunctorClass_run (f : S.category ⥤ₕ T.category) (e : f.obj S.basepoint =
      T.basepoint) :
    toFunctorClass (PointedFunctor.of S T f.underlying e) = f.quasiFunctorClass :=
      toFunctorClass_of ..

private lemma toFunctorClass_seq (v : PointedFunctor S T) (w : PointedFunctor T U) :
    toFunctorClass (v ≫ᵥ w) = toFunctorClass v ≫ᵀ toFunctorClass w := by
  obtain ⟨_, f, h, rfl⟩ := v.exists_present
  obtain ⟨_, g, k, rfl⟩ := w.exists_present
  simp only [← PointedFunctor.of_then, toFunctorClass_of]
  exact QuasiFunctorClass.after_quasiFunctorClass (.mk _ g) (.mk _ f)

private lemma toFunctorClass_box {V : PointedCategory} (v : PointedFunctor S T)
    (w : PointedFunctor U V) :
    toFunctorClass (v.tensor w) = (toFunctorClass v).prod (toFunctorClass w) := by
  obtain ⟨_, f, h, rfl⟩ := v.exists_present
  obtain ⟨_, g, k, rfl⟩ := w.exists_present
  simp only [← PointedFunctor.of_tensor, toFunctorClass_of]
  exact QuasiFunctorClass.tensor_quasiFunctorClass (.mk _ f) (.mk _ g)

private lemma toFunctorClass_pair : toFunctorClass (pairing b) = (pairOp b).quasiFunctorClass :=
  toFunctorClass_run (S := (sourceOpp a).tensor (sourceCategory a)) (T := pairedCategory b)
    (pairOp b) rfl

variable {e : a.Label → T}

lemma RealizesPairing.pairingRealization (joint : Bifunctor S.category T.category U.category)
    (vac : joint.obj (S.basepoint, T.basepoint) = U.basepoint)
    (h : RealizesPairing b (PointedFunctor.of (S.tensor T) U joint.underlying vac) e) :
    ∃ o : PairingRealization b joint, ∀ i, T.category.Isomorphic (o.right.obj i) (e i) := by
  obtain ⟨x, y, z, hx, hy, m, hz, sq⟩ := h
  obtain ⟨s, w, g, rfl⟩ := x.exists_present
  obtain ⟨t, f, h, rfl⟩ := y.exists_present
  obtain ⟨u, k, v, rfl⟩ := z.exists_present
  have mark := PointedFunctor.represents_of w g
  refine ⟨⟨⟨s, w⟩, ⟨t, f⟩, ⟨u, k⟩, (PointedFunctor.fullyFaithful_of ..).mp hx.fullyFaithful,
    (PointedFunctor.generates_of_represents _ _ mark).mp hx.generates,
    (PointedFunctor.fullyFaithful_of ..).mp hy.fullyFaithful, (PointedFunctor.fullyFaithful_of ..).mp hz, ?_⟩,
    fun i => (PointedFunctor.represents_of f h i).iso (m i)⟩
  have sq' := congrArg toFunctorClass sq
  rw [toFunctorClass_seq, toFunctorClass_seq, toFunctorClass_box, toFunctorClass_run
      (S := S.tensor T) (T := U) joint, toFunctorClass_pair, toFunctorClass_of, toFunctorClass_of,
      toFunctorClass_of] at sq'
  exact sq'

end

set_option genInjectivity false in

structure PairingComparison {W E Z U V S : Morita.BundledCategory} (j : Bifunctor W E Z)
    (i : Bifunctor U V S) where
  west : W ⥤ₕ U
  east : E ⥤ₕ V
  targetFunctor : Z ⥤ₕ S
  westFullyFaithful : west.underlying.FullyFaithful
  eastFullyFaithful : east.underlying.FullyFaithful
  targetFullyFaithful : targetFunctor.underlying.FullyFaithful
  commutes : j.quasiFunctorClass ≫ᵀ targetFunctor.quasiFunctorClass = west.quasiFunctorClass.prod east.quasiFunctorClass ≫ᵀ i.quasiFunctorClass

variable {W E Z U V S : Morita.BundledCategory} {j : Bifunctor W E Z} {i : Bifunctor U V S}

lemma afterFullyFaithful {f : U ⥤ₕ V} {g : V ⥤ₕ S}
    (u : f.underlying.FullyFaithful) (v : g.underlying.FullyFaithful) :
      (g.after f).underlying.FullyFaithful := by
  intro x y
  change Bijective ((g.after f).mapCohomology (x := x) (y := y))
  rw [funext (QuasiFunctor.after_h _ _)]
  exact (v _ _).comp (u x y)

def PairingComparison.realize (d : PairingComparison j i) (gen : U.Generates d.west.obj)
    (o : PairingRealization b j) : PairingRealization b i where
  left := d.west.after o.left
  right := d.east.after o.right
  base := d.targetFunctor.after o.base
  westFullyFaithful := afterFullyFaithful o.westFullyFaithful d.westFullyFaithful
  eastFullyFaithful := afterFullyFaithful o.eastFullyFaithful d.eastFullyFaithful
  baseFullyFaithful := afterFullyFaithful o.baseFullyFaithful d.targetFullyFaithful
  westGenerates := o.westGenerates.transOp d.west gen
  square := by
    rw [QuasiFunctorClass.after_quasiFunctorClass, QuasiFunctorClass.after_quasiFunctorClass,
        QuasiFunctorClass.after_quasiFunctorClass, ← QuasiFunctorClass.assoc,
      o.square, QuasiFunctorClass.assoc, d.commutes, ← QuasiFunctorClass.assoc, QuasiFunctorClass.prod_seq]

variable {g : a.CornerData}
variable (m : PairingRealization (diagonalSplitting g) i) (d : PairingComparison j i)

include m d in
lemma realizes_generatingPairing (l : (sourceOpp a).category ⥤ₕ W)
    (r : (sourceCategory a).category ⥤ₕ E)
    (ff : l.underlying.FullyFaithful) (gen : W.Generates l.obj)
    (t : CohomologyNatIso (m.base.after (pairOp (diagonalSplitting g)))
                (d.targetFunctor.after (j.after (l.tensor r)))) :
    Nonempty (GeneratingPairing g j.binary l.obj r.obj) := by
  obtain ⟨h, k, _, f⟩ :=
    lift_fullyFaithful d.targetFunctor d.targetFullyFaithful m.base m.baseFullyFaithful
    (spread j.binary l.obj r.obj) t.app
  refine ⟨⟨l.underlying, ff, gen, h, k, ?_⟩⟩
  intro x y z p
  apply (d.targetFullyFaithful _ _).injective
  refine (f (((pairOp (diagonalSplitting g)).mapCohomology₂ p
          ((sourceCategory a).category.one z)))).unique ?_
  have u := t.square₂ p ((sourceCategory a).category.one z)
  rw [QuasiFunctor.after_mapCohomology₂, QuasiFunctor.after_mapCohomology₂,
      QuasiFunctor.plug_mapCohomology₂, QuasiFunctor.h_one] at u
  exact u

lemma PairingComparison.pairing (w : a.Label → W) (e : a.Label → E)
    (l : ∀ x, U.Isomorphic (m.left.obj x) (d.west.obj (w x)))
    (r : ∀ x, V.Isomorphic (m.right.obj x) (d.east.obj (e x))) :
    Nonempty (GeneratingPairing g j.binary w e) := by
  obtain ⟨s, f, u, _⟩ :=
    lift_fullyFaithful d.west d.westFullyFaithful m.left m.westFullyFaithful w (fun x => (l x).some)
  obtain ⟨t, _, v, _⟩ :=
    lift_fullyFaithful d.east d.eastFullyFaithful m.right m.eastFullyFaithful e
      (fun x => (r x).some)

  exact realizes_generatingPairing m d (.mk w s) (.mk e t) f
    (lift_generates d.west d.westFullyFaithful _ m.westGenerates w l)
    (QuasiFunctorClass.cohomologyNatIso (by
      simp only [QuasiFunctorClass.after_quasiFunctorClass,
          QuasiFunctorClass.tensor_quasiFunctorClass, QuasiFunctorClass.assoc,
        m.square, d.commutes]
      rw [← QuasiFunctorClass.assoc, QuasiFunctorClass.prod_seq, u, v]))

end PageEstimates

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace PageEstimates
open OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
open Skein.EnhancedSewing Skein.Collar Skein.SeamGrammar Skein.SeamAction Pages
  OAI.CategoryTheory.BigradedDG.Morita.Pointed
open scoped OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctorClass

section
variable {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} (S : Cutting P Q)

abbrev boundarySlots := S.splitDiagram .lifted

abbrev boundaryRenaming := (S.cutAction .lifted).rename

abbrev basepoint : (boundarySlots S).Node := (0 : SurfacePoints .lifted Y)

abbrev seam : (boundarySlots S).canJoin () () := True.intro

abbrev insertJoint := SplitSeam.join (basepoint S) (seam S)

def RealizesJoint (c : Gluing) : Prop :=
  ∃ t : BinaryExpression (P.west 0) (Q.east 0) (S.wholeContext .lifted),
    (boundaryRenaming S).functor.map (insertJoint S).underlying = termArrow t.expression.erase ∧
    t.two = c.pair S.split 0

def RealizesCut (D : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat) : Prop :=
  LiftedAction.OnSeamLabels ((boundaryRenaming S).preservesSlots.toPreservesCuts.pullObj D) (seam S)
    (basepoint S)

end

section Hull

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
variable {h : PhaseMode}

abbrev completion (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) (R : PhasedCategories)
    (s : PhasedSite h) :=
  H.hull (R.C s)

abbrev edgePair (R : PhasedCategories) {s t u : PhasedSite h} (p : BinaryOp s t u) :
    Bifunctor (R.C s).bundled (R.C t).bundled (R.C u).bundled :=
  ⟨_, R.binaryOp p⟩

def completePairing (fit : F.Comparison P) {s t u : PhasedSite h} (p : BinaryOp s t u) :
    PairingComparison (edgePair R p) (P.inducedFunctorTwo p) where
  west := (completion H R _).inclusionFunctor
  east := (completion H R _).inclusionFunctor
  targetFunctor := (completion H R _).inclusionFunctor
  westFullyFaithful := (completion H R _).fullyFaithful
  eastFullyFaithful := (completion H R _).fullyFaithful
  targetFullyFaithful := (completion H R _).fullyFaithful
  commutes := by
    simp only [← QuasiFunctorClass.tensor_quasiFunctorClass,
        ← QuasiFunctorClass.after_quasiFunctorClass]
    exact (QuasiFunctorClass.quasiFunctorClass_eq.mpr ⟨fit.binaryAlongHull p⟩).symm

end Hull

section Keys
variable {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode} (T : CutFamily Y)

private lemma insertKey (k : (T.splitDiagram h).Key) :
    (T.cutAction h).rename.functor.map (SplitSeam.insertKey k).underlying =
      termArrow (T.slotLabel k).erase := by
  have a : (SplitSeam.insertKey k).underlying =
      termArrow (x := ctx⟦⟧) (c := k.slot) (((T.splitDiagram h).keyColors).key k ctx⟦⟧) :=
    ((termArrow_eq ..).mpr rfl).symm
  rw [a]
  exact (T.cutAction h).placementSystem.map_key (T.cutAction h).values k

private lemma insertKey_west (i : (T.splitDiagram h).West) (p : (T.splitDiagram h).Node)
    (t : ClosedExpression ((T.cutAction h).markedBoundary (.west i p))) :
    (T.cutAction h).rename.functor.map
      (SplitSeam.insertKey (.west (q := p) (i := i) t)).underlying = termArrow t.erase :=
  PageEstimates.insertKey T (.west (q := p) (i := i) t)

private lemma insertKey_east (j : (T.splitDiagram h).East) (p : (T.splitDiagram h).Node)
    (t : ClosedExpression ((T.cutAction h).markedBoundary (.east j p))) :
    (T.cutAction h).rename.functor.map
      (SplitSeam.insertKey (.east (p := p) (j := j) t)).underlying = termArrow t.erase :=
  PageEstimates.insertKey T (.east (p := p) (j := j) t)

end Keys

variable {D : ∀ h, SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R} {K : F.action.OperadLaws}
variable (e : HullComparison D F K)
section Chair

variable {h : PhaseMode} (Z : LiftedAction (D h))
variable {d : SplitSeam.{0}} {s : d.Slot → BoundaryColor h} (r : SubstitutionMap s)
variable (a : d.Slot) (J : Relabeling (Z.categories (atom (s a))))

lemma completion_isComplete {c : BoundaryColor h} (A : Relabeling (Z.categories (atom c)))
    (g : ((D h).obj ctx⟦c⟧).bundled.IsComplete) : A.category.IsComplete := by
  have dk : DGCat.DKEquivalence (HullComparison.entry Z A) := by
    refine ⟨HullComparison.fullyFaithful_entry Z A, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := HullComparison.onto_entry Z A y
    exact ⟨x, .refl _ _⟩
  exact dk.moritaComplete g

open _root_.CategoryTheory in
private lemma generate_of_terms
    (f : ClosedExpression (s a) → ((Contexts.nil (C := d.Slot)).env ⟶ (atom a).env))
    (hf : ∀ t, r.functor.map (f t).underlying = termArrow t.erase)
    (x : PhasedTangle (s a).site) :
    ∃ y : J.category,
      (completion H R _).category.Isomorphic ((e.toHull Z J).obj y)
        ((completion H R (s a).site).includeObj x) ∧
      ∃ t : ClosedExpression (s a), J.key y = Z.contextAction.nullaryAlong r (f t) := by

  obtain ⟨t, rfl⟩ := ClosedExpression.wire_surj (s a) x
  obtain ⟨y, g⟩ := J.key.surjective (Z.contextAction.nullaryAlong r (f t))
  refine ⟨y, e.toHull_mark Z J y t ?_, t, g⟩
  change (Z.inc (atom (s a))).obj (J.key y) = _
  rw [g]
  exact HullComparison.null_eval Z t (r.activeFunctor.map (f t)) (hf t)

end Chair

variable (Z : LiftedAction (D .lifted))
variable {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} (S : Cutting P Q)

abbrev cuffAction := Z.contextAction.rightAction (boundaryRenaming S) ()

abbrev boundarySlot : {j // (boundarySlots S).canJoin () j} := ⟨(), True.intro⟩

abbrev westFullSubcategory := (cuffAction Z S).module (basepoint S)

abbrev pageAction := Z.contextAction.leftAction (boundaryRenaming S) ()

abbrev eastFullSubcategory := (pageAction Z S).module (basepoint S)

abbrev pairingAction := (cuffAction Z S).pairModules (boundarySlot S) (p := basepoint S)

abbrev wBoundary (P : BoundaryPiece Y) := P.west (h := .lifted) 0

abbrev eBoundary (Q : BoundaryPiece Y) := Q.east (h := .lifted) 0

abbrev wComparison : westFullSubcategory Z S ⥤ₕ (completion H R (wBoundary P).site).category :=
  e.toHull Z (a := wBoundary P) (cuffAction Z S).relabeling

abbrev eComparison : eastFullSubcategory Z S ⥤ₕ (completion H R (eBoundary Q).site).category :=
  e.inEast Z (boundaryRenaming S) () (basepoint S)

private lemma exists_pairingComparison (c : Gluing) (h : RealizesJoint S c) :
    ∃ d : PairingComparison (pairingAction Z S).op (K.inducedFunctorTwo
        (c.pair S.split (h := .lifted) 0)),
      d.west = wComparison e Z S ∧ d.east = eComparison e Z S := by
  obtain ⟨t, u, g⟩ := h
  rw [← g]
  let J := Relabeling.identity (Z.categories (atom (S.wholeContext .lifted)))
  refine ⟨⟨wComparison e Z S, eComparison e Z S, e.toHull Z J,
    e.toHull_ff Z (a := wBoundary P) (cuffAction Z S).relabeling,
    e.toHull_ff Z (a := eBoundary Q) (pageAction Z S).relabeling, e.toHull_ff Z J,
    ?_⟩, rfl, rfl⟩
  have h := e.west_east Z (boundaryRenaming S) ()
    (fun j : {j // (boundarySlots S).canJoin () j} => j.1)
    (fun j => j.2) (boundarySlot S) (p := basepoint S) t u
  simp only [QuasiFunctorClass.after_quasiFunctorClass,
      QuasiFunctorClass.tensor_quasiFunctorClass] at h
  exact h

def RepresentsWestKey (x : westFullSubcategory Z S) : Prop :=
  ∃ t : ClosedExpression (wBoundary P),
    (cuffAction Z S).relabeling.key x =
      Z.contextAction.nullaryAlong (a := .west () (basepoint S)) (boundaryRenaming S)
        (SplitSeam.insertKey (.west (d := boundarySlots S) (i := ()) (q := basepoint S) t))

def RepresentsEastKey (y : eastFullSubcategory Z S) : Prop :=
  ∃ t : ClosedExpression (eBoundary Q),
    (pageAction Z S).relabeling.key y =
      Z.contextAction.nullaryAlong (a := .east () (basepoint S)) (boundaryRenaming S)
        (SplitSeam.insertKey (.east (d := boundarySlots S) (j := ()) (p := basepoint S) t))

lemma reserved_hasBubbleSpans [BarBaseChange] (cut : RealizesCut S (D .lifted))
    {x : westFullSubcategory Z S} {y : eastFullSubcategory Z S}
    (wx : RepresentsWestKey Z S x) (ey : RepresentsEastKey Z S y) :
    HasBubbleSpans (cuffAction Z S) (boundarySlot S) x y := by

  obtain ⟨u, g⟩ := wx
  obtain ⟨v, h⟩ := ey
  apply CompletedBC.hasBubbleSpans
  apply UncompletedBC.completedBC
  erw [g, h]
  exact Z.alive (boundaryRenaming S) (seam S) (p := basepoint S) cut u v

def MapsEast (x : PhasedTangle (eBoundary Q).site) (y : eastFullSubcategory Z S) : Prop :=
  (completion H R _).category.Isomorphic ((eComparison e Z S).obj y)
    ((completion H R (eBoundary Q).site).includeObj x)

lemma placeW (x : PhasedTangle (wBoundary P).site) :
    ∃ y : westFullSubcategory Z S,
      (completion H R _).category.Isomorphic ((wComparison e Z S).obj y)
        ((completion H R (wBoundary P).site).includeObj x)
        ∧ RepresentsWestKey Z S y :=
  generate_of_terms e Z (boundaryRenaming S) (.west () (basepoint S)) (cuffAction Z S).relabeling
    (fun t => SplitSeam.insertKey (.west (d := boundarySlots S) (i := ()) (q := basepoint S) t))
    (insertKey_west S.cutFamily () (basepoint S)) x

lemma placeE (x : PhasedTangle (eBoundary Q).site) :
    ∃ y : eastFullSubcategory Z S, MapsEast e Z S x y ∧ RepresentsEastKey Z S y :=
  generate_of_terms e Z (boundaryRenaming S) (.east () (basepoint S)) (pageAction Z S).relabeling
    (fun t => SplitSeam.insertKey (.east (d := boundarySlots S) (j := ()) (p := basepoint S) t))
    (insertKey_east S.cutFamily () (basepoint S)) x

variable {a : Page H R}

abbrev boundaryPairingFunctor (R : PhasedCategories) (c : Gluing) (S : Cutting P Q) :
    Bifunctor (westBoundary R P).category (eastBoundary R Q).category (spanCategory R S).category :=
  edgePair R (c.pair S.split (h := .lifted) 0)

private lemma exists_generatingPairing (fit : F.Comparison K)
    (b : a.CornerData) (c : Gluing) (h : RealizesJoint S c)
    (o : PairingRealization (diagonalSplitting b) (boundaryPairingFunctor R c S))
    (w : a.Label → westFullSubcategory Z S)
    (y : a.Label → eastFullSubcategory Z S)
    (l : ∀ i, (completion H R _).category.Isomorphic ((wComparison e Z S).obj (w i))
      ((completion H R (wBoundary P).site).includeObj (o.left.obj i)))
    (r : ∀ i, MapsEast e Z S (o.right.obj i) (y i)) :
    Nonempty (GeneratingPairing b (pairingAction Z S) w y) := by
  obtain ⟨d, g, k⟩ := exists_pairingComparison e Z S c h
  exact PairingComparison.pairing
    ((completePairing fit (c.pair S.split (h := .lifted) 0)).realize
      ((completion H R (wBoundary P).site).generates) o)
    d w y
    (fun i => by rw [g]; exact (l i).symm)
    (fun i => by rw [k]; exact Isomorphic.symm (r i))

theorem fullSubcategory_cofiberBound [BarBaseChange]
    (fit : F.Comparison K)
    (done : ∀ c : BoundaryColor .lifted, ((D .lifted).obj ctx⟦c⟧).bundled.IsComplete)
    (cut : RealizesCut S (D .lifted))
    (base : a.GeneratorLaws) (lines : a.category.PositiveGenerators a.simple)
    (b : a.CornerData) (c : Gluing) (h : RealizesJoint S c)
    (x : a.Label → eastBoundary R Q)
    (start : RealizesPairing (diagonalSplitting b) (pairingFunctor R c S) x)
    (east : ∀ y : a.Label → eastFullSubcategory Z S, (∀ i, MapsEast e Z S (x i) (y i)) →
        HasEastBlocks (pageAction Z S) (p := basepoint S) y a.empty) :
    b.diagonal.CofiberBound 0 := by
  obtain ⟨o, r⟩ := RealizesPairing.pairingRealization
    (S := westBoundary R P) (T := eastBoundary R Q) (U := spanCategory R S)
    (boundaryPairingFunctor R c S) (c.glue_empty S.split .lifted) start
  choose w l rwx using fun i => placeW e Z S (o.left.obj i)
  choose y m rey using fun i => placeE e Z S (o.right.obj i)
  obtain ⟨echo⟩ := exists_generatingPairing e Z S fit b c h o w y l m
  let A := (S.cutAction .lifted).markedBoundary (.arrow (basepoint S) (basepoint S))
  refine GeneratingPairing.diag_cofiberBound (cuffAction Z S) (boundarySlot S) base lines echo
    (completion_isComplete Z (c := A) (Z.contextAction.composition (boundaryRenaming S)).relabeling (done A))
    (east y (fun i => ?_))
    (fun i k => reserved_hasBubbleSpans Z S cut (rwx i) (rey k))
  exact Isomorphic.trans (m i) ((r i).map (completion H R (eBoundary Q).site).inclusionFunctor)

end PageEstimates

end

end OAI.Geometry.ExoticSphere
