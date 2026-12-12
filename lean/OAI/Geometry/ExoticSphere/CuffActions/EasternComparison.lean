import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.Adjunctions
import OAI.Geometry.ExoticSphere.CuffActions.ChargeBlocks
import OAI.Geometry.ExoticSphere.CuffActions.EasternBound
import OAI.Geometry.LittleDisks.Strips
import OAI.Geometry.Skein.Collar.GuidedPaths
import OAI.Geometry.Skein.Collar.PhaseChange
import OAI.Geometry.Skein.Cylinder.BinaryInputs

/-!
The identity on the interiors identifies the eastern piece with the page model and respects the cuff
actions.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts Skein.SeamAction
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {n : ℕ}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
  {k : AnnularModelAt R b models .bare} {l : AnnularModelAt R b models .lifted}
  {L : PageSummands H R n}

variable (T : ThreeEnds n) (h : PhaseMode)

abbrev identifyPage :
    DisjointPlacements (fun _ : Unit => T.eastPage.chamber) (Pages.PlanarCurves.slab n) :=
  .single (.refl _)

abbrev inPageInclusion (P : F.action.OperadLaws) :=
  P.one (.empty h T.eastPage.chamber) (.empty h (Pages.PlanarCurves.slab n)) ((identifyPage T).op h)

lemma pageInclusion_eq :
    pageInclusion (P := P) T h = inPageInclusion T h P := by
  unfold inPageInclusion identifyPage
  rw [DisjointPlacements.single_op R.emptyBoundaryOps]

lemma pageInclusion_ff (full : P.Full) :
    (pageInclusion (P := P) T h).underlying.FullyFaithful := by
  rw [pageInclusion_eq]
  exact full.ff_one _ _ _ (fun y => ⟨y, rfl⟩)

private lemma singleton : Skein.PhasedTangle.InputPartition (fun (_ : Unit) (u : Unit) => u) :=
  ⟨by rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ _; rfl, fun _ => ⟨⟨(), ()⟩, rfl⟩⟩

abbrev pageCategory (H : Morita.PerfectHulls) (R : PhasedCategories) (h : PhaseMode) (n : ℕ) :=
  (H.hull (R.C (nil h (Pages.PlanarCurves.slab n)))).category

abbrev pageModel (T : ThreeEnds n) (H : Morita.PerfectHulls) (R : PhasedCategories)
    (h : PhaseMode) :=
  (H.hull (R.C (nil h T.eastPage.chamber))).category

lemma pageInclusion_ess (P : F.action.OperadLaws) (y : CuffActions.pageCategory H R h n) :
    ∃ x, (CuffActions.pageCategory H R h n).Isomorphic ((pageInclusion (P := P) T h).obj x) y := by
  rw [pageInclusion_eq]
  let w : DisjointPlacements (fun _ : Unit => Pages.PlanarCurves.slab n) T.eastPage.chamber :=
    .single (.refl _)
  let z := (identifyPage T).subst singleton (fun _ => w)
  have e : (z.e ()).f = id := by
    change (((identifyPage T).subst singleton (fun _ => w)).e ((fun (_ : Unit) (u : Unit) => u) ()
          ())).f = id
    rw [DisjointPlacements.e_subst _ singleton (fun _ => w) () ()]
    rfl
  exact ⟨w.on F.action h (fun _ => y),
    ((identifyPage T).on_subst (h := h) singleton (fun _ => w) P (fun _ => y)).symm.trans
      (DisjointPlacements.on_unit (h := h) P () z e (fun _ => y))⟩

abbrev erasePageModel (F : Skein.TangleOperad.PerfectAction H R) :
    pageModel T H R .lifted ⥤ₕ pageModel T H R .bare :=
  F.action.forgetPhase (.empty .lifted T.eastPage.chamber)

def pageInclusion_erase (P : F.action.OperadLaws) :
    CohomologyNatIso ((PageResolution.forgetPhase F n).after (pageInclusion (P := P) T .lifted))
      ((pageInclusion (P := P) T .bare).after (erasePageModel T F)) := by
  rw [pageInclusion_eq, pageInclusion_eq]
  unfold inPageInclusion
  rw [← (identifyPage T).forget_op (h := .lifted)]
  exact P.erase_one _ _ _

private lemma via {S T U V : Morita.BundledCategory} (a : S ⥤ₕ U) (b : U ⥤ₕ V) (f : S ⥤ₕ T)
    (g : T ⥤ₕ V)
    (e : CohomologyNatIso (b.after a) (g.after f))
    (ha : a.underlying.FullyFaithful) (hb : b.underlying.FullyFaithful)
      (hg : g.underlying.FullyFaithful) : f.underlying.FullyFaithful := by
  intro x y
  have h : Function.Bijective ((g.after f).mapCohomology (x := x) (y := y)) :=
    e.fullyFaithful (ha.compose hb) _ _
  rw [funext (g.after_h _)] at h
  exact (Function.Bijective.of_comp_iff' (hg _ _) _).mp h

lemma erase_pageModel_ff (D : CuffModel F P l k L) :
    (erasePageModel T F).underlying.FullyFaithful :=
  via _ _ (erasePageModel T F) _ (pageInclusion_erase T P)
    (pageInclusion_ff T .lifted D.full) D.aligned.ff (pageInclusion_ff T .bare D.full)

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts Skein.SeamAction
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Skein.Collar
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence OAI.CategoryTheory.DG

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {n : ℕ}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
  {k : AnnularModelAt R b models .bare} {l : AnnularModelAt R b models .lifted}
  {L : PageSummands H R n}

variable {D : ∀ h, SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (T : ThreeEnds n)
  (e : HullComparison D F P)
  (Z : LiftedAction (D .lifted)) (V : LiftedAction (D .bare))
  {U : BoundaryPiece threeAnnuli}
  (S : Cutting U T.eastPage)

abbrev phasedDiagram := (S.cutAction .lifted).rename

abbrev bareDiagram := (phasedDiagram T S).follow (forget .lifted)

abbrev eastLit := e.inEast Z (phasedDiagram T S) () emptyCuffLabel

abbrev phasedCuffMap := e.inIntervalColor Z (phasedDiagram T S) emptyCuffLabel emptyCuffLabel

abbrev bareComposition := V.contextAction.composition (bareDiagram T S)

abbrev bareSewing := V.contextAction.leftAction (bareDiagram T S) ()

abbrev bareCuffMap := e.inIntervalColor V (bareDiagram T S) emptyCuffLabel emptyCuffLabel

abbrev east := e.inEast V (bareDiagram T S) () emptyCuffLabel

abbrev barePageMap : (bareSewing T V S).module emptyCuffLabel ⥤ₕ unphasedPageCategory H R n :=
  (pageInclusion (P := P) T .bare).after (east T e V S)

structure EquivalenceOnCohomology {X Y : Morita.BundledCategory} (f : X ⥤ₕ Y) : Prop where
  ff : f.underlying.FullyFaithful
  essentiallySurjective (y) : ∃ x, Y.Isomorphic (f.obj x) y

lemma EquivalenceOnCohomology.after {X Y Z : Morita.BundledCategory} {f : X ⥤ₕ Y} {g : Y ⥤ₕ Z}
    (hg : EquivalenceOnCohomology g) (hf : EquivalenceOnCohomology f) :
    EquivalenceOnCohomology (g.after f) where
  ff := hf.ff.compose hg.ff
  essentiallySurjective z :=
    let ⟨y, h⟩ := hg.essentiallySurjective z
    let ⟨x, i⟩ := hf.essentiallySurjective y
    ⟨x, (i.map g).trans h⟩

private lemma equivalence_pageInclusion (h) (full : P.Full) :
    EquivalenceOnCohomology (pageInclusion (P := P) T h) :=
  ⟨pageInclusion_ff T _ full, pageInclusion_ess T _ P⟩

private lemma equivalence_cipher {h} (z : LiftedAction (D h)) {a : BoundaryColor h}
    (A : Relabeling (z.categories (atom a))) : EquivalenceOnCohomology (e.toHull z A) :=
  ⟨e.toHull_ff z A, e.toHull_ess z A⟩

lemma equivalence_bareCuffMap : EquivalenceOnCohomology (bareCuffMap T e V S) :=
  equivalence_cipher e V _

lemma equivalence_barePageMap (full : P.Full) : EquivalenceOnCohomology (barePageMap T e V S) :=
  (equivalence_pageInclusion T .bare full).after (equivalence_cipher e V _)

lemma equivalence_phasedCuffMap : EquivalenceOnCohomology (phasedCuffMap T e Z S) :=
  equivalence_cipher e Z _

lemma equivalence_phasedPageMap (full : P.Full) : EquivalenceOnCohomology (phasedPageMap T e Z S) :=
  (equivalence_pageInclusion T .lifted full).after (equivalence_cipher e Z _)

open _root_.CategoryTheory in
lemma phaseComparison {u : D .lifted ⟶ onPullback (forget .lifted) (D .bare)}
    (p : CuffModel F P l k L) (dim : e.Dim u)
    (broad : OperadicCorrespondence.PreservesCuts (D .bare)) :
    ∃ c, PhaseComparison F (bareCuffMap T e V S) (barePageMap T e V S)
      (phasedCuffMap T e Z S) (phasedPageMap T e Z S) c := by
  obtain ⟨c, a, g⟩ :=
    dim.crossing Z V (phasedDiagram T S) emptyCuffLabel () p.forgetPhase_fullyFaithful
      (erase_pageModel_ff T p) broad
  have ca := equivalence_phasedCuffMap T e Z S
  have ce := equivalence_phasedPageMap T e Z S p.full
  refine ⟨c, ca.ff, ce.ff, ca.essentiallySurjective, ce.essentiallySurjective,
      fun s => (a _ _).mp ⟨s⟩, ?_⟩
  intro x y s
  have h : (pageModel T H R .bare).Isomorphic
      ((erasePageModel T F).obj ((eastLit T e Z S).obj x)) ((east T e V S).obj y) :=
    (g _ _).mp ⟨s⟩
  exact ((pageInclusion_erase T P).isomorphic ((eastLit T e Z S).obj x)).trans
    (h.map (pageInclusion (P := P) T .bare))

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts Skein.SeamAction
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Skein.Collar
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence OAI.CategoryTheory.DG

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {n : ℕ}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}

private lemma inducedFunctorTwo_eq {h} (z : Bool → PhasedSite h) (k : PhasedSite h)
    (t : BinaryOp (z false) (z true) k) :
    P.inducedFunctorTwo t = P.two (fun i => Skein.TangleOperad.Color.ofBoundary (z i))
      (Skein.TangleOperad.Color.ofBoundary k) (Skein.Cylinder.twoAt z t) := by
  obtain ⟨_, _, rfl⟩ := Skein.Cylinder.pairAt_ex z
  rfl

section twin
variable {h : PhaseMode} {D : Bool → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}

structure RealizesBinary (t : BinaryOp (nil h (D false)) (nil h (D true)) (nil h N))
    (v : DisjointPlacements D N) : Prop where
  left : t.underlying.l = v.e false
  right : t.underlying.r = v.e true
  preservesVacuum : t.obj emptyTangle emptyTangle = emptyTangle

lemma RealizesBinary.bi (t : BinaryOp (nil h (D false)) (nil h (D true)) (nil h N))
    (v : DisjointPlacements D N) (d : RealizesBinary t v) :
    P.inducedFunctorTwo t = v.bi P h := by
  let z := fun i => nil h (D i)
  have k : v.op h = Skein.Cylinder.twoAt z t :=
    v.op_eq _ (by
      rintro (_|_)
      · exact congrArg _ d.left.symm
      · exact congrArg _ d.right.symm) (congrArg Skein.PhasedTangle.decoratedTangle d.preservesVacuum)
  rw [inducedFunctorTwo_eq z (nil h N) t, ← k]

end twin

open Skein.PhasedTangle (both)

abbrev CuffActionPlacement (T : ThreeEnds n) :=
  DisjointPlacements (both cuffCylinder T.eastPage.chamber) T.eastPage.chamber

def opened (T : ThreeEnds n) (v : CuffActionPlacement T) : PageActionPlacement n where
  e := both (v.e false) (v.e true)
  disjointImages := by
    rintro (_|_) (_|_) ne <;> exact v.apart ne

lemma opened_fellow (T : ThreeEnds n) (v : CuffActionPlacement T)
    (y : pageModel T H R .bare) :
    Nonempty (CohomologyNatIso
      ((pageInclusion (P := P) T .bare).after ((v.bi P .bare).left y))
      (((opened T v).bi P .bare).left ((pageInclusion (P:=P) T .bare).obj y))) := by
  rw [pageInclusion_eq]
  exact ⟨acrossLeft (h := .bare) (Q := cuffCylinder) (M := T.eastPage.chamber)
      (N := Pages.PlanarCurves.slab n)
    P v (opened T v) (Isotopic.refl _) (.refl _) (.refl _)
    (DisjointPlacements.ext (by rintro (_|_) <;> rfl)) y⟩

section slot

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

variable {S T U V X Y : Morita.BundledCategory}

private def restrictIso_rightArg (f : S ⥤ₕ V) (g : T ⥤ₕ X) (k : U ⥤ₕ Y)
    (a : Binary S T U) (b : Bifunctor V X Y)
    (e : CohomologyNatIso (k.after a.op) (b.after (f.tensor g))) (z : T) :
    CohomologyNatIso (k.after (a.right z)) ((b.left (g.obj z)).after f) where
  app x := e.app (x, z)
  naturality u := by
    have h := e.square₂ u (T.one z)
    rw [QuasiFunctor.after_mapCohomology₂, QuasiFunctor.plug_mapCohomology₂, g.h_one] at h
    rw [QuasiFunctor.after_h, QuasiFunctor.after_h, a.right_h, b.left_h]
    exact h

private def associate (a : S ⥤ₕ T) (b : T ⥤ₕ U) (c : U ⥤ₕ V) :
    CohomologyNatIso ((c.after b).after a) (c.after (b.after a)) where
  app _ := .refl _ _
  naturality _ := by
    rw [QuasiFunctor.after_h, QuasiFunctor.after_h, QuasiFunctor.after_h, QuasiFunctor.after_h]
    exact .refl _

private def composeNatIso (a : S ⥤ₕ T) (b : T ⥤ₕ U) (c : U ⥤ₕ V)
    (f : S ⥤ₕ X) (g : X ⥤ₕ U) (p : X ⥤ₕ V)
    (r : CohomologyNatIso (b.after a) (g.after f)) (s : CohomologyNatIso (c.after g) p) :
    CohomologyNatIso ((c.after b).after a) (p.after f) :=
  (associate a b c).trans <| (r.post c).trans <|
    (associate f g c).symm.trans (s.pre f)

end slot

variable {D : ∀ h, SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (T : ThreeEnds n) (e : HullComparison D F P)
    (V : LiftedAction (D .bare))
    {U : BoundaryPiece threeAnnuli}
    (S : Cutting U T.eastPage)

abbrev bareCuffContext :=
  ((S.cutAction .lifted).markedBoundary (.arrow emptyCuffLabel emptyCuffLabel)).forget

abbrev barePageContext := ((S.cutAction .lifted).markedBoundary (.east () emptyCuffLabel)).forget

abbrev point : (S.cutFamily.splitDiagram .lifted).Node := emptyCuffLabel

abbrev unit_mark := (bareDiagram T S).functor.map (SplitSeam.entry (point T S)).underlying

abbrev cuffCategory_mark :=
  (bareDiagram T S).functor.map (SplitSeam.composeArrows (point T S) emptyCuffLabel
      emptyCuffLabel).underlying

abbrev east_mark :=
  (bareDiagram T S).functor.map (SplitSeam.actEast () (point T S) emptyCuffLabel).underlying

lemma bareCuffMap_unit (x : ClosedExpression (bareCuffContext T S))
    (mark : unit_mark T S = termArrow x.erase) (z : x.wire = emptyTangle) :
    (cuffCategory H R .bare).Isomorphic ((bareCuffMap T e V S).obj
        ((bareComposition T V S).unit emptyCuffLabel))
      (vacuum H R .bare) := by
  have r := e.act_unit V (bareDiagram T S) (p := emptyCuffLabel) x mark
  rw [z] at r
  exact r

lemma bareCuffMap_compose (t : BinaryExpression (bareCuffContext T S) (bareCuffContext T S)
      (bareCuffContext T S))
    (mark : cuffCategory_mark T S = termArrow t.expression.erase)
    (dry : RealizesBinary (D := fun _ => cuffCylinder) t.two (join threeAnnuli .half)) (x y) :
    (cuffCategory H R .bare).Isomorphic ((bareCuffMap T e V S).obj
        ((bareComposition T V S).compose x y))
      (CuffActions.tensor F ((bareCuffMap T e V S).obj x) ((bareCuffMap T e V S).obj y)) := by
  have h :=
    QuasiFunctorClass.cohomologyNatIso (e.act_act V (bareDiagram T S) (p := emptyCuffLabel)
        (q := emptyCuffLabel) (u := emptyCuffLabel) t mark)
  rw [dry.bi] at h
  exact h.isomorphic (x, y)

lemma barePageMap_action (t : BinaryExpression (bareCuffContext T S) (barePageContext T S)
      (barePageContext T S))
    (mark : east_mark T S = termArrow t.expression.erase)
    (v : CuffActionPlacement T)
    (dry : RealizesBinary t.two v)
    (u) (laid : Laid T u (opened T v)) :
    ∃ v : PageActionPlacement n, Laid T u v ∧ ∀ z, Nonempty
      (CohomologyNatIso ((barePageMap T e V S).after ((bareSewing T V S).actLeft.right z))
        (((v.bi P .bare).left ((barePageMap T e V S).obj z)).after (bareCuffMap T e V S))) := by
  have h :=
    QuasiFunctorClass.cohomologyNatIso (e.act_east V (bareDiagram T S) (i := ())
        (p := emptyCuffLabel) (q := emptyCuffLabel) t mark)
  rw [dry.bi] at h
  refine ⟨_, laid, fun z => ⟨composeNatIso ((bareSewing T V S).actLeft.right z)
    (east T e V S) (pageInclusion (P := P) T .bare)
    (bareCuffMap T e V S) ((v.bi P .bare).left ((east T e V S).obj z)) _ ?_
    (opened_fellow (P := P) T v ((east T e V S).obj z)).some⟩⟩
  exact restrictIso_rightArg (bareCuffMap T e V S) (east T e V S) (east T e V S)
    (bareSewing T V S).actLeft (v.bi P .bare) h z

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts Skein.SeamAction
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Skein.Collar
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence OAI.CategoryTheory.DG

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps} {n : ℕ}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws}
  {k : AnnularModelAt R b models .bare} {l : AnnularModelAt R b models .lifted}
  {L : PageSummands H R n}

variable {D : ∀ h, SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (T : ThreeEnds n)
  (e : HullComparison D F P)
  (Z : LiftedAction (D .lifted)) (V : LiftedAction (D .bare))
  {U : BoundaryPiece threeAnnuli}
  (S : Cutting U T.eastPage)

abbrev markOfWire {a : BoundaryColor .bare} (x : ClosedExpression a) : NullaryOperation (atom a) :=
  ⟨_, termArrow_nil x.erase⟩

private lemma button_isomorphic (x : ClosedExpression (bareCuffContext T S)) :
    (cuffCategory H R .bare).Isomorphic
      ((bareCuffMap T e V S).obj (V.nullaryObj (bareDiagram T S) emptyCuffLabel (markOfWire x)))
        (F.action.objectOfBasedTangle x.wire) :=
  e.toHull_mark V _ _ x (V.nullaryObj_realizesBinary (bareDiagram T S) emptyCuffLabel
      (markOfWire x))

def LiftsReversal (B : SplitDiagram (TermContext (BoundaryColor .bare)) DGCat) : Prop :=
  ∃ r : CylinderOps, ∀ y : PhasedTangle (cuffBoundary .bare), ∃ x z : ClosedExpression
    (bareCuffContext T S),
    x.wire = y ∧ z.wire = dualLabel (Y := threeAnnuli) r y ∧
    AdjointPair B (seamUnit (bareDiagram T S) emptyCuffLabel)
      (compositionOp (bareDiagram T S) emptyCuffLabel)
      (markOfWire x) (markOfWire z)

structure ActionLifts : Prop where
  unit : ∃ x : ClosedExpression (bareCuffContext T S), unit_mark T S = termArrow x.erase ∧ x.wire = emptyTangle
  append : ∃ t : BinaryExpression (bareCuffContext T S) (bareCuffContext T S) (bareCuffContext T S),
    cuffCategory_mark T S = termArrow t.expression.erase ∧
    RealizesBinary (D := fun _ => cuffCylinder) t.two (join threeAnnuli .half)
  walk (u) : ∃ t : BinaryExpression (bareCuffContext T S) (barePageContext T S) (barePageContext T S),
    east_mark T S = termArrow t.expression.erase ∧
    ∃ v : CuffActionPlacement T, RealizesBinary t.two v ∧ Laid T u (opened T v)

lemma bareRealization (full : P.Full) (d : ActionLifts T S) (f : LiftsReversal T S (D .bare)) :
    BareRealization T F P (bareCuffMap T e V S) (barePageMap T e V S) where
  cuff_fullyFaithful := (equivalence_bareCuffMap T e V S).ff
  page_fullyFaithful := (equivalence_barePageMap T e V S full).ff
  cuff_essentiallySurjective := (equivalence_bareCuffMap T e V S).essentiallySurjective
  page_essentiallySurjective := (equivalence_barePageMap T e V S full).essentiallySurjective
  unit :=
    let ⟨x, h, z⟩ := d.unit
    bareCuffMap_unit T e V S x h z
  append :=
    let ⟨t, m, z⟩ := d.append
    bareCuffMap_compose T e V S t m z
  walk u :=
    let ⟨t, m, v, r, l⟩ := d.walk u
    barePageMap_action T e V S t m v r u l
  curl := by
    obtain ⟨r, h⟩ := f
    refine ⟨r, fun y => ?_⟩
    obtain ⟨x, z, rfl, u, k⟩ := h y
    exact ⟨_, _, button_isomorphic T e V S x,
      u ▸ button_isomorphic T e V S z, V.nullaryOperation_duality (bareDiagram T S) emptyCuffLabel _ _ k⟩

end CuffActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace CuffActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords Decomposition Pages.PlanarCurves PageResolution
  Annulus.BandDuality Annulus.SimpleObjects

open Manifold.Collars.InteriorCuts Skein.SeamAction
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Skein.Collar
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence OAI.CategoryTheory.DG

variable {n : ℕ} (T : ThreeEnds n) {U : BoundaryPiece threeAnnuli} (S : Cutting U T.eastPage)

section fog

variable {h : PhaseMode}

structure VacuumInput (a : BoundaryColor h) (x : PhasedTangle a.site) : Prop where
  flat : a.Flat
  unphased : a.boundaryData.sideLabels false = 0
  zero_label : (Skein.PhasedTangle.basedTangleEquiv _ x).field = 0

variable {a b c : BoundaryColor h} {x : PhasedTangle a.site} {y : PhasedTangle b.site}
  {z : PhasedTangle c.site}

lemma VacuumInput.emptyLabel (i : VacuumInput a x) (s : ClosedExpression a)
    (e : Expression.Vacuum (ι := Fin 0) s) : s.wire = x :=
  (congrArg ClosedExpression.wire (e.unique (ClosedExpression.vacuum_vac a i.flat))).trans
    (ClosedExpression.wire_vac_zero _ i.flat i.unphased _ i.zero_label)

abbrev PairTap (a b c : BoundaryColor h) :=
  Placement ctx⟦a, b⟧.color c

abbrev binaryPlacement (t : PairTap a b c) (u : ∀ i, i ∈ t.used) :
    BinaryExpression a b c :=
  ⟨t.expression, t.used_expression.trans (Set.eq_univ_of_forall u)⟩

lemma preservesVacuum (t : PairTap a b c) (u : ∀ i, i ∈ t.used)
    (h : VacuumInput a x) (j : VacuumInput b y) (k : VacuumInput c z) :
    (binaryPlacement t u).two.obj x y = z := by
  rw [← h.emptyLabel _ (ClosedExpression.vacuum_vac _ h.flat),
    ← j.emptyLabel _ (ClosedExpression.vacuum_vac _ j.flat), ← BinaryExpression.act_wire]
  apply k.emptyLabel
  apply Expression.Vacuum.placement
  exact BinaryExpression.includePair (ClosedExpression.vacuum_vac ..)
    (ClosedExpression.vacuum_vac ..)

end fog

lemma vacuumInputA : VacuumInput (bareCuffContext T S) emptyTangle := ⟨rfl, rfl, rfl⟩

lemma vacuumInputE : VacuumInput (barePageContext T S) emptyTangle := ⟨rfl, rfl, rfl⟩

abbrev bareUnitMap : Placement ctx⟦⟧.color (bareCuffContext T S) :=
  (PhaseChange.forget.placement (unitPlacement emptyCuffLabel)).format

lemma white_mark :
    unit_mark T S = termArrow (bareUnitMap T S).erase :=
  PhaseChange.forget.nullary (phasedDiagram T S) (SplitSeam.entry (point T S)).underlying
    (unitPlacement emptyCuffLabel) ((S.cutAction .lifted).map_entry _)

lemma layout_unit :
    ∃ x : ClosedExpression (bareCuffContext T S), unit_mark T S = termArrow x.erase ∧ x.wire =
      emptyTangle :=
  ⟨(bareUnitMap T S).expression, white_mark T S, (vacuumInputA T S).emptyLabel _
    (Expression.Vacuum.placement_empty (ι := Fin 0) (bareUnitMap T S))⟩

variable (u : Skein.SeamGrammar.VerticalStack.Pair)

abbrev bareStack : PairTap (bareCuffContext T S) (bareCuffContext T S) (bareCuffContext T S) :=
  (PhaseChange.forget.placement (stackPlacement emptyCuffLabel emptyCuffLabel emptyCuffLabel
        u)).format

lemma bareStack_mark :
    cuffCategory_mark T S = termArrow (bareStack T S u).erase :=
  PhaseChange.forget.binary (phasedDiagram T S) (SplitSeam.composeArrows
      (point T S) emptyCuffLabel emptyCuffLabel).underlying
    (stackPlacement emptyCuffLabel emptyCuffLabel emptyCuffLabel u)
      ((S.cutAction .lifted).map_enterA _ _ _ u)

lemma bareStack_mem (i) : i ∈ (bareStack T S u).used :=
  stackPlacement_mem emptyCuffLabel emptyCuffLabel emptyCuffLabel u i

lemma bareStack_l :
    ((bareStack T S u).leg (bareStack_mem T S u 0)).ambient.f =
      Prod.map id u.lowerProfile.bandMap :=
  stackPlacement_l emptyCuffLabel emptyCuffLabel emptyCuffLabel u

lemma bareStack_r :
    ((bareStack T S u).leg (bareStack_mem T S u 1)).ambient.f =
      Prod.map id u.upperProfile.bandMap :=
  stackPlacement_r emptyCuffLabel emptyCuffLabel emptyCuffLabel u

abbrev halfStrips : Skein.SeamGrammar.VerticalStack.Pair :=
  ⟨Skein.CylinderReparam.OrderedPair.half.l.strip, Skein.CylinderReparam.OrderedPair.half.r.strip,
      Skein.CylinderReparam.OrderedPair.half.le⟩

private lemma ext_p {m : ℕ} {A B : Manifold.Collars.OrientedManifold m}
    {a b : Manifold.Collars.OrientedEmbedding A B}
    (e : a.f = b.f) : a = b := by cases a; cases b; cases e; rfl

lemma layout_append :
    ∃ t : BinaryExpression (bareCuffContext T S) (bareCuffContext T S) (bareCuffContext T S),
    cuffCategory_mark T S = termArrow t.expression.erase ∧
    RealizesBinary (D := fun _ => cuffCylinder) t.two (join threeAnnuli .half) := by
  let p := bareStack T S halfStrips
  let u := bareStack_mem T S halfStrips
  let f := binaryPlacement p u
  refine ⟨f, bareStack_mark .., ?_, ?_,
    preservesVacuum p u (vacuumInputA ..) (vacuumInputA ..) (vacuumInputA ..)⟩
  · exact (f.two_l _ (p.has (u 0))).trans
      (ext_p (bareStack_l T S halfStrips))
  · exact (f.two_r _ (p.has (u 1))).trans
      (ext_p (bareStack_r T S halfStrips))

private lemma walk_laid (s : Skein.SeamGrammar.SideAttachment true)
    (p : PairTap (bareCuffContext T S) (barePageContext T S) (barePageContext T S))
      (u : ∀ i, i ∈ p.used)
    (h : AttachmentLaws T.eastPage s (p.leg (u 0)).ambient (p.leg (u 1)).ambient) :
    ∃ v : CuffActionPlacement T, RealizesBinary (binaryPlacement p u).two v ∧
      Laid T s (opened T v) := by
  let t := binaryPlacement p u
  refine ⟨DisjointPlacements.binary _ ⟨t.two.leftEmbedding, t.two.rightEmbedding,
        t.two.underlying.disjointRanges⟩,
    ⟨rfl, rfl, preservesVacuum p u (vacuumInputA ..) (vacuumInputE ..) (vacuumInputE ..)⟩, ?_⟩
  change AttachmentLaws T.eastPage s t.two.leftEmbedding t.two.rightEmbedding
  rw [t.two_l _ (p.has (u 0)), t.two_r _ (p.has (u 1))]
  exact h

variable (s : Skein.SeamGrammar.SideAttachment true)

private abbrev eraseBinary {a b c : BoundaryColor .lifted} (p : PairTap a b c) :
    PairTap a.forget b.forget c.forget :=
  (PhaseChange.forget.placement p).format

private lemma swan {Y : Manifold.Collars.OrientedManifold 2} {d : SplitSeam}
    (R : CutAction .lifted Y d)
    (p q : d.Node) (i : d.East) :
    (R.rename.follow (forget .lifted)).functor.map (SplitSeam.actEast i p q).underlying =
      termArrow (eraseBinary ((R.east i).rightInsertion (R.eye p) (R.eye q) s)).erase :=
  PhaseChange.forget.binary R.rename (SplitSeam.actEast i p q).underlying
    ((R.east i).rightInsertion (R.eye p) (R.eye q) s) (R.map_enterE p q i s)

private abbrev barePageAction :
    PairTap (bareCuffContext T S) (barePageContext T S) (barePageContext T S) :=
  eraseBinary (T.eastPage.rightInsertion emptyCuffLabel emptyCuffLabel s)

private lemma barePageAction_mark :
    east_mark T S = termArrow (barePageAction T S s).erase :=
  swan s (S.cutAction .lifted) (point T S) emptyCuffLabel ()

lemma layout_walk (s : Skein.SeamGrammar.SideAttachment true) :
    ∃ t : BinaryExpression (bareCuffContext T S) (barePageContext T S) (barePageContext T S),
    east_mark T S = termArrow t.expression.erase ∧
    ∃ v : CuffActionPlacement T, RealizesBinary t.two v ∧ Laid T s (opened T v) := by
  let h := T.eastPage.eastAttaches emptyCuffLabel emptyCuffLabel s
  have u : ∀ i, i ∈ (barePageAction T S s).used := h.mem
  exact ⟨binaryPlacement (barePageAction T S s) u, barePageAction_mark ..,
      walk_laid T S s (barePageAction T S s) u h.legs⟩

lemma actionLifts : ActionLifts T S :=
  ⟨layout_unit .., layout_append .., layout_walk T S⟩

end CuffActions

end

end OAI.Geometry.ExoticSphere
