import OAI.CategoryTheory.DG.EdgeCocones
import OAI.Geometry.Skein.CupTransport.GradingShift
import OAI.Geometry.Skein.MirrorComparison.ComparisonData

/-!
Transport of cup pairings agrees on the overlap of the two path diagrams. Restriction to the common
family recovers the diagonal comparison.
-/

namespace OAI.Geometry.Skein.CupTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.RepLift
  OAI.CategoryTheory.DG.CenteredDiagram
open EnhancedSewing PhasedTangle CupDescent ReflectedComposition Cylinder MirrorComparison

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

open OAI.CategoryTheory.DG.TotalRepOver SpatialAlgebra

/-! ## Little lemmas about flow -/

section
variable {D : ColorQuiver} {A B C : AlgebraFamily D}
    {K K' : AlgebraRepFamily A} {L : AlgebraRepFamily B}

abbrev transportClass (p : RepZigzag K K') {i : D.Index} {x z} (s : (K.obj i).HElement x z) :=
  (p.path i).transportH s

lemma transportClass_go {c : K.Hom K'} (q : c.Quasi)
    {i : D.Index} {x z} (s : (K.obj i).HElement x z) :
    transportClass (RepZigzag.go q) s = (c.app i).mapH s :=
  WeakZigzag.transportH_forward (q i) s

lemma transportClass_refl {i : D.Index} {x z} (s : (K.obj i).HElement x z) :
    transportClass (RepZigzag.refl K) s = s :=
  WeakZigzag.transportH_refl _

lemma transportClass_trans {K'' : AlgebraRepFamily A} (p : RepZigzag K K') (q : RepZigzag K' K'')
    {i : D.Index} {x z} (s : (K.obj i).HElement x z) :
    transportClass (p.trans q) s = transportClass q (transportClass p s) :=
  WeakZigzag.transportH_append _ _ _

lemma transportClass_symm (p : RepZigzag K K')
    {i : D.Index} {x z} (s : (K'.obj i).HElement x z) :
    transportClass p (transportClass p.symm s) = s :=
  WeakZigzag.symm_transportH _ _

lemma transportClass_short {f : A.Hom B} {c : AlgebraRepFamily.Map f K L} (q : c.Quasi)
    {i : D.Index} {x z} (s : (K.obj i).HElement x z) :
    transportClass (RepZigzag.go q.verticalMap) s = (c.app i).mapH s :=
  transportClass_go q.verticalMap s

abbrev restrictComparison {f : A.Hom B} {g : C.Hom A} {h : C.Hom B}
    {c : AlgebraRepFamily.Map f K L} (q : c.Quasi) (e : g.comp f = C.refl.comp h) :
    RepZigzag (K.res g) (L.res h) :=
  RepZigzag.go (q.restrictSquare e)

lemma restrictComparison_flow {f : A.Hom B} {g : C.Hom A} {h : C.Hom B}
    {c : AlgebraRepFamily.Map f K L} (q : c.Quasi) (e : g.comp f = C.refl.comp h)
    {i : D.Index} {x z} (s : ((K.res g).obj i).HElement x z) :
    HEq (transportClass (restrictComparison q e) s)
      ((c.app i).mapH (x := x) (i := ((g.app i).app x).obj z) s) :=
  (heq_of_eq (transportClass_go (q.restrictSquare e) s)).trans (c.restrictSquare_mapH e s)

/-- Compose a first map with a channel, allowing endpoint changes by equality. -/
def descendComparison {f : A.Hom B} {c : AlgebraRepFamily.Map f K L} (q : c.Quasi)
    {L' T T' : AlgebraRepFamily A} (p : RepZigzag L' T)
    (e : L.res f = L') (v : T = T') :
    RepZigzag K T' := by
  subst e v
  exact (RepZigzag.go q.verticalMap).trans p

lemma descendComparison_flow {f : A.Hom B} {c : AlgebraRepFamily.Map f K L} (q : c.Quasi)
    {L' T T' : AlgebraRepFamily A} (p : RepZigzag L' T)
    (e : L.res f = L') (v : T = T')
    {i : D.Index} {x z} (s : (K.obj i).HElement x z) :
    ∃ b : (L'.obj i).HElement x z, HEq b ((c.app i).mapH s) ∧
      HEq (transportClass (descendComparison q p e v) s) (transportClass p b) := by
  subst e v
  exact ⟨_, HEq.refl _, heq_of_eq
    ((transportClass_trans _ _ _).trans
      (congrArg (transportClass p) (transportClass_short q s)))⟩

end

section
variable {J : Type} [SmallCategory J] [HasProjections J]
    {A B C : SplitDiagram J DGCat}
    {v : A ⟶ B} {w : A ⟶ C} {f : B ⟶ C}

abbrev FiberHom (P : RepLift.SplitLift B) {x : J} (z : (B.obj x).Obj) :=
  GrassmannH ((P.rep x).C z)

abbrev carry {P : RepLift.SplitLift B} {Q : RepLift.SplitLift C}
    (g : P.Hom Q f) {x : J} {z : (B.obj x).Obj} (b : FiberHom P z) :
    FiberHom Q ((f.app x).obj z) :=
  GrassmannH.arrow ((g.total.app x).hom.app z) b

private lemma follow {P : RepLift.SplitLift B} {Q : RepLift.SplitLift C}
    (g : P.Hom Q f) (h : ∀ x, FiberQuasi (g.total.app x))
    (v : A ⟶ B) {x y : J} (e : y = x)
    (i : (A.obj x).Obj) (j : (A.obj y).Obj) (eq : HEq j i)
    (b : FiberHom P ((v.app x).obj i))
    (m : FiberHom P ((v.app y).obj j))
    {X : Type} {n : X} (p : HEq (carry g m) n) :
    HEq b m ↔ HEq (carry g b) n := by
  subst y
  have F := eq_of_heq eq
  subst j
  constructor
  · rintro a
    obtain rfl := eq_of_heq a
    exact p
  · intro a
    have h' := (GrassmannH.arrow_bij _).mpr (h x ((v.app x).obj i))
    exact heq_of_eq (h'.injective (eq_of_heq (a.trans p.symm)))

namespace DiagramFamily
variable {D : ColorQuiver} {U : AlgebraFamily D}
    (s : DiagramFamily D J) (a : U.Hom (s.algebras A))
    {P : RepLift.SplitLift B} {Q : RepLift.SplitLift C}

def mapAlgebras (v : A ⟶ B) : U.Hom (s.algebras B) :=
  a.comp (s.algebrasMap v)

lemma mapAlgebras_id : s.mapAlgebras a (𝟙 _) = a := rfl

lemma mapAlgebras_comp (e : v ≫ f = w) :
    (s.mapAlgebras a v).comp (s.algebrasMap f) =
      U.refl.comp (s.mapAlgebras a w) := by subst w; rfl

def restrictRepresentation (v : A ⟶ B) (P : RepLift.SplitLift B) :=
  (s.representation P).res (s.mapAlgebras a v)

lemma restrictRepresentation_id (P : RepLift.SplitLift A) :
    (s.representation P).res a = s.restrictRepresentation a (𝟙 _) P :=
  congrArg (s.representation P).res (s.mapAlgebras_id a).symm

lemma quasi (g : P.Hom Q f) (h : ∀ x, FiberQuasi (g.total.app x)) :
    (s.representationMap g).Quasi :=
  fun _ _ => h _

def along (g : P.Hom Q f) (h : ∀ x, FiberQuasi (g.total.app x))
    (e : v ≫ f = w) :
    RepZigzag (s.restrictRepresentation a v P) (s.restrictRepresentation a w Q) :=
  restrictComparison (s.quasi g h) (s.mapAlgebras_comp a e)

lemma along_flow (g : P.Hom Q f) (h : ∀ x, FiberQuasi (g.total.app x))
    (e : v ≫ f = w) {i x z}
    (b : ((s.restrictRepresentation a v P).obj i).HElement x z) :
    HEq (transportClass (s.along a g h e) b)
      (carry g (x := (s.familyDiagram i).obj x)
        (z := (v.app _).obj (((a.app i).app x).obj z)) b) :=
  restrictComparison_flow (s.quasi g h) (s.mapAlgebras_comp a e) b

end DiagramFamily
end

variable {F : GlobalDiagram h} {r : Mirror F} {t : ComparisonSpan (framedDiagram Y F)}
    {i : I} {x : VertexString (Labels h Y i)}

abbrev SourceObject (E : UnframedDiagram h Y) {i : I} (x : VertexString (Labels h Y i)) :=
  (((envelopingAlgebra E).obj i).obj x).Obj

abbrev positiveLabel (E : UnframedDiagram h Y) (z : SourceObject E x) :
    ((MirrorComparison.paired E).obj (positiveObj x)).Obj :=
  (((mapAlgebras E).app i).app x).obj z

structure LiftedObject (r : Mirror F) (t : ComparisonSpan (framedDiagram Y F))
    (z : SourceObject t.E x) where
  liftObj : SpacedBoundaries h Y
  pairedObj : ((MirrorComparison.paired t.B).obj liftObj).Obj
  accepted : (alignedObjects r t).accepts pairedObj
  eq : (eraseSpacing h Y).obj liftObj = positiveObj x
  heq : HEq ((t.pairedForgetMap.app liftObj).obj pairedObj) (positiveLabel t.E z)

/-- Value of a mark. -/
abbrev liftClass {z : SourceObject t.E x} (D : LiftedObject r t z) (M : MarkedComparison r t) :=
  M.marking.value D.pairedObj D.accepted

abbrev restrictedFamily (M : MarkedComparison r t) : AlgebraRepFamily (envelopingAlgebra t.E) :=
  (positiveFamily h Y).restrictRepresentation (mapAlgebras t.E) M.v M.layer

def PreservesLiftClasses {M N : MarkedComparison r t} (p : RepZigzag (restrictedFamily M)
      (restrictedFamily N)) :
    Prop :=
  ∀ {i} {x : VertexString (Labels h Y i)} {z : SourceObject t.E x}
    (D : LiftedObject r t z) (b : ((restrictedFamily M).obj i).HElement x z),
    HEq b (liftClass D M) ↔ HEq (transportClass p b) (liftClass D N)

private lemma changeHeq {X Y Z : Type} {x : X} {y : Y} {z : Z} (h : HEq x y) :
    HEq y z ↔ HEq x z := ⟨h.trans, h.symm.trans⟩

theorem exists_liftComparison {M N : MarkedComparison r t}
    (p : MarkedComparison.IsEquivalent M N) :
    ∃ c : RepZigzag (restrictedFamily M) (restrictedFamily N), PreservesLiftClasses c := by
  induction p with
  | rel M N a =>
    obtain ⟨f, g, e, b, u⟩ := a
    refine ⟨(positiveFamily h Y).along (mapAlgebras t.E) g b e, ?_⟩
    intro i x z D w
    exact (follow g b M.v D.eq (positiveLabel t.E z) _ D.heq w
      (liftClass D M) (u.value D.pairedObj D.accepted)).trans <|
        changeHeq ((positiveFamily h Y).along_flow (mapAlgebras t.E) g b e w)
  | refl _ =>
    refine ⟨RepZigzag.refl _, ?_⟩
    intro i x z D w
    exact changeHeq (heq_of_eq (transportClass_refl w))
  | symm _ _ _ ih =>
    obtain ⟨c, t⟩ := ih
    refine ⟨c.symm, ?_⟩
    intro i x z D w
    exact ((t D _).trans
      (changeHeq (heq_of_eq (transportClass_symm c w).symm))).symm
  | trans _ _ _ _ _ ih ih' =>
    obtain ⟨c, t⟩ := ih
    obtain ⟨d, u⟩ := ih'
    refine ⟨c.trans d, ?_⟩
    intro i x z D w
    exact ((t D w).trans (u D _)).trans
      (changeHeq (heq_of_eq (transportClass_trans c d w)))

theorem exists_shiftedComparison {k : MarkingData t.E} {w : QuantumGrading h Y}
    (θ : RecursiveSolution k.K) {m : SourceMarking r t k w} {N : MarkedComparison r t}
    (p : MarkedComparison.IsEquivalent (markedComparisonOf m) N) {T} (e : restrictedFamily N = T) :
    ∃ c : RepZigzag (shiftedSolution t.E) T,
      ∀ {i} {x : VertexString (Labels h Y i)} {z : SourceObject t.E x}
        (D : LiftedObject r t z) (b : ((shiftedSolution t.E).obj i).HElement x z),
        HEq (((θ.shiftedComparison w).app i).mapH b) (liftClass D (markedComparisonOf m)) →
        HEq (transportClass c b) (liftClass D N) := by
  obtain ⟨c, hc⟩ := exists_liftComparison p
  refine ⟨descendComparison (θ.shiftedComparison_quasi w) c
    ((positiveFamily h Y).restrictRepresentation_id (mapAlgebras t.E) (shiftedRepresentation k w)) e, ?_⟩
  intro i x z D b h'
  obtain ⟨b', h₁, h₂⟩ := descendComparison_flow (θ.shiftedComparison_quasi w) c
    ((positiveFamily h Y).restrictRepresentation_id (mapAlgebras t.E) (shiftedRepresentation k w)) e b
  exact h₂.trans ((hc D b').mp (h₁.trans h'))

end

end OAI.Geometry.Skein.CupTransport

/-! ## Single-edge reading -/

namespace OAI.Geometry.Skein.CupTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.RepLift
  OAI.CategoryTheory.DG.CenteredDiagram
open EnhancedSewing PhasedTangle CupDescent ReflectedComposition Cylinder MirrorComparison

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

open MirrorComparison.ReversalTest OAI.CategoryTheory.DG.TotalRepOver MonoidalCategory

section

variable {J : Type} [SmallCategory J] [HasProjections J]
    {A : SplitDiagram J DGCat}

abbrev CospanData (P : RepLift.SplitLift A) (f : CategoryTheory.DG.PointedCospan J) :=
  RepresentableLift (f.evalDiagram A) (P.rep f.src) (P.rep f.tgt)

structure RealizesCospan (P : RepLift.SplitLift A) (f : CategoryTheory.DG.PointedCospan J)
    (s : CospanData P f) :
    Prop where
  concatMap : s.stackMap = P.total.map f.active
  unitMap : s.unit = (P.total.unit f.emptyBase).inv ≫ P.total.map f.pointMap_active

private lemma unitValue_ext {F : PointedTarget} {U : DGModule F.src} {V : DGModule F.tgt}
    {s t : RepresentableLift F U V} (p : s.stackMap = t.stackMap) (q : s.unit = t.unit) :
    s = t := by
  have stack : s.stack = t.stack := by injection p
  cases s; cases t
  cases stack; cases q
  rfl

lemma RealizesCospan.ring {P : RepLift.SplitLift A} {f g : CategoryTheory.DG.PointedCospan J}
    {s : CospanData P f} {t : CospanData P g}
    (a : RealizesCospan P f s) (b : RealizesCospan P g t) (e : f = g)
    {x y} {m n} (d : HEq x y) (w : HEq m n) {i j : ℤ} (ij : i = j) :
    HEq (GrassmannH.shift i (s.classEquiv x m)) (GrassmannH.shift j (t.classEquiv y n)) := by
  subst e
  obtain rfl := eq_of_heq d
  obtain rfl := eq_of_heq w
  rw [ij, unitValue_ext (a.concatMap.trans b.concatMap.symm) (a.unitMap.trans b.unitMap.symm)]

lemma map_eqToHom (A : SplitDiagram J DGCat) {x y : J} (e : x = y) (h : Active (eqToHom e))
    (i : (A.obj x).Obj) :
    HEq ((A.map h).obj i) i := by subst e; rw [A.map_id]; rfl

private lemma transport_gradedShift (P : SplitDiagram J TotalRep) {x y : J} (e : x = y)
    (h : Active (eqToHom e))
    (i : (P.obj x).base.Obj) (b : GrassmannH ((P.obj x).rep.C i)) (n : ℤ) :
    HEq (GrassmannH.shift n (GrassmannH.arrow ((P.map h).hom.app i) b)) (GrassmannH.shift n b) := by
  subst e
  rw [P.map_id]
  exact heq_of_eq (congrArg (GrassmannH.shift n) (GrassmannH.arrow_id b))

private def mapHom {R : J ⥤ J} {u : PreservesSlots R}
    {x y : FixedSubcategory u} (f : x ⟶ y)
    {g : x.val ⟶ y.val} (e : f.val = g) : x ⟶ y :=
  ⟨g, e ▸ f.fixed⟩

end

variable {E : UnframedDiagram h Y}

lemma realizesCospan_unitValue (k : MarkingData E) {P} (a : Color h Y P) :
    RealizesCospan k.K (fixedCospan a) (k.singletonMarking a) := ⟨rfl, rfl⟩

variable {i : I} (s : PathColor.SingleEdge (Labels h Y i))

open OAI.CategoryTheory.DG.CenteredDiagram.Edge

private lemma map_concat_eq :
    ((CupTransport.fixedDiagram h Y i).row.map (contract false s)).val =
      (unframedData Y i s).arrow :=
  congrArg (includeSingleton Y i).map (contract_stack s)

private lemma map_unit_eq :
    ((CupTransport.fixedDiagram h Y i).row.map (insertCenter false s.tgt)).val =
      (unframedData Y i s).pointMap :=
  congrArg (includeSingleton Y i).map (insertCenter_seed s)

def pointedCospan : CategoryTheory.DG.PointedCospan (FixedDiagrams h Y) where
  src := fixedPair s.vertexString
  tgt := (CupTransport.fixedDiagram h Y i).row.obj (centerObj false s.tgt)
  base := (CupTransport.fixedDiagram h Y i).row.obj (vertexObj false s.tgt)
  arrow := mapHom ((CupTransport.fixedDiagram h Y i).row.map (contract false s)) (map_concat_eq s)
  pointMap := mapHom ((CupTransport.fixedDiagram h Y i).row.map (insertCenter false s.tgt)) (map_unit_eq s)
  active := (FixedSubcategory.active _).mpr (unframedData Y i s).active
  emptyBase := (CupTransport.fixedDiagram h Y i).blank _

private lemma pointedCospan_concatMap :
    (CupTransport.fixedDiagram h Y i).row.map (contract false s) = (pointedCospan s).arrow :=
  FixedSubcategory.Hom.ext (map_concat_eq s)

private lemma pointedCospan_unitMap :
    (CupTransport.fixedDiagram h Y i).row.map (insertCenter false s.tgt) =
      (pointedCospan s).pointMap :=
  FixedSubcategory.Hom.ext (map_unit_eq s)

variable {P : RepLift.SplitLift (ReflectedComposition.fixedDiagram E)}

namespace RecursiveSolution

variable (θ : RecursiveSolution P)

/-- `RepresentableLift` in the solution from center. -/
abbrev cospanData : CospanData P (pointedCospan s) :=
  (θ.solution i).representableLift s

lemma realizesCospan : RealizesCospan P (pointedCospan s) (θ.cospanData s) where
  concatMap := ((θ.solution i).contract s).trans <|
    Indexing.splitDiagram_eq P.total (a := (CupTransport.fixedDiagram h Y i).active _) (pointedCospan_concatMap s)
  unitMap := congrArg₂ (· ≫ ·)
    (IsIso.Iso.inv_inv (P.total.unit (pointedCospan s).emptyBase).symm)
    (Indexing.splitDiagram_eq P.total (a := (CupTransport.fixedDiagram h Y i).active _) (pointedCospan_unitMap s))

end RecursiveSolution

abbrev PointedHom {s : PathColor.SingleEdge (Labels h Y i)} (z : SourceObject E s.vertexString) :=
  ((pointedCospan s).evalDiagram (ReflectedComposition.fixedDiagram E)).PointedHom z

abbrev cupClass (z : SourceObject E s.vertexString) (m : PointedHom (s := s) z) :
    ((solutionFamily E).obj i).HElement s.vertexString z :=
  (DoubledAlgebra.algebraLift ((pairingDiagram E).obj i)).classEquiv s z m

lemma RecursiveSolution.solutionComparison_cupClass (θ : RecursiveSolution P)
    (z : SourceObject E s.vertexString) (m : PointedHom (s := s) z) :
    (θ.solutionComparison.app i).mapH (cupClass s z m) =
      (θ.cospanData s).classEquiv z m :=
  (DoubledAlgebra.algebraLift _).bridge_classEquiv s (θ.solution i) z m

lemma comparison_preserves_shift {x : VertexString (Labels h Y i)} {z}
    (b : ((fixedRepresentation P).obj i).HElement x z) (n : ℤ) :
    HEq (GrassmannH.shift n (((mapRepresentation P).app i).mapH b)) (GrassmannH.shift n b) :=
  transport_gradedShift P.total (same x) (doubleComparison_active x) z b n

section
variable {D : ColorQuiver} (c : DegreeFunction D)
    {J : Type} [SmallCategory J] [HasProjections J]
    (w : AdditiveWeight J) (s : DiagramFamily D J)
    {U : AlgebraFamily D} {K L : AlgebraRepFamily U}
    {A : SplitDiagram J DGCat} {P : RepLift.SplitLift A}
    {a : U.Hom (s.algebras A)}
    {i : D.Index} {x : VertexString (D.Colors i)} {z : ((U.obj i).obj x).Obj}

abbrev shiftClass (b : (K.obj i).HElement x z) :
    ((shiftFamily c K).obj i).HElement x z :=
  GrassmannH.shift _ b

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG in
private lemma envelopingAlgebra_shift {X Y : Cochain} {i j : ℤ} (e : i = j) (f : X ⟶ Y)
    (b : GrassmannH X) :
    GrassmannH.arrow (QDegree.shiftQMap e f) (GrassmannH.shift i b) =
      GrassmannH.shift j (GrassmannH.arrow f b) :=
  Grassmann.ext fun _ => rfl

lemma shiftClass_shift (h : CompatibleDegrees c w s)
    (f : AlgebraRepFamily.Map a K (s.representation P))
    (b : (K.obj i).HElement x z) :
    ((shiftedMap c w s h f).app i).mapH (shiftClass c (K := K) b) =
      GrassmannH.shift (w.val ((s.familyDiagram i).obj x)) ((f.app i).mapH b) :=
  envelopingAlgebra_shift (h i x) (((f.app i).app x).app z) b

lemma shiftClass_precompose (h : CompatibleDegrees c w s)
    (f : K.Hom L)
    (g : AlgebraRepFamily.Map a L (s.representation P))
    (b : (K.obj i).HElement x z)
    (b' : (L.obj i).HElement x z) (e : (f.app i).mapH b = b') :
    ((shiftedMap c w s h (precompose f g)).app i).mapH (shiftClass c (K := K) b) =
      GrassmannH.shift (w.val ((s.familyDiagram i).obj x)) ((g.app i).mapH b') := by
  subst b'
  exact (shiftClass_shift c w s h (precompose f g) b).trans
    (congrArg (GrassmannH.shift _) ((f.app i).mapH_comp (g.app i) b))

end

abbrev shiftedCupClass (z : SourceObject E s.vertexString) (m : PointedHom (s := s) z) :
    ((shiftedSolution E).obj i).HElement s.vertexString z :=
  shiftClass (boundaryDegree h Y) (K := solutionFamily E) (cupClass s z m)

lemma RecursiveSolution.shiftedComparison_shiftedCupClass (θ : RecursiveSolution P)
    (d : QuantumGrading h Y)
    (z : SourceObject E s.vertexString) (m : PointedHom (s := s) z) :
    HEq (((θ.shiftedComparison d).app i).mapH (shiftedCupClass s z m))
      (GrassmannH.shift (d.grading.val (positiveObj s.vertexString))
          ((θ.cospanData s).classEquiv z m)) := by
  exact (heq_of_eq (shiftClass_precompose _ _ _ (agreement d) θ.solutionComparison
        (mapRepresentation P)
    (cupClass s z m) _ (θ.solutionComparison_cupClass s z m))).trans
      (comparison_preserves_shift _ _)

lemma positiveLabel_heq {x : VertexString (Labels h Y i)} (z : SourceObject E x) :
    HEq (positiveLabel E z) z :=
  map_eqToHom (ReflectedComposition.fixedDiagram E) (same x) (doubleComparison_active x) z

open SpatialAlgebra
variable [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
    {t : ComparisonSpan (framedDiagram Y F)} {b : CompatibleComparison t (mirrorIso Y r)}
    {e : CupCap.CupSystem r}

def PreservesCups (b : CompatibleComparison t (mirrorIso Y r)) (e : CupCap.CupSystem r)
    {T} (c : RepZigzag (shiftedSolution t.E) T) : Prop :=
  ∀ {i} (s : PathColor.SingleEdge (Labels h Y i)) (z : SourceObject t.E s.vertexString)
    (m : PointedHom (s := s) z)
    {P} (a : MirrorComparison.Color h Y P) (d : ((singletonTest a).evalDiagram t.B).src.Obj)
    (u : ((singletonTest a).evalDiagram t.B).PointedHom d),
    RealizesCup t e a d u →
    pointedCospan s = fixedCospan a →
    (eraseSpacing h Y).obj (MirrorComparison.singleton a) = positiveObj s.vertexString →
    HEq z (eraseObj t a d) → HEq m (output t a d u) →
    ∃ j : b.RelatedIso a d, HEq (transportClass c (shiftedCupClass s z m))
      (GrassmannH.pure j.val.val)

theorem exists_cupComparison {k : MarkingData t.E} {w : QuantumGrading h Y}
    (θ : RecursiveSolution k.K) {m : SourceMarking r t k w} {N : MarkedComparison r t}
    (p : MarkedComparison.IsEquivalent (markedComparisonOf m) N)
    (cr : TransportedMarks m e) (am : LiftedMarks N.marking b)
    {T} (endEq : restrictedFamily N = T) :
    ∃ c : RepZigzag (shiftedSolution t.E) T, CupTransport.PreservesCups b e c := by
  obtain ⟨c, hc⟩ := exists_shiftedComparison θ p endEq

  refine ⟨c, ?_⟩
  intro i s z n P a d u hot sh eq hz hn
  let l := (alignedObjects_singleton_iff r t a d).mpr hot.1
  let D : LiftedObject r t z :=
    ⟨MirrorComparison.singleton a, d, l, eq, ((positiveLabel_heq z).trans hz).symm⟩
  obtain ⟨j, jv⟩ := am a d l
  refine ⟨j, (hc D (shiftedCupClass s z n) ?_).trans jv⟩
  exact (θ.shiftedComparison_shiftedCupClass s w z n).trans <|
    ((θ.realizesCospan s).ring (realizesCospan_unitValue k a) sh hz hn (congrArg w.grading.val eq.symm)).trans
      (heq_of_eq (cr a d l u hot).symm)

end

end OAI.Geometry.Skein.CupTransport

namespace OAI.Geometry.Skein.CupTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.RepLift
  OAI.CategoryTheory.DG.CenteredDiagram
open EnhancedSewing PhasedTangle CupDescent ReflectedComposition Cylinder MirrorComparison

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

open SpatialAlgebra MirrorComparison.ReversalTest

private lemma still_inj {J : Type} [SmallCategory J] [HasProjections J]
    {R : J ⥤ J} {u : PreservesSlots R} {f g : CategoryTheory.DG.PointedCospan (FixedSubcategory u)}
    (e : f.into (FixedSubcategory.preservesCuts u) = g.into (FixedSubcategory.preservesCuts u)) :
    f = g := by
  rcases f with ⟨⟨p, _⟩, ⟨q, _⟩, ⟨r, _⟩, _, ⟨a, _⟩, _, ⟨b, _⟩⟩
  rcases g with ⟨⟨p', _⟩, ⟨q', _⟩, ⟨r', _⟩, _, ⟨a', _⟩, _, ⟨b', _⟩⟩
  dsimp [PointedCospan.into, FixedSubcategory.into] at e
  cases e
  rfl

section
variable [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
    {t : ComparisonSpan (framedDiagram Y F)} {b : CompatibleComparison t (mirrorIso Y r)}
    {e : CupCap.CupSystem r}
    {i : I} (s : PathColor.SingleEdge (Labels h Y i))

theorem transport_cup_eq {T} {c : RepZigzag (shiftedSolution t.E) T}
    (u : CupTransport.PreservesCups b e c)
    (z : SourceObject t.E s.vertexString) (m : PointedHom (s := s) z)
    {P} {a : MirrorComparison.Color h Y P} (q : DualityData a)
    (h : q = canon a)
    (agree : q.singletonTest.forgetFraming = unframedData Y i s)
    (d : (q.representableTest t.B).src.Obj) (n : (q.representableTest t.B).PointedHom d)
    (hMirror : q.MirrorPair t.main d) (lit : q.RepresentsCup t.main d e n)
    (pit : HEq z (q.singletonTest.imageObject (t := t) d))
    (smoke : HEq m ((q.singletonTest.map t.forgetMap).send rfl n))
    (x y) (hx : x = q.singletonTest.start b.toCommonTarget d)
    (hy : y = q.singletonTest.targetObject b.toCommonTarget d) :
    ∃ j : CategoryTheory.BigradedDG.Morita.CohomologyIso
      (q.singletonTest.targetCategory b.toCommonTarget).marked.dg x y,
      q.singletonTest.Matches b d (ArrowUnit.ofIso j) ∧
      HEq (transportClass c (shiftedCupClass s z m)) (GrassmannH.pure j.val) := by
  subst x y q
  have eq : pointedCospan s = fixedCospan a :=
    still_inj (congrArg DualityTest.toPointedCospan agree.symm)
  obtain ⟨j, w⟩ := u s z m a d n ⟨hMirror, lit⟩ eq (congrArg DualityTest.positiveMap agree) pit smoke
  exact ⟨j.val, j.property, w⟩

omit [CylinderReparam.IntervalOperations] in
private lemma sends {X Y Z : PointedTarget} (f : PointedTarget.Map X Y) (g : PointedTarget.Map X Z)
    (h : Z = Y) (pit : HEq f.src g.src) (pot : HEq f.tgt g.tgt)
    {d : X.src.Obj} (n : X.PointedHom d) :
    HEq (f.send rfl n) (g.send rfl n) := by
  subst Z
  rw [PointedTarget.Map.ext (eq_of_heq pit) (eq_of_heq pot)]

omit [CylinderReparam.IntervalOperations] in
private lemma erase_pointedHom_eq (t : ComparisonSpan (framedDiagram Y F))
    (s : PathColor.SingleEdge (Labels h Y i)) :
    framedTest Y i s (below.obj t.E) = forgetfulTest Y i s t.E :=
  congrArg (fun p => p.evalDiagram t.E) (sink_dualityData Y i s)

omit [CylinderReparam.IntervalOperations] in
private lemma erase_pointedHom {d : (framedTest Y i s t.B).src.Obj}
    (n : (framedTest Y i s t.B).PointedHom d) :
    HEq (imageClass i s n) (((dualityData Y i s).singletonTest.map t.forgetMap).send rfl n) :=
  sends (testMap i s t.forgetMap) ((dualityData Y i s).singletonTest.map t.forgetMap)
    (erase_pointedHom_eq t s)
    (HEq.refl _) (HEq.refl _) n

lemma exists_matching_class {T} {c : RepZigzag (shiftedSolution t.E) T}
    (u : CupTransport.PreservesCups b e c)
    (d : (framedTest Y i s t.B).src.Obj) (n : (framedTest Y i s t.B).PointedHom d)
    (hMirror : (dualityData Y i s).MirrorPair t.main d)
    (lit : (dualityData Y i s).RepresentsCup t.main d e n) :
    ∃ j : ComparisonIso b.toCommonTarget i s d,
      (dualityData Y i s).singletonTest.Matches b d (ArrowUnit.ofIso j) ∧
      HEq (transportClass c (shiftedCupClass s (imageObject i s d) (imageClass i s n)))
        (GrassmannH.pure j.val) :=
  transport_cup_eq s u (imageObject i s d) (imageClass i s n)
    (dualityData Y i s) (dualityData_eq Y i s) (sink_dualityData Y i s) d n hMirror lit
    (HEq.refl _)
    (erase_pointedHom s n)
    _ _ (start b.toCommonTarget i s d) (targetObject b.toCommonTarget i s d)

theorem realizes_cups (p : b.bridge.RepComparison DoubledAlgebra.pathRepFunctor
      (boundaryDegree h Y))
    (u : CupTransport.PreservesCups b e p) :
    b.CompatiblePathway e p :=
  fun _ s => exists_matching_class s u

end

/-! At the other endpoint, the leg into the diagonal pairing. -/

open OAI.CategoryTheory.DG.TotalRepOver MonoidalCategory

variable {E T : UnframedDiagram h Y} {i : I} (x : VertexString (Labels h Y i))
    (p : E ⟶ T) (n : (reversedDiagram E).opp ⟶ T)

abbrev comparisonPair :=
  (positiveFamily h Y).mapAlgebras (mapAlgebras E) (splitPair E ≫
      tensorDiagramMap p n.transposeOpp')

private lemma map_split {J : Type} [SmallCategory J] [HasProjections J]
    (A : SplitDiagram J DGCat) {s t l r : J} {f : s ⟶ t} (u : Active f)
    {p : s ⟶ l} {q : s ⟶ r} {p' : t ⟶ l} {q' : t ⟶ r}
    (c : Cuts p q) (c' : Cuts p' q')
    (e : f ≫ p' = p) (e' : f ≫ q' = q) :
    A.map u ≫ A.split c' = A.split c := by
  rw [A.natural c c' u (Active.id l) (Active.id r)
    (e.trans (comp_id _).symm) (e'.trans (comp_id _).symm),
    A.map_id, A.map_id]
  simp

lemma comparisonPair_raw :
    ((comparisonPair p n).app i).app x =
      E.split (operations x) ≫ (p.app (positiveObj x) ⊗ₘ n.transposeOpp'.app (positiveObj x)) := by
  change E.map ((FixedSubcategory.active _).mp (doubleComparison_active x)) ≫
    E.split (sides _) ≫ (p.app (positiveObj x) ⊗ₘ n.transposeOpp'.app (positiveObj x)) = _
  rw [← assoc, map_split E _ (operations x) (sides _) (doubleComparison_positiveProjection x)
      (doubleComparison_negativeProjection x)]

lemma comparisonPair_apply (x : VertexString (Labels h Y i)) :
    ((comparisonPair p n).app i).app x =
      ((stagePairingDiagram h Y n p).pair.app i).app x :=
  comparisonPair_raw x p n

end

end OAI.Geometry.Skein.CupTransport

/-! ## Final diagonal comparison -/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.RepLift
  OAI.CategoryTheory.DG.CenteredDiagram
open EnhancedSewing PhasedTangle CupDescent ReflectedComposition Cylinder MirrorComparison

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

section
variable {J : Type} [SmallCategory J] [HasProjections J]
    {D : ColorQuiver} {U : AlgebraFamily D}
    (s : CupTransport.DiagramFamily D J) (T : SplitDiagram J DGCat)

open OAI.CategoryTheory.DG.VertexString

private abbrev CupTransport.PathDiagrams (D : ColorQuiver) :=
  (i : D.Index) → AlgebraDiagram (D.Colors i) TotalRep

private abbrev CupTransport.DiagramMaps (X : CupTransport.PathDiagrams D) :=
  ∀ {i j} (f : D.Edge i j), AlgebraDiagram.Map (D.mapColors f) (X i) (X j)

private def CupTransport.readPathDiagrams (X : CupTransport.PathDiagrams D)
    (g : CupTransport.DiagramMaps X) :
    Σ V : AlgebraFamily D, AlgebraRepFamily V :=
  ⟨⟨fun i => (X i).base, fun f => (g f).base⟩,
    ⟨fun i => (X i).algebraRep, fun f => (g f).algebraRep⟩⟩

private lemma CupTransport.readPathDiagrams_same (X Y : CupTransport.PathDiagrams D)
    (g : CupTransport.DiagramMaps X) (h : CupTransport.DiagramMaps Y)
    (rows : ∀ i, X i = Y i)
    (links : ∀ {i j} (f : D.Edge i j) x, HEq ((g f).app x) ((h f).app x)) :
    CupTransport.readPathDiagrams X g = CupTransport.readPathDiagrams Y h := by
  obtain rfl := funext rows
  have : @g = @h := by
    funext i j f
    exact AlgebraDiagram.Map.ext (funext fun x => eq_of_heq (links f x))
  subst this
  rfl

private lemma CupTransport.row_ext {V : Type} (X Y : AlgebraDiagram V TotalRep)
    (obj : ∀ x, X.obj x = Y.obj x)
    (map : ∀ {x y} (f : VertexString.ActiveMap false x y), HEq (X.map f) (Y.map f))
    (peel : ∀ {x l r} (p : CutAt x l r), HEq (X.split p) (Y.split p))
    (unit : ∀ v, HEq (X.unit v) (Y.unit v)) :
    X = Y := by
  rcases X with ⟨o, m, p, u, _⟩
  rcases Y with ⟨o', m', p', u', _⟩
  obtain (rfl : o = o') := funext obj
  obtain (rfl : @m = @m') := by funext x y f; exact eq_of_heq (map f)
  obtain (rfl : @p = @p') := by funext x l r f; exact eq_of_heq (peel f)
  obtain (rfl : u = u') := funext fun v => eq_of_heq (unit v)
  rfl

private lemma CupTransport.restriction_ext {A B : AlgebraFamily D} (K : AlgebraRepFamily A)
    (L : AlgebraRepFamily B)
    (a : U.Hom A) (b : U.Hom B)
    (same : ∀ i x, HEq ((a.app i).app x) ((b.app i).app x))
    (obj : ∀ i x, (K.obj i).total.obj x = (L.obj i).total.obj x)
    (map : ∀ i {x y} (f : VertexString.ActiveMap false x y),
      HEq ((K.obj i).total.map f) ((L.obj i).total.map f))
    (peel : ∀ i {x l r} (p : CutAt x l r),
      HEq ((K.obj i).total.split p) ((L.obj i).total.split p))
    (unit : ∀ i v, HEq ((K.obj i).total.unit v) ((L.obj i).total.unit v))
    (link : ∀ {i j} (f : D.Edge i j) x, HEq ((K.map f).total.app x) ((L.map f).total.app x)) :
    K.res a = L.res b := by
  have e : (⟨A, K⟩ : Σ V : AlgebraFamily D, AlgebraRepFamily V) = ⟨B, L⟩ :=
    CupTransport.readPathDiagrams_same (fun i => (K.obj i).total) (fun i => (L.obj i).total)
      (fun f => (K.map f).total) (fun f => (L.map f).total)
      (fun i => CupTransport.row_ext _ _ (obj i) (map i) (peel i) (unit i)) link
  cases e
  exact congrArg K.res (AlgebraFamily.Map.ext (funext fun i =>
    AlgebraDiagram.Map.ext (funext fun x => eq_of_heq (same i x))))

lemma CupTransport.restriction_eq_diagonal
    (a : U.Hom (s.algebras (tensorDiagram T T.opp)))
    (b : U.Hom ((s.algebras T).tensor (s.algebras T).op))
    (same : ∀ i x, HEq ((a.app i).app x) ((b.app i).app x)) :
    (s.representation T.diagonal.reduce).res a = (s.algebras T).diagonal.res b :=
  CupTransport.restriction_ext _ _ a b same
    (fun _ _ => rfl)
    (fun _ _ _ _ => .refl _)
    (fun _ _ _ _ _ => .refl _)
    (fun _ _ => .refl _)
    (fun _ _ => .refl _)

end

open SpatialAlgebra
variable {F : GlobalDiagram h} {r : Mirror F} {t : ComparisonSpan (framedDiagram Y F)}

lemma CupTransport.restrictedFamily_eq_diagonal {k : CommonTarget t} (n : TargetMarking r k) :
    CupTransport.restrictedFamily (markedComparisonOf n) = k.bridge.diag :=
  CupTransport.restriction_eq_diagonal (CupTransport.positiveFamily h Y) k.T
    (CupTransport.comparisonPair k.positiveMap k.negativeMap) k.bridge.pair
    (fun _ x => heq_of_eq (CupTransport.comparisonPair_apply _ _ x))

theorem MirrorComparison.overlap [CylinderReparam.IntervalOperations]
    (e : CupCap.CupSystem r) (b : CompatibleComparison t (mirrorIso Y r))
      (h : HasComparisonData e b) :
    b.HasCompatiblePathway e DoubledAlgebra.pathRepFunctor := by
  obtain ⟨s, k, w, u, m, n, cr, am, p⟩ := h
  obtain ⟨c, v⟩ :=
    CupTransport.exists_cupComparison ⟨s, u⟩ p cr am (CupTransport.restrictedFamily_eq_diagonal n)
  exact ⟨c, CupTransport.realizes_cups c v⟩

end

end OAI.Geometry.Skein
