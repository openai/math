import OAI.Geometry.Skein.ReflectedComposition.Factorization

/-!
Graded morphisms associated to the factors of a reflected pair compose to the morphism of the pair,
after identifying the endpoints.
-/

/-!
## Detecting the quarter comparison

Arc triangles. Lifting the middle component via Segal cuts. To give a balanced quarter,
suffice to see the triangle at a single point.
-/

namespace OAI.Geometry.Skein.ReflectedComposition

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {P R : Topology.Prism}
open MirrorComparison SpatialAlgebra CupCap CylinderReparam
open scoped OAI.CategoryTheory.DG.GrassmannH
attribute [local instance] DGCat.relativeDK
local notation "LaneColor" => MirrorComparison.Color
open MonoidalCategory

section

variable {A B C D : DGCat}
namespace GradedArrow

def Triangle (f g h : GradedArrow A) : Prop :=
  ∃ g' : GrassmannHomH A f.tgt h.tgt, gradedArrow g' = g ∧ gradedArrow (g' ⋄ₕ f.val) = h

lemma Triangle.send {f g h : GradedArrow A} (t : Triangle f g h) (m : A ⟶ B) :
    Triangle (send m f) (send m g) (send m h) := by
  obtain ⟨g', rfl, e⟩ := t
  exact ⟨GrassmannH.via m g', rfl,
    (congrArg gradedArrow (GrassmannH.via_mul m g' f.val).symm).trans (congrArg (GradedArrow.send m) e)⟩

lemma align (f : GradedArrow A) {x y} (l : f.src = x) (r : f.tgt = y) :
    ∃ f' : GrassmannHomH A x y, gradedArrow f' = f := by cases l; cases r; exact ⟨_,rfl⟩

lemma detect {m : A ⟶ B} (hf : DGCat.QuasiFullyFaithful m) {f g h : GradedArrow A}
    (a : f.src = h.src) (b : g.src = f.tgt) (c : g.tgt = h.tgt)
    (t : Triangle (send m f) (send m g) (send m h)) :
    Triangle f g h := by
  obtain ⟨g', rfl⟩ := GradedArrow.align g b c
  refine ⟨g', rfl, send_ext hf a rfl ?_⟩
  obtain ⟨w, e, p⟩ := t
  rw [show w = GrassmannH.via m g' from gradedArrow_inj e] at p
  exact (congrArg gradedArrow (GrassmannH.via_mul m g' f.val)).trans p

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

private lemma parity_of_degree_zero {X : Cochain} {x : Morita.Cohomology X} {q}
    (h : Morita.Homogeneous (0, q) x) :
    X.coh.parity x = Grassmann.paritySign ∅ • x := by
  apply Grassmann.matchesParity h; simp [sign]

lemma ofH_triangle {ι : Type} {A : Morita.IndexedCategory ι} {x y z : ι} {f : A.cohomHom x y}
    {g : A.cohomHom y z}
    {p q} (a : Morita.Homogeneous (0, p) f) (b : Morita.Homogeneous (0, q) g) :
    Triangle (ofH f) (ofH g) (ofH (g ⋄ f)) :=
  ⟨GrassmannH.pure g, rfl, congrArg gradedArrow
    (GrassmannH.post_monomial_empty (A.compPair ..) (parity_of_degree_zero b) (parity_of_degree_zero a))⟩

abbrev pair (f : GradedArrow A) (g : GradedArrow B) : GradedArrow (A ⊗ B) where
  src := (f.src, g.src)
  tgt := (f.tgt, g.tgt)
  val := GrassmannH.pair f.val g.val

lemma send_tensor (m : A ⟶ C) (n : B ⟶ D) (f : GradedArrow A) (g : GradedArrow B) :
    send (m ⊗ₘ n) (GradedArrow.pair f g) = GradedArrow.pair (send m f) (send n g) :=
  congrArg gradedArrow (GrassmannH.arrow_tensorHom (Grassmann.viaHom m ..)
      (Grassmann.viaHom n ..) ..)

lemma send_braid (f : GradedArrow A) (g : GradedArrow B) :
    send (β_ A B).hom (GradedArrow.pair f g) = GradedArrow.pair g f :=
  congrArg gradedArrow (GrassmannH.arrow_braiding ..)

private abbrev ofUnit : GrassmannHomH (𝟙_ DGCat) () () := GrassmannH.unitVec

private lemma ident_ofUnit : GrassmannH.ident (𝟙_ DGCat) () = ofUnit :=
  (GrassmannH.represents_one (Morita.IndexedCategory.ofCategory (𝟙_ DGCat)) ()).unique
    GrassmannH.represents_unitVec

lemma send_left (f : GradedArrow A) :
    send (λ_ A).inv f = GradedArrow.pair (GradedArrow.one (𝟙_ DGCat) ()) f := by
  have e : send (λ_ A).hom (GradedArrow.pair (GradedArrow.one (𝟙_ DGCat) ()) f) = f := by
    unfold GradedArrow.one; rw [ident_ofUnit]
    exact congrArg gradedArrow (GrassmannH.arrow_leftUnitor f.val)
  nth_rw 1 [← e]
  rw [← send_comp, Iso.hom_inv_id, send_id]

end GradedArrow

variable {J : Type*} [Category* J] [HasProjections J] {F G : SplitDiagram J DGCat}

lemma split_cons {e x : J} {p : x ⟶ e} (c : Cuts p (𝟙 x))
    (b : IsEmpty (Slot e)) (f : GradedArrow (F.obj x)) :
    GradedArrow.send (F.split c) f =
      GradedArrow.pair (GradedArrow.one _ ((F.unit b).inv.obj ())) f := by
  have h : F.split c = (λ_ _).inv ≫ ((F.unit b).inv ⊗ₘ 𝟙 _) := by
    rw [← F.cons c rfl b, Category.assoc]
    simp
  rw [h, GradedArrow.send_comp, GradedArrow.send_left, GradedArrow.send_tensor,
      GradedArrow.send_one, GradedArrow.send_id]

lemma split_cons_obj {e x : J} {p : x ⟶ e} (c : Cuts p (𝟙 x))
    (b : IsEmpty (Slot e)) (d : (F.obj x).Obj) :
    (F.split c).obj d = ((F.unit b).inv.obj (), d) :=
  congrArg GradedArrow.src (split_cons c b (GradedArrow.one _ d))

lemma split_snoc {e x : J} {p : x ⟶ e} (c : Cuts (𝟙 x) p)
    (b : IsEmpty (Slot e)) (f : GradedArrow (F.obj x)) :
    GradedArrow.send (F.split c) f = GradedArrow.pair f (GradedArrow.one _
        ((F.unit b).inv.obj ())) := by
  rw [F.flip c.flip, GradedArrow.send_comp, split_cons _ b, GradedArrow.send_braid]

/-- An insertion, identity on one side, blank name on other. -/
lemma insert_pair {x y z e : J} {l : z ⟶ x} {r : z ⟶ y} (c : Cuts l r)
    {p : x ⟶ e} (a : Cuts (𝟙 x) p) (b : IsEmpty (Slot e))
    {i : x ⟶ z} (hi : Active i)
    {j : e ⟶ y} (hj : Active j)
    (hl : i ≫ l = 𝟙 _) (hr : i ≫ r = p ≫ j)
    (f : GradedArrow (F.obj x)) :
    GradedArrow.send (F.split c) (GradedArrow.send (F.map hi) f) =
      GradedArrow.pair f (GradedArrow.one _ ((F.map hj).obj ((F.unit b).inv.obj ()))) := by
  rw [← GradedArrow.send_comp, F.natural a c hi (.id x) hj
    (hl.trans (comp_id _).symm) hr, GradedArrow.send_comp, split_snoc _ b, GradedArrow.send_tensor,
    GradedArrow.send_one, F.map_id, GradedArrow.send_id]

lemma send_split {x y z : J} {p : z ⟶ x} {q : z ⟶ y} {c : Cuts p q}
    (w : F ⟶ G) {f : GradedArrow (F.obj z)} {u : GradedArrow (F.obj x)} {v : GradedArrow (F.obj y)}
    (s : GradedArrow.send (F.split c) f = GradedArrow.pair u v) :
    GradedArrow.send (G.split c) (GradedArrow.send (w.app z) f) =
      GradedArrow.pair (GradedArrow.send (w.app x) u) (GradedArrow.send (w.app y) v) := by
  rw [← GradedArrow.send_comp, w.split, GradedArrow.send_comp, s, GradedArrow.send_tensor]

lemma send_split_one {x y z : J} {p : z ⟶ x} {q : z ⟶ y} {c : Cuts p q}
    (w : F ⟶ G) {f : GradedArrow (F.obj z)} {u : GradedArrow (F.obj x)} {v}
    (s : GradedArrow.send (F.split c) f = GradedArrow.pair u (GradedArrow.one _ v)) :
    GradedArrow.send (G.split c) (GradedArrow.send (w.app z) f) =
      GradedArrow.pair (GradedArrow.send (w.app x) u) (GradedArrow.one _ ((w.app y).obj v)) := by
  rw [send_split w s, GradedArrow.send_one]

lemma send_pack {x y : J} {p : x ⟶ y} (w : F ⟶ G) (h : Active p)
    (f : GradedArrow (F.obj x)) :
    GradedArrow.send (w.app y) (GradedArrow.send (F.map h) f) =
    GradedArrow.send (G.map h) (GradedArrow.send (w.app x) f) := by
  rw [← GradedArrow.send_comp, w.natural, GradedArrow.send_comp]

end

lemma intermediate_segal {W : FramedDiagram h Y} (t : ComparisonSpan W) (s : W.Segal) :
    t.B.Segal := by
  intro x y z p q c
  rw [← WeakEq.left (WeakEq.tensor (t.main_we _) (t.main_we _)), ← t.main.split]
  exact WeakEq.comp (t.main_we _) (s c)

namespace ComposablePair
variable (s : ComposablePair h Y P)

section
variable {W : FramedDiagram h Y} (t : ComparisonSpan W) (d : s.Input t)

abbrev innerPointedHom := ((singletonTest s.leftColor).evalDiagram t.B).PointedHom (s.first t d)

abbrev outerCospan := (outerOrderedHeights P).cospan s.rightColor

/-- Candidate middle arrow. -/
structure LiftsInnerHom (m : s.innerPointedHom t d) (g : GradedArrow (t.B.obj s.triple)) :
    Prop where
  src : g.src = (t.B.map s.active_insertUnit).obj (s.second t d)
  tgt : g.tgt = (t.B.map s.active_contractInner).obj d
  split : GradedArrow.send (t.B.split s.triple_cuts) g =
    GradedArrow.pair (gradedArrow m) (GradedArrow.one _ (s.second t d))

lemma split_insertUnit (d : (t.B.obj s.outerPair).Obj) :
    (t.B.split s.triple_cuts).obj ((t.B.map s.active_insertUnit).obj d) =
    (((singletonTest s.leftColor).evalDiagram t.B).basepoint, d) := by
  have k := t.B.natural s.drop_cuts s.triple_cuts s.active_insertUnit
    (singletonTest s.leftColor).pointMap_active (.id _) s.openTripleLift.projectInner
    (s.openTripleLift.projectOuter.trans (comp_id _).symm)
  rw [SplitDiagram.map_id] at k
  refine (DGCat.obj_congr k d).trans ?_
  exact congrArg ((t.B.map (singletonTest s.leftColor).pointMap_active ⊗ₘ 𝟙 _).obj)
    (split_cons_obj s.drop_cuts (singletonTest s.leftColor).emptyBase d)

lemma split_contractInner :
    (t.B.split s.triple_cuts).obj ((t.B.map s.active_contractInner).obj d) =
    (((singletonTest s.leftColor).evalDiagram t.B).arrow.obj (s.first t d), s.second t d) := by
  have k := t.B.natural s.doubled_cuts s.triple_cuts s.active_contractInner
    (singletonTest s.leftColor).active (.id _) s.closeTripleLift.projectInner
    (s.closeTripleLift.projectOuter.trans (comp_id _).symm)
  rw [SplitDiagram.map_id] at k
  exact DGCat.obj_congr k d

lemma liftsInnerHom (seg : t.B.Segal) (m : s.innerPointedHom t d) :
    ∃ g, s.LiftsInnerHom t d m g := by
  obtain ⟨g, h⟩ := GradedArrow.send_surj (seg s.triple_cuts).1
    (GradedArrow.pair (gradedArrow m) (GradedArrow.one _ (s.second t d)))
    (s.split_insertUnit t _) (s.split_contractInner t d)
  exact ⟨gradedArrow g, rfl, rfl, h⟩

abbrev targetUnit := MirrorComparison.singleton (boundaryColor Y s.i (.unit s.right.tgt))

abbrev packed (g : GradedArrow (t.B.obj s.triple)) : GradedArrow (t.B.obj s.targetUnit) :=
  GradedArrow.send (t.B.map s.active_contractTriple) g

namespace LiftsInnerHom
variable {s t d} {m : s.innerPointedHom t d} {g} (k : s.LiftsInnerHom t d m g)
include k

lemma packed_src : (s.packed t g).src =
    (s.outerCospan.evalDiagram t.B).arrow.obj (s.second t d) :=
  (congrArg (t.B.map s.active_contractTriple).obj k.src).trans
    (DGCat.obj_congr (ReflectedComposition.map_chain t.B (c := s.outerCospan.active)
          s.contractTriple_insertUnit) _)

lemma packed_tgt : (s.packed t g).tgt =
    ((singletonTest s.compositeColor).evalDiagram t.B).arrow.obj (s.compositeObj t d) := by
  refine (congrArg (t.B.map s.active_contractTriple).obj k.tgt).trans ?_
  have e :=
    t.B.map_comp ((doubleFunctor_preservesSlots _ _ _).active s.active)
      (singletonTest s.compositeColor).active
  exact DGCat.obj_congr ((ReflectedComposition.map_chain t.B s.contractTriple_contractInner).trans
      e) d

end LiftsInnerHom

end

private lemma unbundle {A B V N : DGCat}
    {b x} (m : GrassmannHomH A b x) (y : B.Obj) {u v w}
    (n : GrassmannHomH N u v) (o : GrassmannHomH N u w)
    (gap : V ⟶ A ⊗ B) (pack : V ⟶ N)
    (g : GradedArrow V) {src tgt} (l : g.src = src) (r : g.tgt = tgt)
    (split : GradedArrow.send gap g = GradedArrow.pair (gradedArrow m) (GradedArrow.one _ y))
    (triangle : GradedArrow.Triangle (gradedArrow n) (GradedArrow.send pack g) (gradedArrow o)) :
    ∃ (g : GrassmannHomH V src tgt) (r : GrassmannHomH N v w),
      HEq (GrassmannH.via gap g) (GrassmannH.pair m (GrassmannH.ident B y)) ∧
      HEq (GrassmannH.via pack g) r ∧ o = r ⋄ₕ n := by
  obtain ⟨g, rfl⟩ := GradedArrow.align g l r
  obtain ⟨r, e, h⟩ := triangle
  exact ⟨g, r, gradedArrow_heq (GrassmannH.via gap g)
    (GrassmannH.pair m (GrassmannH.ident B y) : GrassmannHomH (A ⊗ B) (b, y) (x, y)) split,
    gradedArrow_heq (GrassmannH.via pack g) r e.symm, GradedArrow.gradedArrow_inj h.symm⟩

variable [IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
  (t : ComparisonSpan (framedDiagram Y F)) (e : CupSystem r)
    (d : s.Input t)

abbrev cupB (p : P) :=
  GradedArrow.ofH (e.cup (secondValue s.rightColor t.main (s.second t d) p) outer)

abbrev cupC (p : P) :=
  GradedArrow.ofH (e.cup (secondValue s.compositeColor t.main (s.compositeObj t d) p) .half)

omit [IntervalOperations] in
private lemma reflect_triangle {A B : DGCat} {f g h : GradedArrow A} {u v : GradedArrow B}
    {i : A ⟶ B} (d : DGCat.QuasiFullyFaithful i)
    (a : f.src = h.src) (b : g.src = f.tgt) (c : g.tgt = h.tgt)
    (l : GradedArrow.send i f = u) (r : GradedArrow.send i h = v)
    (z : GradedArrow.Triangle u (GradedArrow.send i g) v) :
    GradedArrow.Triangle f g h :=
  GradedArrow.detect d a b c (by rw [l, r]; exact z)

omit [IntervalOperations] in
private lemma targetUnit_eq :
    let b := s.outerCospan.evalDiagram t.B
    let c := (singletonTest s.compositeColor).evalDiagram t.B
    (b.basepoint : (t.B.obj s.targetUnit).Obj) = c.basepoint :=
  let blank₀ : IsEmpty (Slot (emptyContext h Y P)) := ⟨Fin.elim0⟩
  Eq.trans (b := (t.B.map (unitArrow_a Y s.i s.right.tgt)).obj
      ((t.B.unit blank₀).inv.obj ())) rfl rfl

abbrev evaluateTarget (p : P) :=
  t.main.app s.targetUnit ≫ evaluateSingleton (boundaryColor Y s.i (.unit s.right.tgt)) F p

def CupTriangle (p : P) : Prop :=
  MirrorPair s.rightColor t.main (s.second t d) →
  MirrorPair s.compositeColor t.main (s.compositeObj t d) →
  ∀ m, RealizesCup t e s.leftColor (s.first t d) m →
  ∀ g, s.LiftsInnerHom t d m g →
    GradedArrow.Triangle (s.cupB t e d p)
      (GradedArrow.send (s.evaluateTarget t p) (s.packed t g))
      (s.cupC t e d p)

variable {s t e d}

lemma CupTriangle.projectOuter (hf : IsLocal F) {p : P} (probe : s.CupTriangle t e d p)
    {m} (hm : RealizesCup t e s.leftColor (s.first t d) m) {g} (k : s.LiftsInnerHom t d m g)
    (b : MirrorPair s.rightColor t.main (s.second t d))
    {n} (hn : ReflectedComposition.RepresentsCup t e (outerOrderedHeights P) s.rightColor
        (s.second t d) n)
    {o} (ho : RealizesCup t e s.compositeColor (s.compositeObj t d) o) :
    GradedArrow.Triangle (A := t.B.obj s.targetUnit) (gradedArrow n) (s.packed t g)
      (gradedArrow o) :=
  reflect_triangle (i := s.evaluateTarget t p) (evaluate_we hf t s.compositeColor p).1
    (s.targetUnit_eq t) k.packed_src k.packed_tgt
    (hn p) (ho.representsCup hf p) (probe b ho.1 m hm g k)

lemma CupTriangle.erase (hf : IsLocal F) {p : P} (probe : s.CupTriangle t e d p)
    {m} (hm : RealizesCup t e s.leftColor (s.first t d) m) {g} (k : s.LiftsInnerHom t d m g)
    {n} (hn : RealizesCup t e s.rightColor (s.second t d) n)
    {o} (ho : RealizesCup t e s.compositeColor (s.compositeObj t d) o) :
    GradedArrow.Triangle (gradedArrow (output t s.rightColor (s.second t d) n))
      (GradedArrow.send ((below.obj t.E).map s.active_contractTriple)
          (GradedArrow.send (t.forgetMap.app s.triple) g))
      (gradedArrow (output t s.compositeColor (s.compositeObj t d) o)) := by
  obtain ⟨_, l⟩ := representsCup_exists t e (outerOrderedHeights P) s.rightColor (s.second t d) hn.1
  rw [gradedArrow_output, gradedArrow_output, ← send_pack]
  erw [erase_representsCup t s.rightColor e hf hn.1 _ _ (hn.representsCup hf) l]
  exact (probe.projectOuter hf hm k hn.1 l ho).send _

variable (s t e)

lemma balanced (hf : IsLocal F) (p : P) (test : ∀ d, s.CupTriangle t e d p) :
    Balanced t e s.fixedFactorization := by
  intro d da db dc Q b c m n o hm hn ho
  have seg := intermediate_segal t (hf.labelledDiagram.segal.pull _)
  obtain ⟨g, k⟩ := s.liftsInnerHom t d seg m
  refine unbundle (output t s.leftColor da m) b (output t s.rightColor db n)
    (output t s.compositeColor dc o)
    (Q.split s.fixedFactorization.cuts) (Q.map s.fixedFactorization.active_pack)
    (GradedArrow.send (t.forgetMap.app s.triple) g) ?_ ?_ ?_
    ((test d).erase hf hm k hn ho)
  · exact (congrArg (t.forgetMap.app s.triple).obj k.src).trans
      (DGCat.obj_congr (t.forgetMap.natural s.active_insertUnit) _)
  · exact (congrArg (t.forgetMap.app s.triple).obj k.tgt).trans
      (DGCat.obj_congr (t.forgetMap.natural s.active_contractInner) d)
  · exact (send_split_one t.forgetMap k.split).trans
      (congrArg (GradedArrow.pair · _) (gradedArrow_output t s.leftColor da m).symm)

end ComposablePair

section
variable {F : GlobalDiagram h} (t : ComparisonSpan (framedDiagram Y F))
variable {x y z : SpacedBoundaries h Y}

lemma label_split {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    (d : (t.B.obj x).Obj) :
    (label t y ((t.B.split c).obj d).1, label t z ((t.B.split c).obj d).2) =
      (mapLabels p (label t x d), mapLabels q (label t x d)) :=
  (DGCat.obj_congr (t.main.split c) d).symm

/-- Positive piece of a doubled label. -/
abbrev positiveLabel {x : SpacedBoundaries h Y} (d : (t.B.obj ((doubleFunctor _ _ _).obj x)).Obj) :=
  mapLabels (positiveProjection.app x) (label t _ d)

lemma positiveLabel_mapLabels (p : x ⟶ y) {d d'}
    (e : label t _ d' = mapLabels ((doubleFunctor _ _ _).map p) (label t _ d)) :
    positiveLabel t d' = mapLabels p (positiveLabel t d) := by
  unfold positiveLabel
  rw [e, ← mapLabels_comp, ← mapLabels_comp, positiveProjection.naturality]
  rfl

lemma realization_positiveLabel (a : LaneColor h Y P) (d) (p : P) :
    firstValue a t.main d p =
    (positiveLabel t (x := MirrorComparison.singleton a) d (0 : Fin 1)).get p := by
  change _ = ((mapLabels (slice (singletonTest a).src (1 : Fin 2)) _ _).get p)
  erw [mapLabels_slice]; rfl

lemma realization_mapLabels (a : LaneColor h Y P) (q : x ⟶ MirrorComparison.singleton a) {d d'}
    (e : label t _ d' = mapLabels ((doubleFunctor _ _ _).map q) (label t _ d)) (p : P) :
    firstValue a t.main d' p = (mapLabels q (positiveLabel t d) (0 : Fin 1)).get p := by
  rw [realization_positiveLabel, positiveLabel_mapLabels t q e]

lemma realization_slice (x : SpacedBoundaries h Y) (i : Pos x) {d d'}
    (e : label t _ d' = mapLabels ((doubleFunctor _ _ _).map (slice x i)) (label t _ d))
    (p : x.base.unop) :
    firstValue (color x i) t.main d' p = (positiveLabel t d i).get p := by
  rw [realization_mapLabels t _ (slice x i) e, mapLabels_slice]

private lemma flip_view {Z : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Z}
    {x : DecoratedTangle e.rev.signature} {y : DecoratedTangle e.signature}
    (k : x.mirror = y) : x = y.mirror := by subst y; exact (mirror_mirror x).symm

lemma mirrored_underlying (a : LaneColor h Y P) {d}
    (k : MirrorPair a t.main d) (p : P) :
    secondValue a t.main d p = (firstValue a t.main d p).mirror :=
  flip_view (k p)

namespace ComposablePair
variable (s : ComposablePair h Y P)

lemma seam (p : P) :
    (s.leftColor.x.get p).tgt = (s.rightColor.x.get p).src :=
  congrArg (fun u => u.get p) s.joint

variable [IntervalOperations]

lemma mapLabels_join (n : Labels s.both) (p : P) :
    (mapLabels s.join n (0 : Fin 1)).get p =
    CylinderReparam.concat ((n (0 : Fin 2)).get p) ((n (1 : Fin 2)).get p) (s.seam p) .half :=
  name_stack s.left s.right s.joint _ n p

variable (d : s.Input t) (p : P)

lemma realization_joint :
    firstValue s.compositeColor t.main (s.compositeObj t d) p =
    CylinderReparam.concat (firstValue s.leftColor t.main (s.first t d) p)
      (firstValue s.rightColor t.main (s.second t d) p) (s.seam p) .half := by
  have k := label_split t s.doubled_cuts d
  have a : firstValue s.leftColor t.main (s.first t d) p = _ :=
    realization_slice t s.both (0 : Fin 2) (congrArg Prod.fst k) p
  have b : firstValue s.rightColor t.main (s.second t d) p = _ :=
    realization_slice t s.both (1 : Fin 2) (congrArg Prod.snd k) p
  rw [a, b]
  exact (realization_mapLabels t s.compositeColor s.join
    (label_map t ((doubleFunctor_preservesSlots _ _ _).active s.active) d) p).trans (s.mapLabels_join _ _)

lemma underlying_joint (a : MirrorPair s.leftColor t.main (s.first t d))
    (b : MirrorPair s.rightColor t.main (s.second t d))
    (c : MirrorPair s.compositeColor t.main (s.compositeObj t d)) :
    secondValue s.compositeColor t.main (s.compositeObj t d) p =
    CylinderReparam.concat (secondValue s.rightColor t.main (s.second t d) p)
      (secondValue s.leftColor t.main (s.first t d) p) (s.seam p).symm .half := by
  rw [mirrored_underlying t _ c, mirrored_underlying t _ b, mirrored_underlying t _ a,
      realization_joint]
  exact mirror_halves ..

end ComposablePair
end

variable [IntervalOperations] {F : GlobalDiagram h} {r : Mirror F} (e : CupSystem r)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

omit [IntervalOperations] in
private lemma graded_castEndpoints {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    {x y x' y' : DecoratedTangle b} (u : x = x') (v : y = y') {s : CupSystem.Hom F x y} {g}
    (h : Morita.Homogeneous g s) :
    Morita.Homogeneous g (CupSystem.castEndpoints u v s) := by subst x' y'; exact h

lemma factorization_gradedArrow {Z : Manifold.Collars.OrientedManifold 2}
    {a b : Cylinder.Boundary h Z} (x : DecoratedTangle a.signature)
    (y : DecoratedTangle b.signature)
    (eq : a.tgt = b.src) :
    GradedArrow.Triangle (GradedArrow.ofH (e.cup x outer))
      (GradedArrow.send (push F (enclose x eq)) (GradedArrow.ofH (e.cup y .half)))
      (GradedArrow.ofH (e.cup (CylinderReparam.concat x y eq .half) .half)) := by
  rw [GradedArrow.send_ofH, e.quarter]
  erw [← GradedArrow.castEndpoints (enclose_constantDecoration x eq) (enclose_target x y eq)
    (CupSystem.mapHom (enclose x eq) (e.cup y .half))]
  exact GradedArrow.ofH_triangle (e.gr ..)
    (graded_castEndpoints _ _ ((mapH _).preservesDegree (e.gr ..)))

end

end OAI.Geometry.Skein.ReflectedComposition
