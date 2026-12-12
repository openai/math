import OAI.CategoryTheory.BigradedDG.Morita.PointCofiber
import OAI.CategoryTheory.DG.DerivedBimodule.BarTests
import OAI.CategoryTheory.DG.DerivedBimodule.DerivedSquares

/-!
The cofiber of the map representing a marked class is invariant under marked equivalence. It
measures the cofiber associated to a derived square.
-/

/-! Marks give residual classes, by left module cone of the regular on a representative. -/

namespace OAI.CategoryTheory.DG.DerivedBimodule.MarkCofiber

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory

variable {A B C : Morita.DGAlgebra}

def column (X : Morita.Bimodule A B) : Morita.LeftModule A :=
  Morita.Bimodule.fromLeft (X.underlying.left ()) (X.unital.b ())

abbrev freeModule (A : Morita.DGAlgebra) := column A.diagonal

abbrev unit (A) : (freeModule A).cohomology () () := A.diagonalUnit ()

section
variable {X : Morita.LeftModule A} (f g : freeModule A ⟶ X)

abbrev atUnit := f.app () () (A.id ())

abbrev mark := f.mapCohomology (unit A)

def primitiveOfEq (p : mark f = mark g) : Morita.Primitive 0 (atUnit f) (atUnit g) :=
  Morita.primitiveOfEq ((f.app () ()).preservesDegree (A.id_degree ()))
    ((g.app () ()).preservesDegree (A.id_degree ()))
    (cx := map_closed (f.app () ()) (A.id_closed ()))
    (cy := map_closed (g.app () ()) (A.id_closed ())) p

private lemma atUnit_mul (x : A.homComplex () ()) :
    (X.pairLeft () () ()).e x (atUnit f) = f.app () () x :=
  (f.underlying.left_natural () () () x (A.id ())).symm.trans (congrArg _ (A.comp_id _ _ _))

variable {f g} (t : Morita.Primitive 0 (atUnit f) (atUnit g))

private def shearHom :
    Hom (Cochain.twistedCone (f.app () ())) (Cochain.twistedCone (g.app () ())) where
  map := (LinearMap.fst ..).prod (((X.pairLeft () () ()).e.flip t.val).coprod LinearMap.id)
  preservesDegree d x h := by
    obtain ⟨a, b⟩ := (Cochain.twistedCone_G (f.app () ()) x).mp h
    refine (Cochain.twistedCone_G (g.app () ()) _).mpr ⟨a, Submodule.add_mem _ ?_ b⟩
    have e := (X.pairLeft () () ()).deg a t.degree
    rwa [zero_sub, ← sub_eq_add_neg, add_sub_cancel_right] at e
  comm x := by
    obtain ⟨a, b⟩ := x
    refine Prod.ext rfl ?_
    change (X.pairLeft () () ()).e ((A.homComplex () ()).d a) t.val +
      (f.app () () ((A.homComplex () ()).parity a) + (X.c () ()).d b) =
      g.app () () ((A.homComplex () ()).parity a) + (X.c () ()).d ((X.pairLeft () () ()).e a t.val + b)
    rw [map_add, Pairing.deriv, t.boundary, map_sub, atUnit_mul, atUnit_mul]
    abel

def shear : cofiber f ⟶ cofiber g :=
  leftHom (fun _ => shearHom t) (by
    rintro _ _ a ⟨b, c⟩
    refine Prod.ext rfl ?_
    change X.c () () at c
    show (X.pairLeft () () ()).e ((A.compPair () () ()).e a b) t.val + (X.pairLeft () () ()).e a c =
         (X.pairLeft () () ()).e a ((X.pairLeft () () ()).e b t.val + c)
    rw [map_add]
    exact congrArg (· + _) (X.underlying.assocLeft ..).symm)

def negPrimitive : Morita.Primitive 0 (atUnit g) (atUnit f) :=
  ⟨-t.val, Submodule.neg_mem _ t.degree, by rw [map_neg, t.boundary, neg_sub]⟩

private lemma shear_cancel (s : Morita.Primitive 0 (atUnit g) (atUnit f)) (k : s.val = -t.val) :
    shear t ≫ shear s = 𝟙 _ := by
  refine Morita.Bimodule.app_ext fun _ _ x => Prod.ext rfl ?_
  rcases x with ⟨a, b⟩
  change X.c () () at b
  change (X.pairLeft () () ()).e a s.val + ((X.pairLeft () () ()).e a t.val + b) = b
  rw [k, map_neg, neg_add_cancel_left]

instance : IsIso (shear t) :=
  ⟨shear (negPrimitive t), shear_cancel t _ rfl,
    shear_cancel (negPrimitive t) t (neg_neg t.val).symm⟩

lemma cofiber_eq_of_mark_eq (p : mark f = mark g) : (cofiber f).zeroMark = (cofiber g).zeroMark :=
  zeroMarkedClass_weakEq (WeakEq.iso (shear (primitiveOfEq f g p)))

end

section
variable {M N : Morita.Bimodule A B}

def columnMap (f : M ⟶ N) : column M ⟶ column N :=
  leftHom (fun _ => f.app _ ()) (f.underlying.left_natural ())

def classMap {x : M.cohomology () ()} (h : Morita.Homogeneous 0 x) : freeModule A ⟶ column M :=
  leftHom (Morita.Bimodule.colNT h).hom (Morita.Bimodule.colNT h).naturality

lemma classMap_mark {x : M.cohomology () ()} (h : Morita.Homogeneous 0 x) :
    mark (classMap h) = x :=
  (Morita.Bimodule.colNT_h h _ (A.one ())).trans (Morita.one_leftAction x)

abbrev classOfCofiber {x : M.cohomology () ()} (h : Morita.Homogeneous 0 x) :=
  (cofiber (classMap h)).zeroMark

lemma mark_comp {X Y : Morita.LeftModule A} (f : freeModule A ⟶ X) (g : X ⟶ Y) :
    mark (f ≫ g) = g.mapCohomology (mark f) := by
  unfold mark
  obtain ⟨_, _, e⟩ := ((freeModule A).c ..).surj (unit A)
  rw [← e]
  rfl

lemma invariant_of_quasi {x : M.cohomology () ()} {y : N.cohomology () ()}
    {f : Morita.BimoduleMap M N} (w : f.QuasiIso)
    (h : Morita.Homogeneous 0 x) (k : Morita.Homogeneous 0 y) (p : f.mapCohomology x = y) :
    classOfCofiber h = classOfCofiber k := by
  have q : WeakEq (columnMap f.asHom) := w
  exact (cofiber_post (f := classMap h) q).symm.trans (cofiber_eq_of_mark_eq (g := classMap k) (by
    rw [mark_comp, classMap_mark, classMap_mark];exact p))

lemma invariant_of_zigzag (z : Morita.DerivedEquivalence M N)
    {x : M.cohomology () ()} {y : N.cohomology () ()}
    (h : Morita.Homogeneous 0 x) (k : Morita.Homogeneous 0 y) (p : z.cohomMap x = y) :
    classOfCofiber h = classOfCofiber k := by
  induction z with
  | forward f q => rw [Morita.Zigzag.forward_cohomMap] at p; exact invariant_of_quasi (q rfl) h k p
  | backward f q =>
    rw [Morita.Zigzag.backward_cohomMap] at p
    exact (invariant_of_quasi q k h (by rw [← p, Morita.CohomologyMap.apply_inv])).symm
  | trans z v ih jh =>
    rw [Morita.Zigzag.trans_cohomMap] at p
    exact (ih h (z.cohomMap.map_degree h) rfl).trans (jh (z.cohomMap.map_degree h) k p)

end

def markCofiber (x : MarkedClass A B) : MarkedClass A BigradedDG.Morita.scalarAlgebra :=
  classOfCofiber x.rep.point_degree

lemma markCofiber_eq (P : Morita.PointedBimodule A B () ()) :
    markCofiber P.toPointedAlgebraHom = classOfCofiber P.point_degree := by
  obtain ⟨e⟩ := MarkedClass.eq_iff.mp P.toPointedAlgebraHom.rep_eq
  exact invariant_of_zigzag e.map _ _ e.map_point

lemma residual (P : Morita.PointedBimodule A B () ()) :
    markCofiber P.toPointedAlgebraHom = P.pointCofiber.zeroMark :=
  markCofiber_eq P

section

variable (P : Morita.PointedBimodule A B () ()) (Q : Morita.PointedBimodule B C () ())

lemma classMap_weakEq (p : Morita.Bimodule.RepresentsColumn P.point) :
    WeakEq (classMap P.point_degree) :=
  fun _ _ => p.colNT_quasi ()

abbrev barColumn := P.bimodule ⊚ freeModule B

def toBarColumn : freeModule A ⟶ barColumn P :=

  leftHom (Morita.Bimodule.colNT (P.point_degree.barPairing_zero (show Morita.Homogeneous 0 (unit B) from B.one_degree ()))).hom
    (Morita.Bimodule.colNT _).naturality

def barToColumn : P.bimodule ⊚ column Q.bimodule ⟶ column (P.comp Q).bimodule :=
  leftHom (fun _ => CochainMap.id _) (fun _ _ _ _ => rfl)

lemma barToColumn_weakEq : WeakEq (barToColumn P Q) :=
  fun _ _ => CochainMap.quasiIso_id _

lemma toBarColumn_mark : mark (toBarColumn P) = P.point ⋈ unit B :=
  classMap_mark (P.point_degree.barPairing_zero (show Morita.Homogeneous 0
        (unit B) from B.one_degree ()))

private lemma unit_corep (B : Morita.DGAlgebra) : Morita.Bimodule.RepresentsColumn (unit B) := by
  refine ⟨B.one_degree (), fun i => ?_⟩
  change Function.Bijective fun x : B.cohomHom () i => x ⋄ B.one ()
  rw [funext (fun x => Morita.cohomComp_id x)]
  exact Function.bijective_id

lemma toBarColumn_weakEq (p : Morita.Bimodule.RepresentsColumn P.point) :
    WeakEq (toBarColumn P) := by
  have core : Morita.Bimodule.RepresentsColumn (P.point ⋈ unit B) := by
    refine ⟨P.point_degree.barPairing_zero (show Morita.Homogeneous 0 (unit B) from B.one_degree
          ()), fun i => ?_⟩
    simp only [Morita.barPairing_leftAction]
    exact ((unit_corep B).barPairing_bij P.bimodule i).comp (p.bij i)
  exact fun _ _ => core.colNT_quasi ()

abbrev compositeMap :=
  toBarColumn P ≫ Morita.Bimodule.barMap (𝟙 P.bimodule) (classMap Q.point_degree)

private lemma push_classMap :
    (Morita.Bimodule.barMap (𝟙 P.bimodule) (classMap Q.point_degree)).mapCohomology
      (P.point ⋈ unit B) =
    P.point ⋈ (show (column Q.bimodule).cohomology () () from Q.point) := by
  refine (Morita.BimoduleMap.barMap_barPairing (Morita.BimoduleMap.id _)
      (classMap Q.point_degree) P.point (unit B)).trans ?_
  rw [Morita.BimoduleMap.id_h]
  exact congrArg (Morita.barPairing (Q := column Q.bimodule) P.point) (classMap_mark Q.point_degree)

private lemma square {X Y Z W : Cochain}
    (p : Pairing X Y Z) (q : Pairing X Y W) (f : Hom Z W)
    (h : ∀ x y, f (p.e x y) = q.e x y) (x y) :
    mapH f (p.H.e x y) = q.H.e x y := by
  obtain ⟨_, _, rfl⟩ := X.surj x
  obtain ⟨_, _, rfl⟩ := Y.surj y
  rw [Pairing.H_cl, Pairing.H_cl, mapH_cl]
  exact Cochain.cl_congr _ (h ..)

lemma compositeMap_mark : mark (compositeMap P Q ≫ barToColumn P Q) = (P.comp Q).point := by
  rw [mark_comp, compositeMap, mark_comp, toBarColumn_mark, push_classMap]
  exact square (P.bimodule.insertPair (column Q.bimodule) () () ())
    (P.bimodule.insertPair Q.bimodule () () ())
    ((barToColumn P Q).app () ()) (fun _ _ => rfl) P.point Q.point

lemma compositeMap_markCofiber_eq :
    markCofiber (P.toPointedAlgebraHom ⋈ₘ Q.toPointedAlgebraHom) =
      (cofiber (compositeMap P Q)).zeroMark := by
  rw [← MarkedClass.comp_eq, markCofiber_eq]
  exact (cofiber_eq_of_mark_eq (g := compositeMap P Q ≫ barToColumn P Q)
      ((classMap_mark (P.comp Q).point_degree).trans (compositeMap_mark P Q).symm)).trans
    (cofiber_post (barToColumn_weakEq P Q))

end

private lemma markCofiber_eq_post (P : Morita.PointedBimodule A B () ()) {z : MarkedClass B C}
    (hz : z.Corepresentable) :
    markCofiber (P.toPointedAlgebraHom ⋈ₘ z) = (cofiber (toBarColumn P)).zeroMark := by
  obtain ⟨Q, rfl, q⟩ := hz
  rw [compositeMap_markCofiber_eq]
  exact cofiber_post (Morita.Bimodule.barMap_weakEquiv (WeakEq.id _) (classMap_weakEq Q q))

lemma post (y : MarkedClass A B) {z : MarkedClass B C} (hz : z.Corepresentable) :
    markCofiber (y ⋈ₘ z) = markCofiber y := by
  induction y using MarkedClass.ind with |mk P =>
  rw [markCofiber_eq_post P hz, ← markCofiber_eq_post P (MarkedClass.Corepresentable.unit _),
      MarkedClass.compose_unit]

lemma pre {x : MarkedClass A B} (hx : x.Corepresentable) (y : MarkedClass B C) :
    markCofiber (x ⋈ₘ y) = x ⋈ₘ markCofiber y := by
  obtain ⟨P, rfl, p⟩ := hx
  induction y using MarkedClass.ind with |mk Q =>
  rw [compositeMap_markCofiber_eq, compositeMap, cofiber_pre (toBarColumn_weakEq P p),
      markCofiber_eq]
  exact (zeroMarkedClass_weakEq (Cofiber.prepend_weakEq P.bimodule _)).symm.trans
    (zeroMarkedClass_right P _)

end

end OAI.CategoryTheory.DG.DerivedBimodule.MarkCofiber

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {s t u v : ArrowDiagram Morita.DGAlgebra}

def graphModuleFunctor : ArrowDiagram Morita.DGAlgebra ⥤ AlgebraModule where
  obj s := ⟨s.obj 0, (graphModule s.run).underlying.left (), (graphModule s.run).unital.b ()⟩
  map k := ⟨k.app 0, fun _ => Morita.DGAlgebra.chainMap (k.app 1),
    fun x m => (graphModule_mapOver (ArrowDiagram.comm k)).left x m⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma homotopical_graphModuleFunctor : Homotopical graphModuleFunctor :=
  fun _ _ _ w => ⟨WeakEq.app w 0, fun _ => WeakEq.app w 1⟩

section Peel
variable {A B C : Morita.DGAlgebra} {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C}
  {R : Morita.Bimodule A C}

private def column (R : Morita.Bimodule A C) :=
  Morita.Bimodule.fromLeft (R.underlying.left ()) (R.unital.b ())

private def restrictToColumn (d : Morita.BalancedPairing P Q R) :
    Morita.BalancedPairing P (column Q) (column R) where
  pairing i j _ := d.pairing i j ()
  balance i j j' _ := d.balance i j j' ()
  left i i' j _ := d.left i i' j ()
  right i j _ _ x y b := by
    change ℂ at b
    exact map_smul ((d.pairing i j ()).e x) b y

private lemma augmentation_quasi_iff (d : Morita.BalancedPairing P Q R) :
    WeakEq d.barMap.asHom ↔ ((d.pair () ()).augment).QuasiIso :=
  ⟨fun h => h () (), fun h _ _ => h⟩

private lemma restrictToColumn_pair (d : Morita.BalancedPairing P Q R) :
    (restrictToColumn d).pair () () = d.pair () () := rfl

private lemma restrictToColumn_weakEq (d : Morita.BalancedPairing P Q R)
    (w : WeakEq d.barMap.asHom) :
    WeakEq (restrictToColumn d).barMap.asHom := by
  rw [augmentation_quasi_iff, restrictToColumn_pair]
  exact (augmentation_quasi_iff d).mp w

end Peel

lemma cocartesian_graphModuleFunctor {k : s ⟶ t} (h : TwoSidedBaseChange (ArrowDiagram.comm k)) :
    IsCocartesian (graphModuleFunctor.map k) :=
  restrictToColumn_weakEq (barAugmentation (ArrowDiagram.comm k)) h.1

def squareCofiber (k : s ⟶ t) : MarkedClass (t.obj 0) BigradedDG.Morita.scalarAlgebra :=
  (extensionCofiber (graphModuleFunctor.map k)).zeroMark

lemma squareCofiber_pre {k : s ⟶ t} (h : TwoSidedBaseChange (ArrowDiagram.comm k)) (l : t ⟶ u) :
    squareCofiber (k ≫ l) = squareCofiber l :=
  (cocartesian_graphModuleFunctor h).pre (graphModuleFunctor.map l)

lemma squareCofiber_post (k : s ⟶ t) {l : t ⟶ u} (h : TwoSidedBaseChange (ArrowDiagram.comm l)) :
    squareCofiber (k ≫ l) = adjointClass (ho (l.app 0)) ⋈ₘ squareCofiber k :=
  (cocartesian_graphModuleFunctor h).post (graphModuleFunctor.map k)

lemma pull_cancel {A B C : Morita.DGAlgebra} (e : Ho.of A ≅ Ho.of B) (x : MarkedClass B C) :
    adjointClass e.hom ⋈ₘ adjointClass e.inv ⋈ₘ x = x := by
  rw [← MarkedClass.assoc, ← adjointClass_comp, e.inv_hom_id, adjointClass_id,
      MarkedClass.unit_compose]

variable [HasCofModel Morita.DGAlgebra]

lemma squareCofiber_iso {s t : ArrowDiagram (ArrowDiagram Morita.DGAlgebra)}
    (i : Ho.of s ≅ Ho.of t) :
    squareCofiber t.run = adjointClass (hoEval 0 (hoEval 1 i.hom)) ⋈ₘ squareCofiber s.run := by
  induction i using iso_induct with
  | @arr s t f wf =>
    rw [WeakEq.isoHo_hom, hoEval_ho, hoEval_ho]
    exact extensionCofiber_square (f := graphModuleFunctor.map s.run)
      (f' := graphModuleFunctor.map t.run)
      (i := graphModuleFunctor.map (f.app 0)) (j := graphModuleFunctor.map (f.app 1))
      (by rw [← graphModuleFunctor.map_comp, ← graphModuleFunctor.map_comp, ArrowDiagram.comm])
      (cocartesian_weakEq (homotopical_graphModuleFunctor (WeakEq.app wf 0)))
      (cocartesian_weakEq (homotopical_graphModuleFunctor (WeakEq.app wf 1)))
  | symm f ih =>
    rw [ih]
    exact (pull_cancel (evalIso 0 (evalIso 1 f.symm)) _).symm
  | comp f g hf hg =>
    rw [hg, hf, Iso.trans_hom, HoAction.comp, HoAction.comp, adjointClass_comp, MarkedClass.assoc]

lemma squareCofiber_side {k : s ⟶ t} {l : u ⟶ v} (e : ArrowIso (ho k) (ho l)) :
    squareCofiber l = adjointClass (hoEval 0 e.right.hom) ⋈ₘ squareCofiber k := by
  obtain ⟨i, _, h⟩ := ArrowIso.liftIso (s := arrowDiagram k) (t := arrowDiagram l) e
  rw [← h]
  exact squareCofiber_iso i

private lemma exists_derivedSquareCofiber (d : DerivedHom s t) :
    ∃ x : MarkedClass (t.obj 0) Morita.scalarAlgebra, ∀ {u v : ArrowDiagram Morita.DGAlgebra}
      {l : u ⟶ v} (e : ArrowIso d (ho l)),
      x = adjointClass (hoEval 0 e.right.inv) ⋈ₘ squareCofiber l := by
  obtain ⟨_, _, k, ⟨q⟩⟩ := strict_arrow d
  refine ⟨adjointClass (hoEval 0 q.right.inv) ⋈ₘ squareCofiber k, ?_⟩
  intro u v l e
  rw [squareCofiber_side (q.symm.trans e), ← MarkedClass.assoc, ← adjointClass_comp,
      ← HoAction.comp]
  change _ = adjointClass (hoEval 0 ((q.right.inv ≫ e.right.hom) ≫ e.right.inv)) ⋈ₘ _
  rw [Category.assoc, e.right.hom_inv_id, Category.comp_id]

def derivedSquareCofiber (d : DerivedHom s t) : MarkedClass (t.obj 0) BigradedDG.Morita.scalarAlgebra :=
  (exists_derivedSquareCofiber d).choose

lemma derivedSquareCofiber_eq {d : DerivedHom s t} {k : u ⟶ v} (e : ArrowIso d (ho k)) :
    derivedSquareCofiber d = adjointClass (hoEval 0 e.right.inv) ⋈ₘ squareCofiber k :=
  (exists_derivedSquareCofiber d).choose_spec e

lemma derivedSquareCofiber_ho (k : s ⟶ t) :
    derivedSquareCofiber (ho k) = squareCofiber k := by
  rw [derivedSquareCofiber_eq (ArrowIso.refl _)]
  change adjointClass (hoEval 0 (𝟙 _)) ⋈ₘ _ = _
  rw [HoAction.id, adjointClass_id, MarkedClass.unit_compose]

lemma derivedSquareCofiber_pre {d : DerivedHom s t} (h : ArrowBaseChange d) (g : DerivedHom t u) :
    derivedSquareCofiber (d ≫ g) = derivedSquareCofiber g := by
  obtain ⟨_, _, _, k, l, i, j, w, a, b⟩ := strict_pair d g
  let e : ArrowIso (d ≫ g) (ho (k ≫ l)) :=
    ⟨i, w, by rw [Category.assoc, b, ← Category.assoc, a, Category.assoc, ho_comp]⟩
  rw [derivedSquareCofiber_eq e, derivedSquareCofiber_eq (⟨j, w, b⟩ : ArrowIso g (ho l)),
    squareCofiber_pre (h k ⟨i, j, a⟩)]

lemma derivedSquareCofiber_post (d : DerivedHom s t) {g : DerivedHom t u} (h : ArrowBaseChange g) :
    derivedSquareCofiber (d ≫ g) = adjointClass (hoEval 0 g) ⋈ₘ derivedSquareCofiber d := by
  obtain ⟨_, _, _, k, l, i, j, w, a, b⟩ := strict_pair d g
  let e : ArrowIso (d ≫ g) (ho (k ≫ l)) :=
    ⟨i, w, by rw [Category.assoc, b, ← Category.assoc, a, Category.assoc, ho_comp]⟩
  rw [derivedSquareCofiber_eq e, derivedSquareCofiber_eq (⟨i, j, a⟩ : ArrowIso d (ho k)),
    squareCofiber_post k (h l ⟨j, w, b⟩), ← hoEval_ho]
  have c : j.inv ≫ g = ho l ≫ w.inv := by
    rw [← cancel_mono w.hom, Category.assoc, b, j.inv_hom_id_assoc,
      Category.assoc, w.inv_hom_id, Category.comp_id]
  simp only [← MarkedClass.assoc, ← adjointClass_comp, ← HoAction.comp]
  exact congrArg (fun z => adjointClass (hoEval 0 z) ⋈ₘ squareCofiber k) c.symm

lemma derivedSquareCofiber_across {d : DerivedHom s t} {d' : DerivedHom u v}
    {i : DerivedHom s u} {j : DerivedHom t v} (h : d ≫ j = i ≫ d')
    (hi : ArrowBaseChange i) (hj : ArrowBaseChange j) :
    derivedSquareCofiber d' = adjointClass (hoEval 0 j) ⋈ₘ derivedSquareCofiber d := by
  rw [← derivedSquareCofiber_pre hi d', ← h, derivedSquareCofiber_post d hj]

lemma derivedSquareCofiber_side {d : DerivedHom s t} {d' : DerivedHom u v}
    (e : ArrowIso d d') :
    derivedSquareCofiber d' = adjointClass (hoEval 0 e.right.hom) ⋈ₘ derivedSquareCofiber d :=
  derivedSquareCofiber_across e.comm (ArrowBaseChange.iso _) (ArrowBaseChange.iso _)

end

end OAI.CategoryTheory.DG.DerivedBimodule

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {A B C : Morita.DGAlgebra}

private def toGraphColumn (f : A ⟶ B) :
    MarkCofiber.freeModule A ⟶ MarkCofiber.column
      (Morita.toQuasiFunctor f).pointedBimodule.bimodule :=
  leftHom (fun _ => Morita.DGAlgebra.chainMap f) (fun _ _ x y => on_mu f x y)

private lemma toGraphColumn_mark (f : A ⟶ B) :
    MarkCofiber.mark (toGraphColumn f) = (Morita.toQuasiFunctor f).pointedBimodule.point :=
  Cochain.cl_congr _ (on_one f)

private lemma markCofiber_graph (f : A ⟶ B) :
    MarkCofiber.markCofiber (graphClass (ho f)) = (cofiber (toGraphColumn f)).zeroMark := by
  rw [graphClass_ho, MarkCofiber.markCofiber_eq]
  exact MarkCofiber.cofiber_eq_of_mark_eq ((MarkCofiber.classMap_mark _).trans
      (toGraphColumn_mark f).symm)

section

private abbrev algebraModule (A : Morita.DGAlgebra)
    (M : DGModule (Morita.DGAlgebra.asCategory.obj A)) :
    AlgebraModule := ⟨A, M⟩

variable {M N : DGModule (Morita.DGAlgebra.asCategory.obj A)}

private def verticalModuleMap (f : M ⟶ N) : algebraModule A M ⟶ algebraModule A N :=
  ⟨𝟙 A, f⟩

private def moduleMap (f : M ⟶ N) : module (algebraModule A M) ⟶ module (algebraModule A N) :=
  (moduleMapOver (verticalModuleMap f)).cut.asHom

private lemma extensionCofiber_verticalModuleMap (f : M ⟶ N) :
    (extensionCofiber (verticalModuleMap f)).zeroMark =
      (cofiber (moduleMap (M := M) (N := N) f)).zeroMark := by
  have e :
      extensionMap (verticalModuleMap f) = (module (algebraModule A M)).leftAug.asHom ≫
        moduleMap (M := M) (N := N) f :=
    (extensionMap_factor (verticalModuleMap f)).trans (Morita.Bimodule.leftAug_naturality (moduleMap (M := M) (N := N) f))
  rw [extensionCofiber, e, cofiber_pre (module (algebraModule A M)).leftAug_quasi.weakEquiv]

end

variable {s t : ArrowDiagram Morita.DGAlgebra}

private def postcomposeSquare (s : ArrowDiagram Morita.DGAlgebra) (f : s.obj 1 ⟶ C) :
    s ⟶ arrowDiagram (s.run ≫ f) :=
  ArrowDiagram.homMk (𝟙 _) f rfl

lemma zeroMarkedClass_restrict (M : Morita.LeftModule B) (f : A ⟶ B) :
    (M.resL f).zeroMark = graphClass (ho f) ⋈ₘ M.zeroMark :=
  markedClass_resL ⟨M, 0, Morita.Homogeneous.zero⟩ f

private lemma squareCofiber_postcomposeSquare (s : ArrowDiagram Morita.DGAlgebra)
    (f : s.obj 1 ⟶ C) :
    squareCofiber (postcomposeSquare s f) = graphClass (ho s.run) ⋈ₘ MarkCofiber.markCofiber
      (graphClass (ho f)) := by
  rw [markCofiber_graph, ← zeroMarkedClass_restrict]
  exact extensionCofiber_verticalModuleMap (A := s.obj 0) (M := (graphModuleFunctor.obj s).rep)
    (N := (graphModuleFunctor.obj (arrowDiagram (s.run ≫ f))).rep)
    (graphModuleFunctor.map (postcomposeSquare s f)).hom

lemma squareCofiber_eq_markCofiber (k : s ⟶ t) (w : WeakEq (k.app 0)) :
    squareCofiber k = adjointClass (ho (k.app 0)) ⋈ₘ graphClass
      (ho s.run) ⋈ₘ MarkCofiber.markCofiber (graphClass (ho (k.app 1))) := by
  let r : arrowDiagram (s.run ≫ k.app 1) ⟶ t :=
    ArrowDiagram.homMk (k.app 0) (𝟙 _) (ArrowDiagram.comm k)
  have b : TwoSidedBaseChange (ArrowDiagram.comm r) :=
    TwoSidedBaseChange.vert w (WeakEq.id _) _
  have e : postcomposeSquare s (k.app 1) ≫ r = k := by
    apply NatTrans.ext
    funext i
    fin_cases i <;> rfl
  exact (congrArg squareCofiber e.symm).trans
    ((squareCofiber_post _ b).trans (congrArg _ (squareCofiber_postcomposeSquare s _)))

end

end OAI.CategoryTheory.DG.DerivedBimodule

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {A B C D : Morita.DGAlgebra}

lemma markCofiber_side {f : DerivedHom A B} {g : DerivedHom C D} (e : ArrowIso f g) :
    MarkCofiber.markCofiber (graphClass f) = graphClass e.left.hom ⋈ₘ MarkCofiber.markCofiber
      (graphClass g) := by
  have t : (graphClass e.left.hom).Corepresentable := by
    simpa [iso_adjointClass] using corepresentable_adjointClass e.left.inv
  have u : (graphClass e.right.hom).Corepresentable := by
    simpa [iso_adjointClass] using corepresentable_adjointClass e.right.inv
  rw [← MarkCofiber.post (graphClass f) u, ← graphClass_comp, e.comm, graphClass_comp,
      MarkCofiber.pre t]

variable {s t : ArrowDiagram Morita.DGAlgebra}
variable {a : DerivedHom A B} {b : DerivedHom A C} {g : DerivedHom B D} {r : DerivedHom C D}
  {G : Morita.AlgebraMorphism B D}

lemma SquarePresentation.markCofiber_strict {k : s ⟶ t} (q : SquarePresentation a b g r (ho k))
    (w : WeakEq (k.app 0)) (hg : Represents g G) :
    squareCofiber k =
      adjointClass q.bot.left.hom ⋈ₘ adjointClass b ⋈ₘ graphClass a ⋈ₘ
        G.pointedBimodule.pointCofiber.zeroMark := by
  have h := markCofiber_side q.rightSide
  change MarkCofiber.markCofiber (graphClass g) = graphClass q.top.right.hom ⋈ₘ
    MarkCofiber.markCofiber (graphClass (hoEval 1 (ho k))) at h
  rw [hg.graphClass, MarkCofiber.residual, hoEval_ho] at h
  rw [h, ← MarkedClass.assoc (graphClass a), ← graphClass_comp, q.top.comm, graphClass_comp,
    ← MarkedClass.assoc (adjointClass q.bot.left.hom), ← adjointClass_comp, q.left, adjointClass_comp,
    hoEval_ho, MarkedClass.assoc, MarkedClass.assoc, ← MarkedClass.assoc (adjointClass q.top.left.hom),
    adjoint_graph_of_iso, MarkedClass.unit_compose]
  exact squareCofiber_eq_markCofiber k w

end

end OAI.CategoryTheory.DG.DerivedBimodule
