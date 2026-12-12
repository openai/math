import OAI.CategoryTheory.BigradedDG.Morita.CounitCriterion
import OAI.CategoryTheory.DG.MarkedBimodule.Basic
import OAI.CategoryTheory.DG.MarkedComparison

/-!
A pointed quasi-equivalence gives an invertible marked graph. Passage to the opposite exchanges the
directions of marked bimodules.
-/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory DG DG.GrassmannH DG.MarkedBimodule

variable {I J : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {P Q : BigradedDG.Morita.Bimodule A B}
    {i : I} {j : J} {f : I → J}

namespace BigradedDG.Morita.Zigzag

variable {e : Bool}

def grassmannMap (z : Zigzag e P Q) : P.grassmannH i j → Q.grassmannH i j :=
  GrassmannH.map z.cohomMap

lemma grassmannMap_plain (z : Zigzag e P Q) (x : P.cohomology i j) :
    z.grassmannMap (pure x) = pure (z.cohomMap x) := map_pure ..

lemma grassmannMap_derivedHom (z : Zigzag e P Q) (x : P.grassmannH i j) :
    z.derivedHom.mapGrassmannH x = z.grassmannMap x :=
  Grassmann.ext fun _ => z.derivedHom_cohomology _

lemma upgrade_grassmannMap (z : Zigzag e P Q) (b) (x : P.grassmannH i j) :
    (z.upgrade b).grassmannMap x = z.grassmannMap x :=
  Grassmann.ext fun r => z.upgrade_cohomMap b (Grassmann.coeff r x)

end BigradedDG.Morita.Zigzag

namespace DG.MarkedBimodule
variable {S : Type*} {X Y Z : PointedDGCat S} {U V : MarkedBimodule X Y}

lemma ofDerivedEquiv (z : BigradedDG.Morita.DerivedEquivalence U.bimodule V.bimodule)
    (h : ∀ s, z.grassmannMap (U.mark s) = V.mark s) :
    U ≈ₛ V :=
  ⟨z.derivedIso, fun s => (z.grassmannMap_derivedHom _).trans (h s)⟩

lemma ofDerivedMap {e : Bool}
    {u v : BigradedDG.Morita.Bimodule X.dg Y.dg} (z : BigradedDG.Morita.Zigzag e u v)
    (x : ∀ s, u.grassmannH (X.mark s) (Y.mark s))
    (y : ∀ s, v.grassmannH (X.mark s) (Y.mark s))
    (b : ∀ i j, Function.Bijective (z.cohomMap (i := i) (j := j)))
    (h : ∀ s, z.grassmannMap (x s) = y s) :
    mk (X := X) (Y := Y) u x ≈ₛ mk v y :=
  ofDerivedEquiv (z.upgrade b) fun s => (z.upgrade_grassmannMap b (x s)).trans (h s)

lemma DerivedIso.exists_derivedEquiv (h : U ≈ₛ V) :
    ∃ z : BigradedDG.Morita.DerivedEquivalence U.bimodule V.bimodule, ∀ s,
      z.grassmannMap (U.mark s) = V.mark s := by
  let f := h.iso.hom
  have b (i j) : Function.Bijective ((DerivedHom.zigzag f).cohomMap (i := i) (j := j)) := by
    rw [funext (DerivedHom.zigzag_h f)]
    exact DerivedHom.fiberH_bijective f i j
  use (DerivedHom.zigzag f).upgrade b
  intro s
  rw [BigradedDG.Morita.Zigzag.upgrade_grassmannMap,
      ← BigradedDG.Morita.Zigzag.grassmannMap_derivedHom, DerivedHom.zigzag_ho]
  exact h.iso_mark s

def DerivedIso.derivedEquiv (h : U ≈ₛ V) :
    BigradedDG.Morita.DerivedEquivalence U.bimodule V.bimodule :=
  h.exists_derivedEquiv.choose

lemma DerivedIso.derivedEquiv_mark (h : U ≈ₛ V) (s) :
    h.derivedEquiv.grassmannMap (U.mark s) = V.mark s :=
  h.exists_derivedEquiv.choose_spec s

structure IsEquivalence (U : MarkedBimodule X Y) : Prop where
  pureMarks : U.PureMarks
  exists_pureMarks : ∃ P : MarkedBimodule Y X, P.PureMarks ∧ U ◆ₛ P ≈ₛ id X ∧ P ◆ₛ U ≈ₛ id Y

noncomputable section
variable (g : IsEquivalence U)

def IsEquivalence.inversePair : InversePair X Y :=
  ⟨U, g.exists_pureMarks.choose, g.exists_pureMarks.choose_spec.2.1,
      g.exists_pureMarks.choose_spec.2.2⟩

def IsEquivalence.inv := g.inversePair.inv

lemma IsEquivalence.hom_inv : U ◆ₛ g.inv ≈ₛ id X := g.inversePair.hom_inv

lemma IsEquivalence.inv_hom : g.inv ◆ₛ U ≈ₛ id Y := g.inversePair.inv_hom

lemma IsEquivalence.inv_pureMarks : g.inv.PureMarks := g.exists_pureMarks.choose_spec.1

lemma DerivedIso.isEquivalence (h : U ≈ₛ V) (g : IsEquivalence U) : IsEquivalence V :=
  ⟨h.pureMarks g.pureMarks, _, g.inv_pureMarks, (h.symm.comp_right _).trans g.hom_inv,
    (h.symm.comp_left _).trans g.inv_hom⟩

lemma PureMarks.reindex {T : Type*} (h : PureMarks U) (r : T → S) : PureMarks (U.reindex r) :=
  fun t => h (r t)

lemma reindex_comp {T : Type*} (U : MarkedBimodule X Y) (V : MarkedBimodule Y Z) (r : T → S) :
    (U ◆ₛ V).reindex r = U.reindex r ◆ₛ V.reindex r := rfl

lemma InversePair.isEquivalence (e : InversePair X Y) (he : e.hom.PureMarks)
    (hd : e.inv.PureMarks) :
    IsEquivalence e.hom :=
  ⟨he, _, hd, e.hom_inv, e.inv_hom⟩

lemma IsEquivalence.comp {R : MarkedBimodule Y Z} (g : IsEquivalence U) (h : IsEquivalence R) :
    IsEquivalence (U ◆ₛ R) :=
  (g.inversePair.trans h.inversePair).isEquivalence (g.pureMarks.comp h.pureMarks)
    (h.inv_pureMarks.comp g.inv_pureMarks)

lemma IsEquivalence.universalLeft (g : IsEquivalence U) : U.UniversalLeft :=
  g.inversePair.universalLeft

end

lemma DerivedIso.cancelRight {U : MarkedBimodule X Y} {V : MarkedBimodule Y X}
    (h : U ◆ₛ V ≈ₛ id X) (R : MarkedBimodule Z X) :
    (R ◆ₛ U) ◆ₛ V ≈ₛ R :=
  (assoc ..).trans ((h.comp_left _).trans (comp_id R))

lemma IsEquivalence.cancel_left {R R' : MarkedBimodule Y Z}
    (g : IsEquivalence U) (h : U ◆ₛ R ≈ₛ U ◆ₛ R') : R ≈ₛ R' :=
  (g.inv_hom.cancelLeft R).symm.trans ((h.comp_left _).trans (g.inv_hom.cancelLeft R'))

lemma IsEquivalence.cancel_right {R R' : MarkedBimodule Z X}
    (g : IsEquivalence U) (h : R ◆ₛ U ≈ₛ R' ◆ₛ U) : R ≈ₛ R' :=
  (g.hom_inv.cancelRight R).symm.trans ((h.comp_right _).trans (g.hom_inv.cancelRight R'))

end DG.MarkedBimodule

namespace BigradedDG.Morita.RightAdjoint

variable {F : QuasiFunctor A B f} (r : RightAdjoint F)
    {S : Type*} (a : S → I)

def basedMap : MarkedBimodule ⟨B.toCategory, f ∘ a⟩ ⟨A.toCategory, a⟩ :=
  ⟨r.bimodule, fun s => pure (r.generator (a s))⟩

lemma basedMap_clean : (r.basedMap a).PureMarks :=
  fun _ => pure_spec (r.generator_gr _)

lemma unit_sp (i : I) :
    r.unit.grassmannMap (pure (A.diagonalUnit i)) = F.grassmannMark i ⋈ₕ pure (r.generator i) := by
  rw [Zigzag.grassmannMap_plain, unit_point, QuasiFunctor.grassmannMark_barPairing, map_pure]; rfl

lemma basedMap_first (ff : F.FullyFaithful) :
    F.markedBimodule a ◆ₛ r.basedMap a ≈ₛ MarkedBimodule.id _ :=
  DerivedIso.symm <| ofDerivedMap (X:=⟨A.toCategory,a⟩) (Y:=⟨A.toCategory,a⟩) r.unit
    (fun s => pure (A.diagonalUnit (a s)))
    (fun s => F.grassmannMark (a s) ⋈ₕ pure (r.generator (a s)))
    (r.unit_bij ff)
    (fun _ => r.unit_sp _)

lemma counit_sp (i : I) :
    r.counit.grassmannMap (pure (r.generator i) ⋈ₕ F.grassmannMark i) =
      pure (B.diagonalUnit (f i)) := by
  change r.counit.grassmannMap (post _ (pure _) (pure _)) = _
  rw [post_pure_right _ _ (F.degree_mark i), map_pure, Zigzag.grassmannMap_plain]
  exact congrArg pure (r.generator_contract i)

lemma basedMap_last (ff : F.FullyFaithful) (gen : B.bundled.Generates f) :
    r.basedMap a ◆ₛ F.markedBimodule a ≈ₛ MarkedBimodule.id _ :=
  ofDerivedMap (X := ⟨B.toCategory, f ∘ a⟩) (Y := ⟨B.toCategory, f ∘ a⟩) r.counit
    (fun s => pure (r.generator (a s)) ⋈ₕ F.grassmannMark (a s))
    (fun s => pure (B.diagonalUnit (f (a s))))
    (r.counit_bij ff gen)
    (fun _ => r.counit_sp _)

end BigradedDG.Morita.RightAdjoint

variable {S : Type*}

lemma BigradedDG.Morita.QuasiFunctor.markedBimodule_isEquivalence
    (F : BigradedDG.Morita.QuasiFunctor A B f) (a : S → I)
    (ff : F.FullyFaithful) (gen : B.bundled.Generates f) :
    IsEquivalence (F.markedBimodule a) :=
  ⟨F.markedBimodule_pureMarks a, F.rightAdjointData.basedMap a, F.rightAdjointData.basedMap_clean _,
    F.rightAdjointData.basedMap_first _ ff, F.rightAdjointData.basedMap_last _ ff gen⟩

namespace DG.PointedDGCat.Hom

variable {X Y : PointedDGCat S}

lemma isEquivalence_of (a : X ⟶ Y)
    (ff : MarkedDG.QuasiFullyFaithful a.map)
    (gen : Y.dg.bundled.Generates a.map.obj) :
    IsEquivalence a.markedGraph := by
  induction a using PointedDGCat.induction with | lift D F =>
  exact (PointedDGCat.markedGraph_ofQuasiFunctor X F).symm.isEquivalence
    (F.markedBimodule_isEquivalence _ ff gen)

lemma isEquivalence (a : X ⟶ Y) (dk : MarkedDG.DKEquivalence a.map) :
    IsEquivalence a.markedGraph := by
  refine a.isEquivalence_of dk.qff ?_
  intro M h y
  obtain ⟨x, p, u, _⟩ := dk.cover y
  constructor
  intro v w
  have e : (v ◁ u.inv) ◁ u.val = (w ◁ u.inv) ◁ u.val :=
    congrArg (fun z => z ◁ u.val) ((h x).allEq _ _)
  rwa [BigradedDG.Morita.rightAction_assoc, BigradedDG.Morita.rightAction_assoc, u.inverse_laws.2,
      BigradedDG.Morita.rightAction_one, BigradedDG.Morita.rightAction_one] at e

end DG.PointedDGCat.Hom

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DG.MarkedBimodule

noncomputable section

open _root_.CategoryTheory

variable {I J : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {S : Type*}
    (a : S → I) (b : S → J)

abbrev ofBimodule (p : BigradedDG.Morita.Bimodule A B) (x : ∀ s, p.grassmannH (a s) (b s)) :
    MarkedBimodule ⟨A.toCategory, a⟩ ⟨B.toCategory, b⟩ :=
  ⟨p, x⟩

lemma ofBimodule_iso
    {p q : BigradedDG.Morita.Bimodule A B} (e : Ho.of p ≅ Ho.of q)
    (x : ∀ s, p.grassmannH (a s) (b s)) (y : ∀ s, q.grassmannH (a s) (b s))
    (h : ∀ s, DerivedHom.mapGrassmannH e.hom (x s) = y s) :
    ofBimodule a b p x ≈ₛ ofBimodule a b q y :=
  ⟨e, h⟩

lemma ofBimodule_equiv
    {p q : BigradedDG.Morita.Bimodule A B} (e : BigradedDG.Morita.DerivedEquivalence p q)
    (x : ∀ s, p.grassmannH (a s) (b s)) (y : ∀ s, q.grassmannH (a s) (b s))
    (h : ∀ s, e.grassmannMap (x s) = y s) :
    ofBimodule a b p x ≈ₛ ofBimodule a b q y :=
  ofBimodule_iso a b e.derivedIso x y (fun s => (e.grassmannMap_derivedHom _).trans (h s))

lemma ofBimodule_eq
    (p : BigradedDG.Morita.Bimodule A B) (x y : ∀ s, p.grassmannH (a s) (b s))
    (h : ∀ s, x s = y s) :
    ofBimodule a b p x ≈ₛ ofBimodule a b p y := by
  rw [funext h]

end

end OAI.CategoryTheory.DG.MarkedBimodule

/-! Turn, at derived level. The pseudofunctor laws in concrete form. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory

open DG

variable {I J K L : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {C : BigradedDG.Morita.IndexedCategory K}
  {D : BigradedDG.Morita.IndexedCategory L}
variable {P P' P'' : BigradedDG.Morita.Bimodule A B} {Q Q' : BigradedDG.Morita.Bimodule B C}

namespace BigradedDG.Morita.Bimodule

def transposeFunctor (A : IndexedCategory I) (B : IndexedCategory J) :
    Morita.Bimodule A B ⥤ Morita.Bimodule B.op A.op where
  obj := Bimodule.transpose
  map f := f.transpose.asHom
  map_id _ := rfl
  map_comp _ _ := rfl

lemma transposeFunctor_derives (A : IndexedCategory I) (B : IndexedCategory J) :
    Homotopical (transposeFunctor A B) :=
  fun _ _ _ w => BimoduleMap.QuasiIso.transpose w

end BigradedDG.Morita.Bimodule
namespace DG.DerivedHom

def op (f : DerivedHom P P') : DerivedHom P.transpose P'.transpose :=
  (BigradedDG.Morita.Bimodule.transposeFunctor_derives A B).map f

lemma op_ho (f : P ⟶ P') :
    op (ho f) = ho f.transpose.asHom :=
  (BigradedDG.Morita.Bimodule.transposeFunctor_derives A B).map_ho f

lemma op_id (P : BigradedDG.Morita.Bimodule A B) :
    op (𝟙 (Ho.of P)) = 𝟙 _ :=
  (BigradedDG.Morita.Bimodule.transposeFunctor_derives A B).map_id P

@[reassoc]
lemma op_comp (f : DerivedHom P P') (g : DerivedHom P' P'') :
    op (f ≫ g) = op f ≫ op g :=
  (BigradedDG.Morita.Bimodule.transposeFunctor_derives A B).map_comp f g

def opFunctor (A : BigradedDG.Morita.IndexedCategory I) (B : BigradedDG.Morita.IndexedCategory J) :
    Ho (BigradedDG.Morita.Bimodule A B) ⥤ Ho (BigradedDG.Morita.Bimodule B.op A.op) where
  obj X := .of X.obj.transpose
  map f := op f
  map_id X := op_id X.obj
  map_comp f g := op_comp f g

instance (f : DerivedHom P P') [IsIso f] : IsIso (op f) :=
  inferInstanceAs (IsIso ((opFunctor A B).map f))

end DG.DerivedHom

attribute [local irreducible] BigradedDG.Morita.Bimodule.transpose
  BigradedDG.Morita.Bimodule.transposeComp BigradedDG.Morita.BimoduleMap.transpose DerivedHom.op
  DerivedHom.append DerivedHom.prepend BigradedDG.Morita.Bimodule.comp BigradedDG.Morita.IndexedCategory.oppositeDiagonal

lemma BigradedDG.Morita.Zigzag.op_derivedHom {e} (z : BigradedDG.Morita.Zigzag e P P') :
    z.op.derivedHom = DerivedHom.op z.derivedHom := by
  induction z with
  | forward => rw [op,forward_derivedHom,forward_derivedHom,DerivedHom.op_ho]
  | backward f w =>
    rw [op, backward_derivedHom, backward_derivedHom, ← cancel_epi
        (DerivedHom.op w.weakEquiv.isoHo.hom),
      ← DerivedHom.op_comp, Iso.hom_inv_id, DerivedHom.op_id, WeakEq.isoHo_hom, DerivedHom.op_ho]
    exact w.transpose.weakEquiv.isoHo.hom_inv_id
  | trans _ _ ih ih' =>
    rw [op, trans_derivedHom, trans_derivedHom, ih, ih', DerivedHom.op_comp]

lemma DG.DerivedHom.op_fiberH {i j} (f : DerivedHom P P') (x : P.cohomology i j) :
    fiberH (op f) (P.transposeH x) = P'.transposeH (fiberH f x) := by
  obtain ⟨z, rfl⟩ := exists_zigzag f
  rw [← BigradedDG.Morita.Zigzag.op_derivedHom, BigradedDG.Morita.Zigzag.derivedHom_cohomology,
      BigradedDG.Morita.Zigzag.op_cohomMap, BigradedDG.Morita.Zigzag.derivedHom_cohomology]

namespace DG.MoritaObj.Coherence
open DerivedHom

def opComp (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C) :
    Ho.of (P ⊚ Q).transpose ≅ Ho.of (Q.transpose ⊚ P.transpose) :=
  (P.transposeComp_quasi Q).weakEquiv.isoHo

end DG.MoritaObj.Coherence

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory GrassmannH

variable {I J K : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {C : BigradedDG.Morita.IndexedCategory K}
    {P P' : BigradedDG.Morita.Bimodule A B} {Q : BigradedDG.Morita.Bimodule B C} {i i' : I}
      {j j' : J} {k : K}

abbrev GrassmannH.opHom (x : A.grassmannHom i i') : A.op.grassmannHom i' i := x

abbrev GrassmannH.opBimodule (x : P.grassmannH i j) : P.transpose.grassmannH j i := x

namespace DerivedHom
open MoritaObj.Coherence OAI.Algebra.BigradedComplex BigradedDG

lemma mapGrassmannH_op (f : DerivedHom P P') (x : P.grassmannH i j) :
    f.op.mapGrassmannH (opBimodule x) = opBimodule (f.mapGrassmannH x) :=
  Grassmann.ext fun s => op_fiberH f (Grassmann.coeff s x)

private lemma reverse {X Y Z W : Cochain} (p : Pairing X Y Z) (q : Pairing Y X W)
    (f : Morita.CohomologyMap Z W)
    (h : ∀ {a b} {x y}, Morita.Homogeneous a x → Morita.Homogeneous b y → f (p.H.e x y) =
        koszulSign a b • q.H.e y x)
    (x y) : GrassmannH.map f (post p x y) = post q y x := by
  rw [← post_transform q]
  refine post_change ?_ x y
  intro x y
  induction x using X.coh.cx.toGrading.induction with
  | A => simp [*]
  | H a x hx =>
    induction y using Y.coh.cx.toGrading.induction with
    | A => simp [*]
    | H b y hy =>
      rw [h hx hy, Pairing.braided_H _ hy hx, koszulSign_comm]

lemma mapGrassmannH_opComp (x : P.grassmannH i j) (y : Q.grassmannH j k) :
    mapGrassmannH (MoritaObj.Coherence.opComp P Q).hom (opBimodule (x ⋈ₕ y)) =
      opBimodule y ⋈ₕ opBimodule x := by
  refine DerivedHom.reverse (P.insertPair Q i j k) (Q.transpose.insertPair P.transpose k j i)
    (fiberH (i := k) (j := i) (opComp P Q).hom) ?_ x y
  intro a b r s hr hs
  exact (fiberH_ho _ _).trans (P.transposeComp_barPairing Q hr hs)

end DerivedHom

variable {S T : Type*} {X Y Z : PointedDGCat S}

abbrev PointedDGCat.op (X : PointedDGCat S) : PointedDGCat S :=
  ⟨X.dg.op.toCategory, X.mark⟩

namespace MarkedBimodule
variable {L L' : MarkedBimodule X Y}

def opBimodule (L : MarkedBimodule X Y) : MarkedBimodule Y.op X.op :=
  ⟨L.bimodule.transpose, fun s => GrassmannH.opBimodule (L.mark s)⟩

lemma DerivedIso.opBimodule (h : L ≈ₛ L') : L.opBimodule ≈ₛ L'.opBimodule :=
  ofBimodule_iso Y.mark X.mark (asIso (DerivedHom.op h.iso.hom))
    (fun s => GrassmannH.opBimodule (L.mark s)) (fun s => GrassmannH.opBimodule (L'.mark s))
    (fun _ => (DerivedHom.mapGrassmannH_op ..).trans (by rw [h.iso_mark]))

lemma opBimodule_id (X : PointedDGCat S) : (id X).opBimodule ≈ₛ id X.op := by rfl

lemma opBimodule_comp (L : MarkedBimodule X Y) (M : MarkedBimodule Y Z) :
    (L ◆ₛ M).opBimodule ≈ₛ M.opBimodule ◆ₛ L.opBimodule :=
  ofBimodule_iso Z.mark X.mark (MoritaObj.Coherence.opComp L.bimodule M.bimodule)
    (fun s => GrassmannH.opBimodule (L.mark s ⋈ₕ M.mark s))
    (fun s => GrassmannH.opBimodule (M.mark s) ⋈ₕ GrassmannH.opBimodule (L.mark s))
    (fun _ => DerivedHom.mapGrassmannH_opComp ..)

lemma PureMarks.opBimodule (h : L.PureMarks) : L.opBimodule.PureMarks := h

lemma DerivedIso.opBimodule_feed {M : MarkedBimodule Y Z} {N : MarkedBimodule X Z}
    (h : L ◆ₛ M ≈ₛ N) :
    M.opBimodule ◆ₛ L.opBimodule ≈ₛ N.opBimodule :=
  (opBimodule_comp ..).symm.trans h.opBimodule

lemma IsEquivalence.opBimodule (g : IsEquivalence L) : IsEquivalence L.opBimodule :=
  ⟨g.pureMarks.opBimodule, _, g.inv_pureMarks.opBimodule,
    g.inv_hom.opBimodule_feed.trans (opBimodule_id _), g.hom_inv.opBimodule_feed.trans (opBimodule_id _)⟩

end MarkedBimodule

end

end OAI.CategoryTheory.DG
