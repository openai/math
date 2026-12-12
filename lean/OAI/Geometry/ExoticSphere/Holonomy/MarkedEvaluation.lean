import OAI.CategoryTheory.DG.InducedDiagram
import OAI.Geometry.ExoticSphere.Holonomy.MarkedAdjunction

/-!
Evaluation on marked objects gives a functorial action on homology classes. Tensor products combine
the actions of two evaluations.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Function (Bijective)
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode tensor Cochain.coh

universe u v u' v'
variable {A : Type u} [Category.{v} A] [Relative A]
  {B : Type u'} [Category.{v'} B] [Relative B]
  {I K : Type}

/-! Take a relative category and test it by DG categories (in `MarkedDG`), seeing weak
equivalences as at least fully faithful maps. -/

def objectLabels : LabelTransport MarkedDG where
  Label := MarkedDG.Obj
  Witness X := ArrowUnit X.dg
  Relates := ArrowUnit.RepresentsIso
  relates_one _ := ArrowUnit.representsIso_one.mpr rfl
  relates_mul := ArrowUnit.RepresentsIso.mul
  relates_inv := ArrowUnit.RepresentsIso.inv
  mapLabel f := f.obj
  mapWitness f := f.arrowUnit
  mapLabel_id _ := rfl
  mapWitness_id := MarkedDG.id_arrowUnit
  mapLabel_comp _ _ _ := rfl
  mapWitness_comp := MarkedDG.comp_arrowUnit
  lift f := f.representsIso

lemma equivalenceOnObjectLabels {X Y : MarkedDG} {f : X ⟶ Y} (h : MarkedDG.DKEquivalence f) :
    objectLabels.EquivalenceOnLabels f :=
  ⟨(fun j => by
      obtain ⟨i, t, p⟩ := h.cover j
      exact ⟨i, _, p.inv⟩),
    fun hs ht => h.qff.arrowUnit_inj hs ht, fun hs => h.qff.arrowUnit_surj hs⟩

structure Evaluation (A : Type u) [Category.{v} A] [Relative A] where
  evaluate : A ⥤ MarkedDG
  ff {x y : A} {f : x ⟶ y} : WeakEq f → MarkedDG.QuasiFullyFaithful (evaluate.map f)

namespace Evaluation
variable (U V : Evaluation A) {x y z : A}

abbrev Spot := objectLabels.CoherentSectionOn U.evaluate

abbrev label (p : U.Spot) (x : A) : (U.evaluate.obj x).Obj := p.atObj x

abbrev tag (p : U.Spot) (f : x ⟶ y) : ArrowUnit (U.evaluate.obj y).dg := p.witness f

lemma say (p : U.Spot) (f : x ⟶ y) :
    ArrowUnit.RepresentsIso ((U.evaluate.map f).obj (U.label p x)) (U.label p y) (U.tag p f) :=
  p.relates f

lemma tag_id (p : U.Spot) (x : A) : U.tag p (𝟙 x) = 1 :=
  p.witness_id x

lemma tag_comp (p : U.Spot) (f : x ⟶ y) (g : y ⟶ z) :
    U.tag p (f ≫ g) = (U.evaluate.map g).arrowUnit (U.tag p f) * U.tag p g :=
  p.witness_comp f g

lemma ext {p q : U.Spot}
    (l : ∀ x, U.label p x = U.label q x)
    (t : ∀ {x y} (f : x ⟶ y), U.tag p f = U.tag q f) : p = q := by
  cases p; cases q; congr
  · exact funext l
  · funext x y f; exact t f

def move (α : U.evaluate ⟶ V.evaluate) (p : U.Spot) : V.Spot :=
  LabelTransport.CoherentSectionOn.next α p

def pull {F : B ⥤ A} (d : Homotopical F) : Evaluation B where
  evaluate := F ⋙ U.evaluate
  ff w := U.ff (d w)

def changeLabel {F : B ⥤ A} (d : Homotopical F) (p : U.Spot) : (U.pull d).Spot :=
  p.change F

variable (p : I → U.Spot)

def labelFun : A ⥤ LabelledDG where
  obj x := ⟨U.evaluate.obj x, I, fun i => U.label (p i) x⟩
  map f := ⟨U.evaluate.map f, 𝟙 _, fun i => U.tag (p i) f, fun i => U.say (p i) f⟩
  map_id x := LabelledDG.hom_ext (U.evaluate.map_id _) rfl (fun i => U.tag_id (p i) x)
  map_comp f g := LabelledDG.hom_ext (U.evaluate.map_comp ..) rfl (fun i => U.tag_comp (p i) f g)

abbrev fullSubcategory (x : A) : Morita.IndexedCategory I :=
  (U.evaluate.obj x).dg.restrict fun i => U.label (p i) x

def markedObject (x : A) : ((U.labelFun p).obj x).FullModel (U.fullSubcategory p x).indexed :=
  ((U.labelFun p).obj x).fullModel

abbrev inclusion (x : A) : (U.fullSubcategory p x).indexed ⟶ U.evaluate.obj x :=
  (U.markedObject p x).inc

lemma inclusion_map {i j} (a : (U.fullSubcategory p x).cohomHom i j) :
    (U.inclusion p x).map a = a :=
  (U.evaluate.obj x).dg.inclusion_apply _ a

def mapRepresentative (f : x ⟶ y) :
    (U.fullSubcategory p x).indexed ⟶ (U.fullSubcategory p y).indexed :=
  (U.markedObject p x).arrow (U.markedObject p y) ((U.labelFun p).map f)

lemma read (f : x ⟶ y) :
    (U.markedObject p x).IsInduced (U.markedObject p y) ((U.labelFun p).map f)
      (U.mapRepresentative p f) :=
  (U.markedObject p x).isInduced ..

lemma via (f : x ⟶ y) :
    MarkedDG.Comparison (U.inclusion p x ≫ U.evaluate.map f)
      (U.mapRepresentative p f ≫ U.inclusion p y) (fun i => U.tag (p i) f) :=
  (U.read p f).comparison

lemma square (f : x ⟶ y) (h : ∀ i, U.tag (p i) f = 1) :
    U.inclusion p x ≫ U.evaluate.map f = U.mapRepresentative p f ≫ U.inclusion p y :=
  MarkedDG.comparison_one.mp ((U.via p f).congr h)

lemma mapRepresentative_id (x : A) : U.mapRepresentative p (𝟙 x) = 𝟙 _ :=
  (U.read p _).transfer (U.markedObject p x).id ((U.labelFun p).map_id _)

lemma mapRepresentative_comp (f : x ⟶ y) (g : y ⟶ z) :
    U.mapRepresentative p (f ≫ g) = U.mapRepresentative p f ≫ U.mapRepresentative p g :=
  (U.read p _).transfer ((U.read p f).comp (U.read p g)) ((U.labelFun p).map_comp ..)

def markedEval : A ⥤ MarkedDG where
  obj x := (U.fullSubcategory p x).indexed
  map := U.mapRepresentative p
  map_id := U.mapRepresentative_id p
  map_comp := U.mapRepresentative_comp p

lemma iso_mapRepresentative {f : x ⟶ y} (h : MarkedDG.QuasiFullyFaithful (U.evaluate.map f)) :
    IsIso (U.mapRepresentative p f) :=
  ((U.markedObject p y).qff.of_comp ((U.via p f).qff ((U.markedObject p x).qff.comp h))).isIso
    Function.bijective_id

private def localizedEval : Ho A ⥤ MarkedDG :=
  Ho.ext (U.markedEval p) (fun _ _ _ w => U.iso_mapRepresentative p (U.ff w))

private lemma localizedEval_labels (a : DerivedHom x y) :
    ((U.localizedEval p).map a).obj = fun i => i := by
  let L := U.localizedEval p ⋙ MarkedDG.labels
  have := Ho.naturality L ((Functor.const _).obj I) (fun _ => 𝟙 I)
    (fun f => by
      change MarkedDG.labels.map ((Ho.ext _ _).map (ho f)) ≫ _ = _
      rw [Ho.ext_map_ho]; rfl) a
  exact congrArg (fun t : I ⟶ I => fun i => t i) this

private def recast {X Y : MarkedDG} (a : X ⟶ Y) (f) (h : a.obj = f) : X ⟶ Y :=
  ⟨f, h ▸ a.cls⟩

private lemma recast_eq {X Y : MarkedDG} (a : X ⟶ Y) (f) (h : a.obj = f) :
    recast a f h = a := by subst f; rfl

def mapMarked (a : DerivedHom x y) :
    (U.fullSubcategory p x).indexed ⟶ (U.fullSubcategory p y).indexed :=
  recast ((U.localizedEval p).map a) (fun i => i) (U.localizedEval_labels p a)

private lemma mapMarked_eq (a : DerivedHom x y) :
    U.mapMarked p a = (U.localizedEval p).map a :=
  recast_eq ..

lemma mapMarked_ho (f : x ⟶ y) : U.mapMarked p (ho f) = U.mapRepresentative p f :=
  (U.mapMarked_eq p _).trans (Ho.ext_map_ho _ _ _)

lemma mapMarked_id (x : A) : U.mapMarked p (𝟙 (Ho.of x)) = 𝟙 _ := by
  rw [mapMarked_eq]
  exact (U.localizedEval p).map_id _

lemma mapMarked_comp (a : DerivedHom x y) (b : DerivedHom y z) :
    U.mapMarked p (a ≫ b) = U.mapMarked p a ≫ U.mapMarked p b := by
  rw [mapMarked_eq, mapMarked_eq, mapMarked_eq]
  exact (U.localizedEval p).map_comp ..

def derivedEval : Ho A ⥤ MarkedDG where
  obj x := (U.fullSubcategory p x.obj).indexed
  map := U.mapMarked p
  map_id x := U.mapMarked_id p x.obj
  map_comp := U.mapMarked_comp p

lemma mapMarked_iso (a : DerivedHom x y) [IsIso a] : IsIso (U.mapMarked p a) :=
  inferInstanceAs (IsIso ((U.derivedEval p).map a))

/-- Prove a comparison on strict arrows. -/
lemma natural (q : K → V.Spot)
    (t : ∀ x : A, (U.fullSubcategory p x).indexed ⟶ (V.fullSubcategory q x).indexed)
    (h : ∀ {x y} (f : x ⟶ y), U.mapRepresentative p f ≫ t y = t x ≫ V.mapRepresentative q f)
    (a : DerivedHom x y) :
    U.mapMarked p a ≫ t y = t x ≫ V.mapMarked q a :=
  Ho.naturality (U.derivedEval p) (V.derivedEval q) t
    (fun f => by
      change U.mapMarked p (ho f) ≫ t _ = t _ ≫ V.mapMarked q (ho f)
      rw [mapMarked_ho, mapMarked_ho]
      exact h f)
    a

/-- Change the source category. -/
lemma mapMarked_pull {F : B ⥤ A} (d : Homotopical F) {x y : B} (a : DerivedHom x y) :
    U.mapMarked p (d.map a) = (U.pull d).mapMarked (fun i => U.changeLabel d (p i)) a := by
  have h := Ho.naturality (d.lift ⋙ U.derivedEval p)
    ((U.pull d).derivedEval fun i => U.changeLabel d (p i))
    (fun _ => 𝟙 _)
    (fun f => by
      dsimp only [Functor.comp_map]
      simp only [comp_id, id_comp]
      change U.mapMarked p (d.map (ho f)) = (U.pull d).mapMarked (fun i => U.changeLabel d (p i))
        (ho f)
      rw [d.map_ho, mapMarked_ho, mapMarked_ho]
      rfl) a
  erw [comp_id, id_comp] at h
  exact h

end Evaluation

namespace Evaluation
variable (U V : Evaluation A) (p : I → U.Spot) (q : K → V.Spot)

structure Matches (α : U.evaluate ⟶ V.evaluate) (r : I → K) : Prop where
  labels (x : A) (i : I) :
    (α.app x).obj (U.label (p i) x) = V.label (q (r i)) x
  tags {x y : A} (f : x ⟶ y) (i : I) :
    (α.app y).arrowUnit (U.tag (p i) f) = V.tag (q (r i)) f

lemma move_matches (α : U.evaluate ⟶ V.evaluate) :
    U.Matches V p (fun i => U.move V α (p i)) α (fun i => i) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma reindex_matches (r : K → I) :
    U.Matches U (fun j => p (r j)) p (𝟙 _) r :=
  ⟨fun _ _ => rfl, fun _ _ => MarkedDG.id_arrowUnit _⟩

namespace Matches
variable {U V p q} {α : U.evaluate ⟶ V.evaluate} {r : I → K}
    (h : U.Matches V p q α r)

def naturalMap : U.labelFun p ⟶ V.labelFun q where
  app x := ⟨α.app x, ↾r, fun _ => 1, fun i => ArrowUnit.representsIso_one.mpr (h.labels x i)⟩
  naturality x y f := LabelledDG.hom_ext (α.naturality f) rfl (fun i => by
    change (α.app y).arrowUnit (U.tag (p i) f) * 1 =
      (V.evaluate.map f).arrowUnit 1 * V.tag (q (r i)) f
    rw [h.tags, map_one, mul_one, one_mul])

def arrow (x : A) : (U.fullSubcategory p x).indexed ⟶ (V.fullSubcategory q x).indexed :=
  (U.markedObject p x).arrow (V.markedObject q x) (h.naturalMap.app x)

lemma read (x : A) :
    (U.markedObject p x).IsInduced (V.markedObject q x) (h.naturalMap.app x) (h.arrow x) :=
  (U.markedObject p x).isInduced ..

lemma arrow_inclusion (x : A) :
    U.inclusion p x ≫ α.app x = h.arrow x ≫ V.inclusion q x :=
  MarkedDG.comparison_one.mp (h.read x).comparison

lemma natural {x y : A} (a : DerivedHom x y) :
    U.mapMarked p a ≫ h.arrow y = h.arrow x ≫ V.mapMarked q a :=
  U.natural V p q h.arrow
    (fun f => ((U.read p f).comp (h.read _)).transfer
      ((h.read _).comp (V.read q f)) (h.naturalMap.naturality f)) a

end Matches

end Evaluation

lemma same_map {X Y : MarkedDG} (a b : X ⟶ Y) (e : a = b)
    {i j : X.Obj} (u : X.dg.cohomHom i j) :
    ArrowMonoid.tag (a.map u) = ArrowMonoid.tag (b.map u) := by rw [e]

/-- Read a square of `MarkedDG` arrows. -/
lemma square_map {X Y Z T : MarkedDG}
    {a : X ⟶ Y} {b : Y ⟶ T} {c : X ⟶ Z} {d : Z ⟶ T}
    (e : a ≫ b = c ≫ d) {i j : X.Obj} (u : X.dg.cohomHom i j) :
    ArrowMonoid.tag (b.map (a.map u)) = ArrowMonoid.tag (d.map (c.map u)) := by
  rw [← MarkedDG.comp_map, ← MarkedDG.comp_map]
  exact same_map _ _ e u

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Function (Bijective)
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode tensor Cochain.coh

universe u v u' v'
variable {A : Type u} [Category.{v} A] [Relative A]
  {B : Type u'} [Category.{v'} B] [Relative B]
  {I K : Type}

namespace Evaluation
variable (U V : Evaluation A) (p q r : U.Spot) {x y z : A}

abbrev hom (x : A) := (U.evaluate.obj x).dg.homComplex (U.label p x) (U.label q x)

abbrev homology (x : A) := (U.evaluate.obj x).dg.cohomHom (U.label p x) (U.label q x)

abbrev morphismClasses (x : A) := ArrowMonoid (U.evaluate.obj x).dg

abbrev tagClass (u : U.homology p q x) : U.morphismClasses x := ArrowMonoid.tag u

def two : Bool → U.Spot
  | false => p
  | true => q

def mapClass (a : DerivedHom x y) : Morita.CohomologyMap (U.hom p q x) (U.hom p q y) :=
  (U.mapMarked (U.two p q) a).map (i := false) (j := true)

def RepresentsImage (a : DerivedHom x y) (m : U.morphismClasses x) (n : U.morphismClasses y) :
    Prop :=
  ∃ u : U.homology p q x,
    ArrowMonoid.tag u = m ∧ U.tagClass p q (U.mapClass p q a u) = n

lemma representsImage (a : DerivedHom x y) (u : U.homology p q x) :
    U.RepresentsImage p q a (U.tagClass p q u) (U.tagClass p q (U.mapClass p q a u)) :=
  ⟨u, rfl, rfl⟩

lemma mapMarked_map (s : I → U.Spot) (a : DerivedHom x y) (i j : I)
    (u : (U.fullSubcategory s x).cohomHom i j) :
    (U.mapMarked s a).map u = U.mapClass (s i) (s j) a u := by
  let t := U.two (s i) (s j)
  let k : Bool → I := Bool.rec i j
  have h : U.Matches U t s (𝟙 _) k :=
    ⟨fun _ b => by cases b <;> rfl, fun _ b => by cases b <;> exact MarkedDG.id_arrowUnit _⟩
  have e (z : A) (v : (U.fullSubcategory t z).cohomHom false true) : (h.arrow z).map v = v := by
    have g := square_map (h.arrow_inclusion z) v
    change ArrowMonoid.tag ((𝟙 _ : U.evaluate.obj z ⟶ _).map _) = _ at g
    erw [MarkedDG.id_map, U.inclusion_map, U.inclusion_map] at g
    have := ArrowMonoid.tag_inj g.symm; exact this
  have g := square_map (h.natural a) (show (U.fullSubcategory t x).cohomHom false true from u)
  erw [e, e] at g
  have := ArrowMonoid.tag_inj g.symm; exact this

lemma mapClass_id (u : U.homology p q x) :
    U.mapClass p q (𝟙 _) u = u := by
  have k := same_map _ _ (U.mapMarked_id (U.two p q) x)
    (show (U.fullSubcategory (U.two p q) x).cohomHom false true from u)
  have l := ArrowMonoid.tag_inj k
  exact l.trans (MarkedDG.id_map _)

lemma mapClass_comp (a : DerivedHom x y) (b : DerivedHom y z) (u : U.homology p q x) :
    U.mapClass p q (a ≫ b) u = U.mapClass p q b (U.mapClass p q a u) := by
  have k := same_map _ _ (U.mapMarked_comp (U.two p q) a b)
    (show (U.fullSubcategory (U.two p q) x).cohomHom false true from u)
  rw [MarkedDG.comp_map] at k
  have := ArrowMonoid.tag_inj k; exact this

lemma mapClass_bij (a : DerivedHom x y) [IsIso a] : Bijective (U.mapClass p q a) := by
  have := U.mapMarked_iso (U.two p q) a
  exact MarkedDG.qff_of_iso (U.mapMarked (U.two p q) a) false true

lemma mapClass_one (a : DerivedHom x y) :
    U.mapClass p p a ((U.evaluate.obj x).dg.one _) = (U.evaluate.obj y).dg.one _ :=
  (U.mapMarked_map (fun _ => p) a () () _).symm.trans ((U.mapMarked _ _).map_one ())

private def three : Option Bool → U.Spot
  | none => p
  | some b => U.two q r b

lemma mapClass_mul (a : DerivedHom x y) (v : U.homology q r x) (u : U.homology p q x) :
    U.mapClass p r a (v ⋄ u) = U.mapClass q r a v ⋄ U.mapClass p q a u := by
  have k :=
    (U.mapMarked (U.three p q r) a).map_mul (i := none) (j := some false) (k := some true) v u
  erw [U.mapMarked_map (U.three p q r), U.mapMarked_map (U.three p q r),
      U.mapMarked_map (U.three p q r)] at k
  exact k

lemma mapClass_move (α : U.evaluate ⟶ V.evaluate) (a : DerivedHom x y) (u : U.homology p q x) :
    V.mapClass (U.move V α p) (U.move V α q) a ((α.app x).map u)
    = (α.app y).map (U.mapClass p q a u) := by
  have h := U.move_matches V (U.two p q) α
  have e (z : A) (v : (U.fullSubcategory (U.two p q) z).cohomHom false true) :
      (h.arrow z).map v = (α.app z).map v := by
    have g := square_map (h.arrow_inclusion z) v
    erw [U.inclusion_map, V.inclusion_map] at g
    have := ArrowMonoid.tag_inj g.symm; exact this
  have g :=
    square_map (h.natural a) (show (U.fullSubcategory (U.two p q) x).cohomHom false true from u)
  erw [e, e, V.mapMarked_map] at g
  have := ArrowMonoid.tag_inj g.symm; exact this

lemma mapClass_pull {F : B ⥤ A} (d : Homotopical F) {x y : B} (a : DerivedHom x y)
    (u : U.homology p q (F.obj x)) :
    U.mapClass p q (d.map a) u =
    (U.pull d).mapClass (U.changeLabel d p) (U.changeLabel d q) a u := by
  have g := same_map _ _ (U.mapMarked_pull (U.two p q) d a)
    (show (U.fullSubcategory (U.two p q) (F.obj x)).cohomHom false true from u)
  erw [(U.pull d).mapMarked_map] at g
  have := ArrowMonoid.tag_inj g; exact this

lemma inclusion_tagClass (s : I → U.Spot) {i j} (u : (U.fullSubcategory s x).cohomHom i j) :
    (U.inclusion s x).monoidMap (ArrowMonoid.tag u) = U.tagClass (s i) (s j) u :=
  by erw [MarkedDG.Hom.monoidMap_tag,U.inclusion_map]

private lemma comparison_naturality_tag {X Y X' Y' : MarkedDG}
    {a : X ⟶ Y} {b : X' ⟶ Y'} {c : X ⟶ X'} {d : Y ⟶ Y'}
    {p : X.Obj → ArrowUnit Y'.dg}
    (h : MarkedDG.Comparison (c ≫ b) (a ≫ d) p)
    {i j} (u : X.dg.cohomHom i j) {m : ArrowMonoid X'.dg} {n : ArrowMonoid Y'.dg}
    (l : c.monoidMap (ArrowMonoid.tag u) = m)
    (r : d.monoidMap (ArrowMonoid.tag (a.map u)) = n) :
    (p i).val * n = b.monoidMap m * (p j).val := by
  have e := h.natural (ArrowMonoid.represents_tag u)
  simp only [MarkedDG.comp_monoidMap, l, MarkedDG.Hom.monoidMap_tag a, r] at e
  exact e

private lemma via_mapMarked_ho (t : I → U.Spot) (f : x ⟶ y) :
    MarkedDG.Comparison (U.inclusion t x ≫ U.evaluate.map f)
      (U.mapMarked t (ho f) ≫ U.inclusion t y) (fun i => U.tag (t i) f) := by
  rw [mapMarked_ho]
  exact U.via t f

lemma mapClass_strict (f : x ⟶ y) (u : U.homology p q x) :
    (U.tag p f).val * U.tagClass p q (U.mapClass p q (ho f) u) =
      (U.evaluate.map f).monoidMap (U.tagClass p q u) * (U.tag q f).val := by
  let t := U.two p q
  have g := comparison_naturality_tag (via_mapMarked_ho U t f)
    (show (U.fullSubcategory t x).cohomHom false true from u) (U.inclusion_tagClass t _) (U.inclusion_tagClass t _)

  exact g

lemma mapClass_plain (f : x ⟶ y) (u : U.homology p q x) (hp : U.tag p f = 1) (hq : U.tag q f = 1) :
    U.tagClass p q (U.mapClass p q (ho f) u) = (U.evaluate.map f).monoidMap (U.tagClass p q u) := by
  simpa only [hp, hq, Units.val_one, one_mul, mul_one] using! U.mapClass_strict p q f u

lemma representsImage_one (a : DerivedHom x y) : U.RepresentsImage p p a 1 1 := by
  refine ⟨(U.evaluate.obj x).dg.one _, ArrowMonoid.tag_one _, ?_⟩
  rw [mapClass_one]
  exact ArrowMonoid.tag_one _

lemma representsImage_id {m : U.morphismClasses x} (h : ArrowMonoid.Represents (U.label p x)
      (U.label q x) m) :
    U.RepresentsImage p q (𝟙 _) m m := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, rfl, congrArg (U.tagClass p q) (U.mapClass_id p q u)⟩

lemma representsImage_of_read (a : DerivedHom x y) {m : U.morphismClasses x}
    (h : ArrowMonoid.Represents (U.label p x) (U.label q x) m) :
    ∃ n, U.RepresentsImage p q a m n := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨_, U.representsImage p q a u⟩

lemma representsImage_pull {F : B ⥤ A} (d : Homotopical F) {x y : B} (a : DerivedHom x y)
    {m : U.morphismClasses (F.obj x)} {n : U.morphismClasses (F.obj y)} :
    U.RepresentsImage p q (d.map a) m n ↔
    (U.pull d).RepresentsImage (U.changeLabel d p) (U.changeLabel d q) a m n := by
  unfold RepresentsImage
  simp only [U.mapClass_pull p q d a]
  rfl

namespace RepresentsImage

variable {U p q r}
  {a : DerivedHom x y} {m : U.morphismClasses x} {n : U.morphismClasses y}

lemma left (e : U.RepresentsImage p q a m n) :
    ArrowMonoid.Represents (U.label p x) (U.label q x) m := ⟨_, e.choose_spec.1⟩

lemma right (e : U.RepresentsImage p q a m n) :
    ArrowMonoid.Represents (U.label p y) (U.label q y) n := ⟨_, e.choose_spec.2⟩

lemma unique (e : U.RepresentsImage p q a m n) {l : U.morphismClasses y}
    (e' : U.RepresentsImage p q a m l) :
    n = l := by
  obtain ⟨u, rfl, rfl⟩ := e
  obtain ⟨v, h, rfl⟩ := e'
  cases ArrowMonoid.tag_inj h
  rfl

lemma mul (e : U.RepresentsImage p q a m n) {s : U.morphismClasses x} {t : U.morphismClasses y}
    (e' : U.RepresentsImage q r a s t) : U.RepresentsImage p r a (m*s) (n*t) := by
  obtain ⟨u, rfl, rfl⟩ := e
  obtain ⟨v, rfl, rfl⟩ := e'
  refine ⟨v ⋄ u, ArrowMonoid.tag_mul _ _, ?_⟩
  rw [U.mapClass_mul p q r]
  exact ArrowMonoid.tag_mul _ _

lemma comp (e : U.RepresentsImage p q a m n) {b : DerivedHom y z} {l : U.morphismClasses z}
    (e' : U.RepresentsImage p q b n l) : U.RepresentsImage p q (a ≫ b) m l := by
  obtain ⟨u, rfl, rfl⟩ := e
  obtain ⟨v, h, rfl⟩ := e'
  cases ArrowMonoid.tag_inj h
  exact ⟨u, rfl, congrArg (U.tagClass p q) (U.mapClass_comp p q a b u)⟩

lemma move (α : U.evaluate ⟶ V.evaluate) (e : U.RepresentsImage p q a m n) :
    V.RepresentsImage (U.move V α p) (U.move V α q) a
      ((α.app x).monoidMap m) ((α.app y).monoidMap n) := by
  obtain ⟨u, rfl, rfl⟩ := e
  exact ⟨_, (MarkedDG.Hom.monoidMap_tag _ u).symm,
    (congrArg ArrowMonoid.tag (U.mapClass_move V p q α a u)).trans (MarkedDG.Hom.monoidMap_tag _ _).symm⟩

lemma rev {b : DerivedHom y x} (h : a ≫ b = 𝟙 _) (e : U.RepresentsImage p q a m n) :
    U.RepresentsImage p q b n m := by
  obtain ⟨_, d⟩ := U.representsImage_of_read p q b e.right
  have k := e.comp d
  rw [h] at k
  exact k.unique (U.representsImage_id p q e.left) ▸ d

end RepresentsImage

lemma representsImage_ho {f : x ⟶ y} {m : U.morphismClasses x} {n : U.morphismClasses y}
    (hm : ArrowMonoid.Represents (U.label p x) (U.label q x) m)
    (e : (U.tag p f).val * n = (U.evaluate.map f).monoidMap m * (U.tag q f).val) :
    U.RepresentsImage p q (ho f) m n := by
  obtain ⟨u, rfl⟩ := hm
  exact ⟨u, rfl, (U.tag p f).isUnit.mul_left_cancel
    ((U.mapClass_strict p q f u).trans e.symm)⟩

def TransportsId (a : DerivedHom x y) := U.RepresentsImage p q a 1 1

lemma transportsId_ho (f : x ⟶ y) (l : U.label p x = U.label q x)
    (t : U.tag p f = U.tag q f) :
    U.TransportsId p q (ho f) :=
  U.representsImage_ho p q (ArrowMonoid.represents_one.mpr l) (by rw [map_one, t, mul_one, one_mul])

lemma transportsId_pull {F : B ⥤ A} (d : Homotopical F) {x y : B} (a : DerivedHom x y) :
    U.TransportsId p q (d.map a) ↔ (U.pull d).TransportsId (U.changeLabel d p)
      (U.changeLabel d q) a :=
  U.representsImage_pull p q d a

namespace TransportsId
variable {U p q r} {a : DerivedHom x y}

lemma left (e : U.TransportsId p q a) : U.label p x = U.label q x :=
  ArrowMonoid.represents_one.mp (RepresentsImage.left e)

lemma right (e : U.TransportsId p q a) : U.label p y = U.label q y :=
  ArrowMonoid.represents_one.mp (RepresentsImage.right e)

lemma comp {b : DerivedHom y z} (e : U.TransportsId p q a) (d : U.TransportsId p q b) :
    U.TransportsId p q (a ≫ b) := RepresentsImage.comp e d

lemma rev {b : DerivedHom y x} (e : U.TransportsId p q a) (h : a ≫ b = 𝟙 _) :
    U.TransportsId p q b := RepresentsImage.rev h e

lemma symm (e : U.TransportsId p q a) : U.TransportsId q p a := by
  obtain ⟨n, d⟩ := U.representsImage_of_read q p a (ArrowMonoid.represents_one.mpr e.left.symm)
  have k := RepresentsImage.mul e d
  rw [one_mul, one_mul] at k
  rw [k.unique (U.representsImage_one p _)] at d
  exact d

lemma move (α : U.evaluate ⟶ V.evaluate) (e : U.TransportsId p q a) :
    V.TransportsId (U.move V α p) (U.move V α q) a := by
  have k := RepresentsImage.move V α e
  rw [map_one, map_one] at k
  exact k

end TransportsId

lemma RepresentsImage.transport_endpoints {U : Evaluation A} {p q : U.Spot} {p' q' : U.Spot}
    {a : DerivedHom x y} {m : U.morphismClasses x} {n : U.morphismClasses y}
    (e : U.RepresentsImage p q a m n)
    (l : U.TransportsId p p' a) (r : U.TransportsId q q' a) :
    U.RepresentsImage p' q' a m n := by
  have k := (RepresentsImage.mul l.symm e).mul r
  rwa [one_mul, one_mul, mul_one, mul_one] at k

end Evaluation

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Function (Bijective)
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode tensor Cochain.coh

universe u v u' v'
variable {A : Type u} [Category.{v} A] [Relative A]
  {B : Type u'} [Category.{v'} B] [Relative B]
  {I K : Type}

open MonoidalCategory

/-! ## Tensor view -/

/-- Edge tensors. -/
lemma fullModel_inc_tensor (X Y : LabelledDG) :
    (X ⊗ Y).fullModel.inc = X.fullModel.inc ⊗ₘ Y.fullModel.inc := by
  let pick (Z : LabelledDG) : Z.sub.dgCat ⟶ Z.base.dgCat := Z.base.dg.inclusionFunctor Z.mark
  have k : pick X ⊗ₘ pick Y = pick (X ⊗ Y) :=
    CategoryTheory.DGCat.DGFunctor.ext' rfl (fun _ _ => heq_of_eq Tensor.id)
  have b := MarkedDG.strict_tensor (pick X) (pick Y)
  rw [k] at b
  exact b

lemma fullModel_tensor (X Y : LabelledDG) : (X ⊗ Y).fullModel = X.fullModel.tensor Y.fullModel := by
  suffices ∀ {Z : LabelledDG}
      {a b : Z.FullModel Z.sub}, a.inc = b.inc → a.label = b.label → a = b from
    this (fullModel_inc_tensor X Y) rfl
  intro Z a b h k
  cases a; cases b; cases h; cases k; rfl

namespace Evaluation

/-- Tensor of functors to a monoidal category. -/
def pointwiseTensorFunctor {C : Type*} [Category* C] {D : Type*} [Category* D] [MonoidalCategory D]
    (S T : C ⥤ D) : C ⥤ D where
  obj x := S.obj x ⊗ T.obj x
  map f := S.map f ⊗ₘ T.map f
  map_id x := by rw [S.map_id,T.map_id,id_tensorHom_id]
  map_comp _ _ := by rw [S.map_comp,T.map_comp,tensorHom_comp_tensorHom]

variable (U V : Evaluation A) {x y : A}

def tensorProduct : Evaluation A where
  evaluate := pointwiseTensorFunctor U.evaluate V.evaluate
  ff w := (U.ff w).tensor (V.ff w)

abbrev transportedLabel (p : U.Spot) (f : x ⟶ y) : (U.evaluate.obj y).Obj :=
  (U.evaluate.map f).obj (U.label p x)

def tensorMark (p : U.Spot) (q : V.Spot) : (U.tensorProduct V).Spot where
  atObj x := (U.label p x, V.label q x)
  witness f := ArrowUnit.tensorCode (U.transportedLabel p f) (V.transportedLabel q f) (U.tag p f) (V.tag q f)
  relates f := (U.say p f).tensorCode (V.say q f)
  witness_id _ := by rw [tag_id,tag_id,ArrowUnit.tensorCode_one]
  witness_comp f g := by
    change ArrowUnit.tensorCode (U.transportedLabel p (f ≫ g)) _ _ _ =
      (U.evaluate.map g ⊗ₘ V.evaluate.map g).arrowUnit (ArrowUnit.tensorCode _ _ _ _) * ArrowUnit.tensorCode _ _ _ _
    unfold transportedLabel
    erw [MarkedDG.tensor_arrowUnit _ _ (U.say p f) (V.say q f), tag_comp, tag_comp,
      U.evaluate.map_comp, V.evaluate.map_comp]
    exact ArrowUnit.tensorCode_mul ((U.evaluate.map g).representsIso (U.say p f)) (U.say p g)
      ((V.evaluate.map g).representsIso (V.say q f)) (V.say q g)

section
variable (p : I → U.Spot) (q : K → V.Spot)

def pairLabels (ij : I × K) := U.tensorMark V (p ij.1) (q ij.2)

lemma markedObject_tensorProduct (x : A) :
    (U.tensorProduct V).markedObject (U.pairLabels V p q) x = (U.markedObject p x).tensor
      (V.markedObject q x) :=
  fullModel_tensor ((U.labelFun p).obj x) ((V.labelFun q).obj x)

lemma mapRepresentative_tensorProduct (f : x ⟶ y) :
    (U.tensorProduct V).mapRepresentative (U.pairLabels V p q) f =
    U.mapRepresentative p f ⊗ₘ V.mapRepresentative q f := by
  have h := (U.tensorProduct V).read (U.pairLabels V p q) f
  erw [markedObject_tensorProduct, markedObject_tensorProduct] at h
  exact h.transfer ((U.read p f).tensor (V.read q f)) rfl

lemma mapMarked_tensorProduct (a : DerivedHom x y) :
    (U.tensorProduct V).mapMarked (U.pairLabels V p q) a =
    U.mapMarked p a ⊗ₘ V.mapMarked q a := by
  have h := Ho.naturality ((U.tensorProduct V).derivedEval (U.pairLabels V p q))
    (pointwiseTensorFunctor (U.derivedEval p) (V.derivedEval q)) (fun _ => 𝟙 _)
    (fun f => by
      erw [comp_id, id_comp]
      change (U.tensorProduct V).mapMarked (U.pairLabels V p q) (ho f) =
        U.mapMarked p (ho f) ⊗ₘ V.mapMarked q (ho f)
      rw [mapMarked_ho, mapMarked_ho, mapMarked_ho]
      exact U.mapRepresentative_tensorProduct V p q f) a
  erw [comp_id, id_comp] at h
  exact h

end

lemma mapClass_tensorProduct (p p' : U.Spot) (q q' : V.Spot)
    (a : DerivedHom x y) (u : U.homology p p' x) (v : V.homology q q' x) :
    (U.tensorProduct V).mapClass (U.tensorMark V p q) (U.tensorMark V p' q') a
        (MarkedDG.tensorClass u v) =
    MarkedDG.tensorClass (U.mapClass p p' a u) (V.mapClass q q' a v) := by
  let s := U.two p p'
  let t := V.two q q'
  have k := MarkedDG.tensor_pair

    (U.mapMarked s a) (V.mapMarked t a)
    (show (U.fullSubcategory s x).cohomHom false true from u)
    (show (V.fullSubcategory t x).cohomHom false true from v)
  have g := ArrowMonoid.tag_inj (same_map _ _ (U.mapMarked_tensorProduct V s t a)
    (i := (false, false)) (j := (true, true)) (MarkedDG.tensorClass u v))
  have e := g.trans k
  have l :=
    (U.tensorProduct V).mapMarked_map (U.pairLabels V s t) a (false, false) (true, true)
      (MarkedDG.tensorClass u v)
  have e' := l.symm.trans e
  exact e'

end Evaluation

end Holonomy

end

end OAI.Geometry.ExoticSphere
