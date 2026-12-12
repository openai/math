import OAI.CategoryTheory.DG.MarkedComparison

/-!
A DG category presents a graded cohomology category. Passing to cohomology sends each marked arrow
to a graded functor.
-/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

/-- Graded categories, presented by DG categories via cohomology. -/
structure DG.CohomologyCat where
  Obj : Type
  dg : Morita.IndexedCategory Obj

abbrev BigradedDG.Morita.IndexedCategory.asBimoduleObject {I : Type}
    (A : Morita.IndexedCategory I) :
    DG.CohomologyCat := ⟨I, A⟩

abbrev DG.MarkedDG.cohomologyObj (X : DG.MarkedDG) : CohomologyCat := X.dg.asBimoduleObject

namespace DG.CohomologyCat

variable {W X Y Z : CohomologyCat}

/-- Graded H-functor. -/
structure Hom (X Y : CohomologyCat) where
  obj : X.Obj → Y.Obj
  map : ∀ {i j}, Morita.CohomologyMap (X.dg.homComplex i j) (Y.dg.homComplex (obj i) (obj j))
  map_one (i : X.Obj) : map (X.dg.one i) = Y.dg.one (obj i)
  map_mul {i j k} (y : X.dg.cohomHom j k) (x : X.dg.cohomHom i j) :
    map (y ⋄ x) = map y ⋄ map x

def Hom.id (X : CohomologyCat) : CohomologyCat.Hom X X :=
  ⟨fun i => i, .id _, fun _ => rfl, fun _ _ => rfl⟩

def Hom.comp (f : CohomologyCat.Hom X Y) (g : CohomologyCat.Hom Y Z) : CohomologyCat.Hom X Z :=
  ⟨fun i => g.obj (f.obj i), g.map.comp f.map,
   fun i => by rw [Morita.CohomologyMap.comp_apply,f.map_one,g.map_one],
   fun y x => by rw [Morita.CohomologyMap.comp_apply,f.map_mul,g.map_mul]; rfl⟩

instance : Category.{0} CohomologyCat where
  Hom := CohomologyCat.Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma id_obj (X : CohomologyCat) : (𝟙 X : X ⟶ X).obj = id := rfl

lemma comp_obj (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).obj = g.obj ∘ f.obj := rfl

lemma id_map {i j} (x : X.dg.cohomHom i j) : (𝟙 X : X ⟶ X).map x = x := rfl

lemma comp_map (f : X ⟶ Y) (g : Y ⟶ Z) {i j} (x : X.dg.cohomHom i j) :
    (f ≫ g).map x = g.map (f.map x) := rfl

def labels : CohomologyCat ⥤ Type where
  obj := CohomologyCat.Obj
  map f := ↾f.obj

open ArrowMonoid ArrowUnit

lemma ext {f g : X ⟶ Y} (h : ∀ i, f.obj i = g.obj i)
    (m : ∀ i j (x : X.dg.cohomHom i j), tag (f.map x) = tag (g.map x)) : f = g := by
  change CohomologyCat.Hom X Y at f g
  cases f with | mk f f₁ =>
    cases g with | mk g g₁ =>
      obtain rfl : f = g := funext h
      obtain rfl : @f₁ = @g₁ := by
        funext i j
        exact DFunLike.ext _ _ (fun x => tag_inj (m i j x))
      rfl

namespace Hom
variable (f : X ⟶ Y)

def onIso {i j} (p : Morita.CohomologyIso X.dg i j) :
    Morita.CohomologyIso Y.dg (f.obj i) (f.obj j) where
  val := f.map p.val
  inv := f.map p.inv
  degree := f.map.map_degree p.degree
  inv_degree := f.map.map_degree p.inv_degree
  inverse_laws := ⟨by rw [← map_mul, p.inverse_laws.1, map_one], by rw [← map_mul, p.inverse_laws.2, map_one]⟩

def monoidMap : ArrowMonoid X.dg →* ArrowMonoid Y.dg :=
  ArrowMonoid.lift (fun _ _ x => tag (f.map x))
    (fun _ => by rw [map_one, tag_one])
    (fun _ _ _ _ _ => by rw [map_mul, tag_mul])

lemma monoidMap_tag {i j} (x : X.dg.cohomHom i j) : f.monoidMap (tag x) = tag (f.map x) := rfl

lemma read {i j} {m : ArrowMonoid X.dg} (h : Represents i j m) :
    Represents (f.obj i) (f.obj j) (f.monoidMap m) := by
  obtain ⟨x, rfl⟩ := h
  exact represents_tag (f.map x)

def arrowUnit : ArrowUnit X.dg →* ArrowUnit Y.dg := Units.map f.monoidMap

lemma val_arrowUnit (t : ArrowUnit X.dg) : (f.arrowUnit t : ArrowMonoid Y.dg) = f.monoidMap t := rfl

lemma representsIso {i j} {t : ArrowUnit X.dg} (h : RepresentsIso i j t) :
    RepresentsIso (f.obj i) (f.obj j) (f.arrowUnit t) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨f.onIso p, Units.ext rfl⟩

end Hom

lemma monoidMap_ext {f g : X ⟶ Y} (h : ∀ i, f.obj i = g.obj i)
    (m : ∀ i j n, Represents i j n → f.monoidMap n = g.monoidMap n) : f = g :=
  ext h (fun i j x => m i j _ (represents_tag x))

lemma id_monoidMap_hom (X : CohomologyCat) : (𝟙 X : X ⟶ X).monoidMap = MonoidHom.id _ :=
  ArrowMonoid.hom_ext _ _ (fun _ _ _ => rfl)

lemma comp_monoidMap_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).monoidMap = g.monoidMap.comp f.monoidMap :=
  ArrowMonoid.hom_ext _ _ (fun _ _ _ => rfl)

lemma id_monoidMap (t : ArrowMonoid X.dg) : (𝟙 X : X ⟶ X).monoidMap t = t := by
  rw [id_monoidMap_hom]; rfl

lemma comp_monoidMap (f : X ⟶ Y) (g : Y ⟶ Z) (t : ArrowMonoid X.dg) :
    (f ≫ g).monoidMap t = g.monoidMap (f.monoidMap t) := by rw [comp_monoidMap_hom]; rfl

lemma id_arrowUnit (t : ArrowUnit X.dg) : (𝟙 X : X ⟶ X).arrowUnit t = t :=
  Units.ext (id_monoidMap _)

lemma comp_arrowUnit (f : X ⟶ Y) (g : Y ⟶ Z) (t : ArrowUnit X.dg) :
    (f ≫ g).arrowUnit t = g.arrowUnit (f.arrowUnit t) := Units.ext (comp_monoidMap ..)

end DG.CohomologyCat

namespace DG.MarkedDG
variable {X Y Z : MarkedDG}

def Hom.cohomology (f : X ⟶ Y) : X.cohomologyObj ⟶ Y.cohomologyObj :=
  ⟨f.obj, f.map, f.map_one, f.map_mul⟩

lemma Hom.cohomology_obj (f : X ⟶ Y) : f.cohomology.obj = f.obj := rfl

lemma Hom.cohomology_arrowUnit (f : X ⟶ Y) : f.cohomology.arrowUnit = f.arrowUnit := rfl

lemma id_cohomology (X : MarkedDG) : (𝟙 X : X ⟶ X).cohomology = 𝟙 X.cohomologyObj :=
  CohomologyCat.ext (fun _ => rfl) (fun _ _ x => congrArg ArrowMonoid.tag (id_map x))

lemma comp_cohomology (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).cohomology = f.cohomology ≫ g.cohomology :=
  CohomologyCat.ext (fun _ => rfl) (fun _ _ x => congrArg ArrowMonoid.tag (comp_map f g x))

def cohomology : MarkedDG ⥤ CohomologyCat where
  obj := cohomologyObj
  map := Hom.cohomology
  map_id := id_cohomology
  map_comp := comp_cohomology

end DG.MarkedDG

namespace DG

open ArrowMonoid ArrowUnit
variable {W X Y Z : CohomologyCat}
variable {f g h : X ⟶ Y} {p q : X.Obj → ArrowUnit Y.dg}

/-- Natural isomorphism on H with given components. -/
structure CohomologyCat.Comparison (f g : X ⟶ Y) (p : X.Obj → ArrowUnit Y.dg) : Prop where
  representsIso (i) : RepresentsIso (f.obj i) (g.obj i) (p i)
  natural {i j} {m} : Represents i j m → ↑(p i) * g.monoidMap m = f.monoidMap m * ↑(p j)

namespace CohomologyCat.Comparison

lemma natural_arrowUnit (a : Comparison f g p) {i j} {t} (h : RepresentsIso i j t) :
    p i * g.arrowUnit t = f.arrowUnit t * p j := Units.ext (a.natural h.represents)

lemma congr (a : Comparison f g p) (e : ∀ i, p i = q i) : Comparison f g q :=
  funext e ▸ a

lemma refl (f : X ⟶ Y) : Comparison f f 1 :=
  ⟨fun _ => representsIso_one.mpr rfl, fun _ => by simp⟩

lemma symm (a : Comparison f g p) : Comparison g f p⁻¹ := by
  refine ⟨fun i => (a.representsIso i).inv, ?_⟩
  intro i j m hm
  apply (p i).isUnit.mul_left_cancel
  simp only [Pi.inv_apply]
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, a.natural hm,
      mul_assoc, Units.mul_inv, mul_one]

lemma trans (a : Comparison f g p) (b : Comparison g h q) : Comparison f h (p * q) := by
  refine ⟨fun i => (a.representsIso i).mul (b.representsIso i), ?_⟩
  intro i j m hm
  simp only [Pi.mul_apply, Units.val_mul]
  rw [mul_assoc, b.natural hm, ← mul_assoc, a.natural hm, mul_assoc]

lemma pre (a : Comparison f g p) (e : W ⟶ X) :
    Comparison (e ≫ f) (e ≫ g) (fun i => p (e.obj i)) := by
  refine ⟨fun i => a.representsIso (e.obj i), ?_⟩
  intro i j m hm
  rw [comp_monoidMap, comp_monoidMap, a.natural (e.read hm)]

lemma post (a : Comparison f g p) (e : Y ⟶ Z) :
    Comparison (f ≫ e) (g ≫ e) (fun i => e.arrowUnit (p i)) := by
  refine ⟨fun i => e.representsIso (a.representsIso i), ?_⟩
  intro i j m hm
  rw [comp_monoidMap, comp_monoidMap, Hom.val_arrowUnit, Hom.val_arrowUnit,
      ← map_mul, ← map_mul, a.natural hm]

end CohomologyCat.Comparison

lemma CohomologyCat.comparison_one : Comparison f g 1 ↔ f = g := by
  constructor
  · intro a
    exact monoidMap_ext (fun i => representsIso_one.mp (a.representsIso i)) (fun _ _ _ hm => by
      simpa using (a.natural hm).symm)
  · rintro rfl
    exact CohomologyCat.Comparison.refl _

lemma CohomologyCat.Comparison.eq (a : Comparison f g p) (b : Comparison f h p) : g = h :=
  comparison_one.mp (by simpa using a.symm.trans b)

lemma MarkedDG.Comparison.cohomology {A B : MarkedDG} {f g : A ⟶ B} {p}
    (h : MarkedDG.Comparison f g p) : CohomologyCat.Comparison f.cohomology g.cohomology p :=
  ⟨h.representsIso, fun hm => h.natural hm⟩

namespace CohomologyCat.Hom
variable (f : X ⟶ Y) (g : X.Obj → Y.Obj)

/-- Change the label function along H isos. -/
def retag (e : ∀ i, Morita.CohomologyIso Y.dg (f.obj i) (g i)) : X ⟶ Y where
  obj := g
  map {i j} :=
    (Morita.CohomologyMap.atLeft (Y.dg.compPair ..) (e j).degree).comp
      ((Morita.CohomologyMap.atRight (Y.dg.compPair ..) (e i).inv_degree).comp f.map)
  map_one i := by
    change (e i).val ⋄ f.map (X.dg.one i) ⋄ (e i).inv = _
    rw [map_one, Morita.id_cohomComp, (e i).inverse_laws.1]
  map_mul {i j k} y x := by
    change (e k).val ⋄ f.map (y ⋄ x) ⋄ (e i).inv =
      ((e k).val ⋄ f.map y ⋄ (e j).inv) ⋄ (e j).val ⋄ f.map x ⋄ (e i).inv
    rw [map_mul]
    simp only [Morita.cohomComp_assoc]
    rw [← Morita.cohomComp_assoc (e j).inv, (e j).inverse_laws.2, Morita.id_cohomComp]

lemma comparison_retag (e : ∀ i, Morita.CohomologyIso Y.dg (f.obj i) (g i)) :
    Comparison f (f.retag g e) (fun i => ofIso (e i)) := by
  refine ⟨fun i => representsIso_ofIso (e i), ?_⟩
  rintro i j m ⟨x, rfl⟩
  rw [monoidMap_tag, monoidMap_tag, val_ofIso, val_ofIso]
  change tag (e i).val * tag ((e j).val ⋄ f.map x ⋄ (e i).inv) = _
  rw [← tag_mul, ← tag_mul, Morita.cohomComp_assoc, Morita.cohomComp_assoc, (e i).inverse_laws.2,
      Morita.cohomComp_id]

variable (p : X.Obj → ArrowUnit Y.dg) (hp : ∀ i, RepresentsIso (f.obj i) (g i) (p i))

def shift : X ⟶ Y := f.retag g (fun i => (hp i).iso)

lemma comparison_shift : Comparison f (f.shift g p hp) p :=
  (f.comparison_retag g _).congr (fun i => (hp i).arrowUnit_iso)

end CohomologyCat.Hom

def CohomologyCat.QuasiFullyFaithful (f : X ⟶ Y) : Prop :=
  ∀ i j, Bijective (f.map (i := i) (j := j))

lemma CohomologyCat.QuasiFullyFaithful.comp {f : X ⟶ Y} {g : Y ⟶ Z} (a : QuasiFullyFaithful f)
    (b : QuasiFullyFaithful g) :
    QuasiFullyFaithful (f ≫ g) := by
  intro i j
  rw [funext (comp_map f g)]
  exact (b _ _).comp (a i j)

variable {i j : X.Obj}

lemma CohomologyCat.QuasiFullyFaithful.monoidMap_inj {a : X ⟶ Y} (fa : QuasiFullyFaithful a)
    {m n : ArrowMonoid X.dg}
    (hm : Represents i j m) (hn : Represents i j n) (h : a.monoidMap m = a.monoidMap n) : m =
      n := by
  obtain ⟨x, rfl⟩ := hm
  obtain ⟨y, rfl⟩ := hn
  rw [CohomologyCat.Hom.monoidMap_tag, CohomologyCat.Hom.monoidMap_tag] at h
  rw [(fa _ _).injective (tag_inj h)]

lemma CohomologyCat.QuasiFullyFaithful.arrowUnit_inj {a : X ⟶ Y} (fa : QuasiFullyFaithful a)
    {m n : ArrowUnit X.dg}
    (hm : RepresentsIso i j m) (hn : RepresentsIso i j n) (h : a.arrowUnit m = a.arrowUnit n) : m =
      n :=
  Units.ext (fa.monoidMap_inj hm.represents hn.represents (congrArg Units.val h))

lemma CohomologyCat.QuasiFullyFaithful.monoidMap_surj {a : X ⟶ Y} (fa : QuasiFullyFaithful a)
    {n : ArrowMonoid Y.dg}
    (hn : Represents (a.obj i) (a.obj j) n) :
    ∃ m, Represents i j m ∧ a.monoidMap m = n := by
  obtain ⟨y, rfl⟩ := hn
  obtain ⟨x, rfl⟩ := (fa _ _).surjective y
  exact ⟨_, represents_tag x, rfl⟩

lemma CohomologyCat.QuasiFullyFaithful.arrowUnit_surj {a : X ⟶ Y} (fa : QuasiFullyFaithful a)
    {n : ArrowUnit Y.dg}
    (hn : RepresentsIso (a.obj i) (a.obj j) n) :
    ∃ m, RepresentsIso i j m ∧ a.arrowUnit m = n := by
  obtain ⟨q, rfl⟩ := hn
  obtain ⟨x, hx⟩ := (fa i j).surjective q.val
  obtain ⟨y, hy⟩ := (fa j i).surjective q.inv
  have xg := a.map.reflects_degree (fa i j).injective (hx.symm ▸ q.degree)
  have yg := a.map.reflects_degree (fa j i).injective (hy.symm ▸ q.inv_degree)
  have he : Morita.AreInverses x y :=
    ⟨(fa j j).injective (by rw [a.map_mul, hx, hy, a.map_one, q.inverse_laws.1]),
     (fa i i).injective (by rw [a.map_mul,hx,hy,a.map_one,q.inverse_laws.2])⟩
  let p : Morita.CohomologyIso X.dg i j := ⟨x, xg, y, yg, he⟩
  exact ⟨ofIso p, representsIso_ofIso p, Units.ext (congrArg tag hx)⟩

namespace CohomologyCat.QuasiFullyFaithful
variable {g : Y ⟶ Z} (ff : QuasiFullyFaithful g)
include ff

lemma lift_exists (h : X ⟶ Z) (f : X.Obj → Y.Obj)
    (hf : ∀ i, h.obj i = g.obj (f i)) :
    ∃ a : X ⟶ Y, a.obj = f ∧ a ≫ g = h := by
  change CohomologyCat.Hom X Z at h
  cases h with | mk ob m m₁ m₂ =>
    obtain rfl : ob = fun i => g.obj (f i) := funext hf
    let l : X ⟶ Y := {
      obj := f
      map := (g.map.inv (ff _ _)).comp m
      map_one i := (ff _ _).injective (by
        rw [g.map_one, Morita.CohomologyMap.comp_apply, Morita.CohomologyMap.apply_inv, m₁])
      map_mul y x := (ff _ _).injective (by
        rw [g.map_mul]; simp only [Morita.CohomologyMap.comp_apply, Morita.CohomologyMap.apply_inv, m₂]) }
    exact ⟨l, rfl, ext (fun _ => rfl) (fun _ _ x =>
      congrArg tag (g.map.apply_inv (ff _ _) (m x)))⟩

lemma cancel {a b : X ⟶ Y} (hab : ∀ i, a.obj i = b.obj i) (e : a ≫ g = b ≫ g) :
    a = b := by
  refine monoidMap_ext hab ?_
  intro i j m hm
  apply ff.monoidMap_inj (a.read hm) (by rw [hab, hab]; exact b.read hm)
  rw [← comp_monoidMap, ← comp_monoidMap, e]

lemma comparison {a b : X ⟶ Y} {p : X.Obj → ArrowUnit Y.dg}
    (hp : ∀ i, RepresentsIso (a.obj i) (b.obj i) (p i))
    (e : Comparison (a ≫ g) (b ≫ g) (fun i => g.arrowUnit (p i))) :
    Comparison a b p := by
  let c := a.shift b.obj p hp
  have v : Comparison a c p := a.comparison_shift _ _ _
  have eq : c = b := ff.cancel (fun _ => rfl) ((v.post g).eq e)
  rwa [eq] at v

lemma comparison_lift {a b : X ⟶ Y} {q : X.Obj → ArrowUnit Z.dg}
    (e : Comparison (a ≫ g) (b ≫ g) q) :
    ∃ p, Comparison a b p ∧ ∀ i, g.arrowUnit (p i) = q i := by
  choose p hp hq using fun i => ff.arrowUnit_surj (i := a.obj i) (j := b.obj i) (e.representsIso i)
  exact ⟨p, ff.comparison hp (e.congr fun i => (hq i).symm), hq⟩

lemma isIso (bij : Bijective g.obj) : IsIso g := by
  let e := Equiv.ofBijective g.obj bij
  obtain ⟨a, ha, eq⟩ := ff.lift_exists (𝟙 Z) e.symm (fun i => (e.apply_symm_apply i).symm)
  refine ⟨a, ff.cancel ?_ ?_, eq⟩
  · intro i
    rw [comp_obj, id_obj, ha]
    exact e.symm_apply_apply i
  · rw [assoc, eq, id_comp, comp_id]

end CohomologyCat.QuasiFullyFaithful

lemma CohomologyCat.qff_id (X : CohomologyCat) : QuasiFullyFaithful (𝟙 X) := by
  intro i j
  rw [funext id_map]
  exact Function.bijective_id

lemma CohomologyCat.obj_bij_of_iso (a : X ⟶ Y) [IsIso a] : Bijective a.obj :=
  (isIso_iff_bijective (labels.map a)).mp inferInstance

lemma CohomologyCat.qff_of_iso (a : X ⟶ Y) [IsIso a] : QuasiFullyFaithful a := by
  intro i j
  constructor
  · intro x y eq
    apply tag_inj
    calc
      _ = (inv a).monoidMap (a.monoidMap (tag x)) := by rw [← comp_monoidMap, IsIso.hom_inv_id, id_monoidMap]
      _ = (inv a).monoidMap (a.monoidMap (tag y)) := by rw [CohomologyCat.Hom.monoidMap_tag a,CohomologyCat.Hom.monoidMap_tag a,eq]
      _ = _ := by rw [← comp_monoidMap,IsIso.hom_inv_id,id_monoidMap]
  · intro y
    have h := (inv a).read (represents_tag y)
    have e (i) : (inv a).obj (a.obj i) = i :=
      congrFun (congrArg (fun f => f.obj) (IsIso.hom_inv_id a)) i
    rw [e, e] at h
    refine ⟨h.hom, tag_inj ?_⟩
    rw [← CohomologyCat.Hom.monoidMap_tag, h.tag_hom, ← comp_monoidMap, IsIso.inv_hom_id,
        id_monoidMap]

lemma CohomologyCat.Comparison.qff {a b : X ⟶ Y} {p : X.Obj → ArrowUnit Y.dg}
    (e : Comparison a b p) (ha : QuasiFullyFaithful a) : QuasiFullyFaithful b := by
  intro i j
  constructor
  · intro x y eq
    apply tag_inj
    apply ha.monoidMap_inj (represents_tag x) (represents_tag y)
    have en := e.natural (represents_tag x)
    have hy : b.monoidMap (tag x) = b.monoidMap (tag y) := by rw [CohomologyCat.Hom.monoidMap_tag,CohomologyCat.Hom.monoidMap_tag,eq]
    rw [hy, e.natural (represents_tag y)] at en
    exact (p j).isUnit.mul_right_cancel en.symm
  · intro y
    obtain ⟨m, hm, h⟩ :=
      ha.monoidMap_surj (((e.representsIso i).represents.mul (represents_tag y)).mul
          (e.representsIso j).inv.represents)
    refine ⟨hm.hom, tag_inj ?_⟩
    rw [← CohomologyCat.Hom.monoidMap_tag, hm.tag_hom]
    apply (p i).isUnit.mul_left_cancel
    rw [e.natural hm, h, mul_assoc, Units.inv_mul, mul_one]

/-- Fully faithful and essentially surjective. -/
structure CohomologyCat.DKEquivalence (a : X ⟶ Y) : Prop where
  qff : QuasiFullyFaithful a
  cover (y : Y.Obj) : ∃ x, ∃ p : ArrowUnit Y.dg, RepresentsIso y (a.obj x) p

lemma CohomologyCat.Comparison.dk {a b : X ⟶ Y} {p : X.Obj → ArrowUnit Y.dg}
    (e : Comparison a b p) (ha : DKEquivalence a) : DKEquivalence b where
  qff := e.qff ha.qff
  cover y := let ⟨x, _, h⟩ := ha.cover y; ⟨x, _, h.mul (e.representsIso x)⟩

lemma CohomologyCat.dk_of_iso (a : X ⟶ Y) [IsIso a] : DKEquivalence a where
  qff := qff_of_iso a
  cover y := by
    obtain ⟨x, rfl⟩ := (obj_bij_of_iso a).surjective y
    exact ⟨x, 1, representsIso_one.mpr rfl⟩

lemma CohomologyCat.DKEquivalence.comp {a : X ⟶ Y} {b : Y ⟶ Z} (ha : DKEquivalence a)
    (hb : DKEquivalence b) :
    DKEquivalence (a ≫ b) where
  qff := ha.qff.comp hb.qff
  cover z := by
    obtain ⟨y, _, p⟩ := hb.cover z
    obtain ⟨x, _, q⟩ := ha.cover y
    exact ⟨x, _, p.mul (b.representsIso q)⟩

lemma CohomologyCat.DKEquivalence.lift {b : Y ⟶ Z} (hb : DKEquivalence b) (h : X ⟶ Z) :
    ∃ a p, Comparison h (a ≫ b) p := by
  choose f p hp using fun i => hb.cover (h.obj i)
  let k := h.shift (fun i => b.obj (f i)) p hp
  obtain ⟨a, _, ha⟩ := hb.qff.lift_exists k f (fun _ => rfl)
  exact ⟨a, p, ha.symm ▸ h.comparison_shift _ _ _⟩

lemma CohomologyCat.DKEquivalence.of_comp_left {a : X ⟶ Y} {b : Y ⟶ Z} (hb : DKEquivalence b)
    (hc : DKEquivalence (a ≫ b)) :
    DKEquivalence a where
  qff := by
    intro i j
    obtain h := hc.qff i j
    rw [funext (comp_map a b)] at h
    exact (Function.Bijective.of_comp_iff' (hb.qff _ _) _).mp h

  cover y := by
    obtain ⟨x, _, p⟩ := hc.cover (b.obj y)
    obtain ⟨_, q, _⟩ := hb.qff.arrowUnit_surj (j := a.obj x) p
    exact ⟨x, _, q⟩

end DG

namespace DG.MarkedDG
variable {X Y Z : MarkedDG}

lemma cohomology_qff_iff (f : X ⟶ Y) :
    CohomologyCat.QuasiFullyFaithful f.cohomology ↔ QuasiFullyFaithful f := Iff.rfl

lemma cohomology_dk_iff (f : X ⟶ Y) : CohomologyCat.DKEquivalence f.cohomology ↔ DKEquivalence f :=
  ⟨fun h => ⟨h.qff, h.cover⟩, fun h => ⟨h.qff, h.cover⟩⟩

lemma cohomology_slide (f : X ⟶ Y) {g : X.cohomologyObj ⟶ Y.cohomologyObj} {p}
    (h : CohomologyCat.Comparison f.cohomology g p) :
    ∃ k, Comparison f k p ∧ k.cohomology = g :=
  let v := f.comparison_shift _ p h.representsIso
  ⟨_, v, v.cohomology.eq h⟩

lemma QuasiFullyFaithful.cohomology_lift {g : Y ⟶ Z} (ff : QuasiFullyFaithful g) {h : X ⟶ Z}
    {f : X.cohomologyObj ⟶ Y.cohomologyObj} (e : h.cohomology = f ≫ g.cohomology) :
    ∃ k, k.cohomology = f ∧ k ≫ g = h := by
  have a (i) : h.obj i = g.obj (f.obj i) :=
    congrArg (fun m => m.obj i) e
  obtain ⟨k, hk, t⟩ := ff.lift_exists h f.obj a
  refine ⟨k, CohomologyCat.QuasiFullyFaithful.cancel ((cohomology_qff_iff _).mpr ff)
      (congrFun hk) ?_, t⟩
  rwa [← comp_cohomology, t]

namespace DKEquivalence
variable {f : X ⟶ Y} (df : DKEquivalence f)
include df

/-- Precomposition is injective given H-reading. -/
lemma pre_cancel {a b : Y ⟶ Z} (m : a.cohomology = b.cohomology)
    (e : f ≫ a = f ≫ b) : a = b := by
  obtain ⟨s, p, v⟩ := df.lift (𝟙 Y)
  have l := v.symm.post a
  have r := v.symm.post b
  rw [id_comp, assoc] at l r
  rw [e] at l
  exact l.eq (r.congr (fun i => congrArg (fun k => k.arrowUnit (p⁻¹ i)) m.symm))

/-- Precomposition is surjective over any intended H-reading. -/
lemma pre_lift {h : X ⟶ Z} {g : Y.cohomologyObj ⟶ Z.cohomologyObj}
    (e : h.cohomology = f.cohomology ≫ g) :
    ∃ k, k.cohomology = g ∧ f ≫ k = h := by
  obtain ⟨s, p, u⟩ := df.lift (𝟙 Y)
  have v := u.symm
  have m := v.cohomology.post g
  rw [id_cohomology, id_comp, comp_cohomology, assoc, ← e, ← comp_cohomology] at m
  obtain ⟨k, w, t⟩ := cohomology_slide _ m
  have s' : Comparison ((f ≫ s) ≫ f) (𝟙 X ≫ f) (fun i => p⁻¹ (f.obj i)) := by
    simpa only [assoc, id_comp, comp_id] using v.pre f
  obtain ⟨q, c, hq⟩ := df.qff.comparison_lift s'
  refine ⟨k, t, (w.pre f).eq ?_⟩
  have l := c.post h
  rw [assoc, id_comp] at l
  exact l.congr fun i => show h.cohomology.arrowUnit (q i) = g.arrowUnit (p⁻¹ (f.obj i)) by
    rw [e, CohomologyCat.comp_arrowUnit, Hom.cohomology_arrowUnit, hq]

end DKEquivalence
end DG.MarkedDG

end

end OAI.CategoryTheory
