import OAI.CategoryTheory.DG.LabelledDG

/-!
Pulling back a DG category to its labels gives a fully faithful model. Its inclusion is a DK
equivalence when the labels meet every isomorphism class.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory ArrowUnit

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace LabelledDG

/-- Presentation of the full subcategory on marks. -/
structure FullModel (X : LabelledDG) (A : MarkedDG) where
  inc : A ⟶ X.base
  qff : MarkedDG.QuasiFullyFaithful inc
  label : A.Obj ≃ X.Label
  mark (x) : inc.obj x = X.mark (label x)

variable {X Y Z X' Y' : LabelledDG} {A B C A' B' : MarkedDG}

namespace FullModel

def unit : FullModel (𝟙_ LabelledDG) (𝟙_ MarkedDG) :=
  ⟨𝟙 _, MarkedDG.qff_id _, .refl _, fun _ => rfl⟩

def tensor (P : FullModel X A) (Q : FullModel Y B) : FullModel (X ⊗ Y) (A ⊗ B) :=
  ⟨P.inc ⊗ₘ Q.inc, P.qff.tensor Q.qff, P.label.prodCongr Q.label, fun z =>
    congrArg₂ Prod.mk (P.mark z.1) (Q.mark z.2)⟩

structure IsInduced (P : FullModel X A) (Q : FullModel Y B) (f : X ⟶ Y) (a : A ⟶ B) : Prop where
  label (x) : f.label (P.label x) = Q.label (a.obj x)
  comparison : MarkedDG.Comparison (P.inc ≫ f.base) (a ≫ Q.inc) (fun x => f.arrowUnit (P.label x))

variable {P : FullModel X A} {Q : FullModel Y B} {R : FullModel Z C}
    {P' : FullModel X' A'} {Q' : FullModel Y' B'}
    {f : X ⟶ Y} {a : A ⟶ B} {g : Y ⟶ Z} {b : B ⟶ C}

lemma IsInduced.transfer {f' : X ⟶ Y} {a' : A ⟶ B}
    (h : P.IsInduced Q f a) (k : P.IsInduced Q f' a') (eq : f = f') :
    a = a' := by
  subst f'
  exact Q.qff.cancel (fun x => Q.label.injective ((h.label x).symm.trans (k.label x)))
    (h.comparison.eq k.comparison)

private lemma isInducedStrictLabels
    (label : ∀ x, f.label (P.label x) = Q.label (a.obj x))
    (plain : StrictLabels f)
    (comm : P.inc ≫ f.base = a ≫ Q.inc) :
    P.IsInduced Q f a where
  label := label
  comparison := (MarkedDG.comparison_one.mpr comm).congr fun _ => (plain _).symm

lemma id (P : FullModel X A) : P.IsInduced P (𝟙 X) (𝟙 A) :=
  isInducedStrictLabels (fun _ => rfl) (StrictLabels.id _) ((comp_id _).trans (id_comp _).symm)

lemma IsInduced.comp (h : P.IsInduced Q f a) (k : Q.IsInduced R g b) :
    P.IsInduced R (f ≫ g) (a ≫ b) where
  label x := (congrArg g.label (h.label x)).trans (k.label _)
  comparison := by
    have u := h.comparison.post g.base
    rw [_root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc] at u
    have v := u.trans (k.comparison.pre a)
    rw [_root_.CategoryTheory.Category.assoc]
    refine v.congr fun x => ?_
    rw [Pi.mul_apply, comp_arrowUnit, h.label]

lemma IsInduced.tensor {f' : X' ⟶ Y'} {a' : A' ⟶ B'}
    (h : P.IsInduced Q f a) (k : P'.IsInduced Q' f' a') :
    (P.tensor P').IsInduced (Q.tensor Q') (f ⊗ₘ f') (a ⊗ₘ a') where
  label x := congrArg₂ Prod.mk (h.label x.1) (k.label x.2)
  comparison := by
    have u := h.comparison.tensor k.comparison
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom] at u
    refine u.congr fun x => ?_
    simp only [MarkedDG.comp_obj, Function.comp_apply, P.mark, P'.mark]
    rfl

lemma IsInduced.whisker (h : P.IsInduced Q f a) (R : FullModel Z C) :
    (R.tensor P).IsInduced (R.tensor Q) (Z ◁ f) (C ◁ a) :=
  (R.id).tensor h

lemma IsInduced.right (h : P.IsInduced Q f a) (R : FullModel Z C) :
    (P.tensor R).IsInduced (Q.tensor R) (f ▷ Z) (a ▷ C) :=
  h.tensor R.id

lemma assoc (P : FullModel X A) (Q : FullModel Y B) (R : FullModel Z C) :
    ((P.tensor Q).tensor R).IsInduced (P.tensor (Q.tensor R))
      (α_ _ _ _).hom (α_ _ _ _).hom :=
  isInducedStrictLabels (fun _ => rfl) (fun _ => rfl)
    (associator_naturality P.inc Q.inc R.inc)

lemma swap (P : FullModel X A) (Q : FullModel Y B) :
    (P.tensor Q).IsInduced (Q.tensor P) (β_ _ _).hom (β_ _ _).hom :=
  isInducedStrictLabels (fun _ => rfl) (fun _ => rfl)
    (BraidedCategory.braiding_naturality P.inc Q.inc)

lemma leftInv (P : FullModel X A) :
    P.IsInduced (unit.tensor P) (λ_ _).inv (λ_ _).inv :=
  isInducedStrictLabels (fun _ => rfl) (fun _ => rfl) (leftUnitor_inv_naturality P.inc)

section
variable (P : FullModel X A) (Q : FullModel Y B) (f : X ⟶ Y)

private def objectMap (x : A.Obj) := Q.label.symm (f.label (P.label x))

private lemma representsIso_objectMap (x : A.Obj) :
    RepresentsIso ((P.inc ≫ f.base).obj x) (Q.inc.obj (P.objectMap Q f x))
      (f.arrowUnit (P.label x)) := by
  rw [MarkedDG.comp_obj, Function.comp_apply, P.mark, Q.mark, objectMap, Equiv.apply_symm_apply]
  exact f.representsIso _

def arrow : A ⟶ B :=
  Q.qff.lift
    ((P.inc ≫ f.base).shift _ _ (P.representsIso_objectMap Q f))
    (P.objectMap Q f) (fun _ => rfl)

lemma isInduced : P.IsInduced Q f (P.arrow Q f) where
  label x := (Q.label.apply_symm_apply _).symm
  comparison := by
    rw [arrow, MarkedDG.QuasiFullyFaithful.lift_comp]
    exact MarkedDG.Hom.comparison_shift ..

end

def arrowIso (P : FullModel X A) (Q : FullModel Y B) (e : X ≅ Y) : A ≅ B where
  hom := P.arrow Q e.hom
  inv := Q.arrow P e.inv
  hom_inv_id := ((P.isInduced ..).comp (Q.isInduced ..)).transfer P.id e.hom_inv_id
  inv_hom_id := ((Q.isInduced ..).comp (P.isInduced ..)).transfer Q.id e.inv_hom_id

end FullModel

def sub (X : LabelledDG) : MarkedDG := (X.base.dg.restrict X.mark).indexed

def fullModel (X : LabelledDG) : FullModel X X.sub where
  inc := (X.base.dg.inclusion X.mark).markedMap
  qff := by
    change (X.base.dg.inclusion X.mark).FullyFaithful
    intro i j
    rw [funext (X.base.dg.inclusion_apply X.mark)]
    exact Function.bijective_id
  label := .refl _
  mark _ := rfl

end LabelledDG

universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

namespace LabelledDG

variable (S T : SplitDiagram J LabelledDG)

open FullModel

def induced : SplitDiagram J MarkedDG where
  obj x := (S.obj x).sub
  map hf := (S.obj _).fullModel.arrow (S.obj _).fullModel (S.map hf)
  unit he := (S.obj _).fullModel.arrowIso unit (S.unit he)
  split c := (S.obj _).fullModel.arrow ((S.obj _).fullModel.tensor (S.obj _).fullModel) (S.split c)
  map_id x := (isInduced ..).transfer ((S.obj x).fullModel.id) (S.map_id x)
  map_comp hf hg := (isInduced ..).transfer ((isInduced ..).comp (isInduced ..)) (S.map_comp hf hg)
  unit_natural hf hx hy :=
    ((isInduced ..).comp (isInduced ..)).transfer (isInduced ..) (S.unit_natural hf hx hy)
  natural cx cy hf hl hr el er :=
    ((isInduced ..).comp (isInduced ..)).transfer
      ((isInduced ..).comp ((isInduced ..).tensor (isInduced ..)))
      (S.natural cx cy hf hl hr el er)
  flip c :=
    (isInduced ..).transfer ((isInduced ..).comp (FullModel.swap ..)) (S.flip c)
  cons c eq he :=
    ((isInduced ..).comp ((isInduced ..).right _)).transfer (leftInv _) (S.cons c eq he)
  coassoc d e f g p q r :=
    ((isInduced ..).comp (((isInduced ..).right _).comp (FullModel.assoc ..))).transfer
      ((isInduced ..).comp ((isInduced ..).whisker _))
      (S.coassoc d e f g p q r)

variable {S T}

def inducedMap (f : S ⟶ T) : induced S ⟶ induced T where
  app x := (S.obj x).fullModel.arrow (T.obj x).fullModel (f.app x)
  natural ha :=
    ((isInduced ..).comp (isInduced ..)).transfer ((isInduced ..).comp (isInduced ..)) (f.natural ha)
  unit he := ((isInduced ..).comp (isInduced ..)).transfer (isInduced ..) (f.unit he)
  split c :=
    ((isInduced ..).comp (isInduced ..)).transfer ((isInduced ..).comp ((isInduced ..).tensor (isInduced ..)))
      (f.split c)

variable (J) in
def inducedFunctor : SplitDiagram J LabelledDG ⥤ SplitDiagram J MarkedDG where
  obj := induced
  map := inducedMap
  map_id S := SplitDiagram.Hom.ext <| funext fun x =>
    (isInduced (S.obj x).fullModel _ _).transfer ((S.obj x).fullModel.id) rfl
  map_comp _ _ := SplitDiagram.Hom.ext <| funext fun _ =>
    (isInduced ..).transfer ((isInduced ..).comp (isInduced ..)) rfl

end LabelledDG

lemma SplitDiagram.iso_of_app {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {X Y : SplitDiagram J C} (f : X ⟶ Y) (h : ∀ x, IsIso (f.app x)) : IsIso f := by
  let := h
  refine ⟨{
    app := fun x => CategoryTheory.inv (f.app x)
    natural := fun hg => by
      rw [← cancel_epi (f.app _), ← f.natural_assoc hg,
        IsIso.hom_inv_id, comp_id, IsIso.hom_inv_id_assoc]
    unit := fun e => by rw [← cancel_epi (f.app _), IsIso.hom_inv_id_assoc, f.unit]
    split := fun c => by
      rw [← cancel_epi (f.app _), IsIso.hom_inv_id_assoc, f.split_assoc,
        tensorHom_comp_tensorHom, IsIso.hom_inv_id, IsIso.hom_inv_id]
      simp
  }, SplitDiagram.Hom.ext (funext (fun x => IsIso.hom_inv_id (f.app x))),
     SplitDiagram.Hom.ext (funext (fun x => IsIso.inv_hom_id (f.app x)))⟩

namespace DiagramLabelling

variable {X Y Z : SplitDiagram J MarkedDG} {L M N : SplitDiagram J Type}

def induced (s : DiagramLabelling X L) : SplitDiagram J MarkedDG :=
  (LabelledDG.inducedFunctor J).obj s.total

def inc (s : DiagramLabelling X L) (x : J) : s.induced.obj x ⟶ X.obj x :=
  (s.total.obj x).fullModel.inc

lemma qff_inc (s : DiagramLabelling X L) (x : J) : MarkedDG.QuasiFullyFaithful (s.inc x) :=
  (s.total.obj x).fullModel.qff

lemma comparison_map (s : DiagramLabelling X L) {x y : J} {f : x ⟶ y} (hf : Active f) :
    MarkedDG.Comparison (s.inc x ≫ X.map hf) (s.induced.map hf ≫ s.inc y) (s.map hf) :=
  ((s.total.obj x).fullModel.isInduced (s.total.obj y).fullModel (s.total.map hf)).comparison

lemma comparison_unit (s : DiagramLabelling X L) {x : J} (hx : IsEmpty (Slot x)) :
    MarkedDG.Comparison (s.inc x ≫ (X.unit hx).hom) (s.induced.unit hx).hom (s.unit hx) := by
  rw [← comp_id (s.induced.unit hx).hom]
  exact ((s.total.obj x).fullModel.isInduced .unit (s.total.unit hx).hom).comparison

lemma comparison_split (s : DiagramLabelling X L)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    MarkedDG.Comparison (s.inc x ≫ X.split c) (s.induced.split c ≫ (s.inc a ⊗ₘ s.inc b))
      (s.split c) :=
  ((s.total.obj x).fullModel.isInduced
    ((s.total.obj a).fullModel.tensor (s.total.obj b).fullModel) (s.total.split c)).comparison

variable {s : DiagramLabelling X L} {t : DiagramLabelling Y M} {w : DiagramLabelling Z N}
  {f : X ⟶ Y} {g : L ⟶ M} {f' : Y ⟶ Z} {g' : M ⟶ N}

def Hom.induced (a : s.Hom t f g) : s.induced ⟶ t.induced :=
  (LabelledDG.inducedFunctor J).map a.total

lemma Hom.comparison (a : s.Hom t f g) (x : J) :
    MarkedDG.Comparison (s.inc x ≫ f.app x) (a.induced.app x ≫ t.inc x) (a.arrowUnit x) :=
  ((s.total.obj x).fullModel.isInduced (t.total.obj x).fullModel (a.total.app x)).comparison

lemma induced_id (s : DiagramLabelling X L) : s.id.induced = 𝟙 _ :=
  (LabelledDG.inducedFunctor J).map_id _

lemma Hom.induced_comp (a : s.Hom t f g) (b : t.Hom w f' g') :
    (a.comp b).induced = a.induced ≫ b.induced :=
  (LabelledDG.inducedFunctor J).map_comp a.total b.total

lemma Hom.induced_cast (a : s.Hom t f g) {i : X ⟶ Y} {j : L ⟶ M}
    (e : f = i) (d : g = j) :
    (a.cast e d).induced = a.induced := by
  subst i j; rfl

lemma Hom.induced_qff (a : s.Hom t f g) (x) (h : MarkedDG.QuasiFullyFaithful (f.app x)) :
    MarkedDG.QuasiFullyFaithful (a.induced.app x) :=
  (t.qff_inc x).of_comp ((a.comparison x).qff ((s.qff_inc x).comp h))

lemma Hom.induced_iso (a : s.Hom t f g)
    (ff : ∀ x, MarkedDG.QuasiFullyFaithful (f.app x)) (bij : ∀ x, Function.Bijective (g.app x)) :
    IsIso a.induced :=
  SplitDiagram.iso_of_app _ fun x => (a.induced_qff x (ff x)).isIso (bij x)

/-- Every object is isomorphic to a marked one (on each context). -/
def EssentiallySurjective (s : DiagramLabelling X L) : Prop :=
  ∀ x (y : (X.obj x).Obj), ∃ z, ∃ p : ArrowUnit (X.obj x).dg, RepresentsIso y (s.mark x z) p

lemma essentiallySurjective_iff_inc (s : DiagramLabelling X L) :
    s.EssentiallySurjective ↔ ∀ x, MarkedDG.DKEquivalence (s.inc x) :=
  ⟨fun r x => ⟨s.qff_inc x, r x⟩, fun h x => (h x).cover⟩

lemma EssentiallySurjective.dk_inc (hs : s.EssentiallySurjective) (x) :
    MarkedDG.DKEquivalence (s.inc x) :=
  (essentiallySurjective_iff_inc s).mp hs x

lemma Hom.essentiallySurjective (a : s.Hom t f g) (df : ∀ x, MarkedDG.DKEquivalence (f.app x))
    (hs : s.EssentiallySurjective) : t.EssentiallySurjective := by
  intro x y
  obtain ⟨w, p, hp⟩ := (df x).cover y
  obtain ⟨z, q, hq⟩ := hs x w
  exact ⟨g.app x z, _, hp.mul (((f.app x).representsIso hq).mul (a.representsIso x z))⟩

lemma Hom.essentiallySurjective_left (a : s.Hom t f g)
    (ff : ∀ x, MarkedDG.QuasiFullyFaithful (f.app x)) (surj : ∀ x, Function.Surjective (g.app x))
    (ht : t.EssentiallySurjective) : s.EssentiallySurjective := by
  intro x y
  obtain ⟨w, p, hp⟩ := ht x ((f.app x).obj y)
  obtain ⟨z, rfl⟩ := surj x w
  obtain ⟨q, hq, _⟩ := (ff x).arrowUnit_surj (hp.mul (a.representsIso x z).inv)
  exact ⟨z, q, hq⟩

lemma Hom.essentiallySurjective_iff (a : s.Hom t f g) (df : ∀ x, MarkedDG.DKEquivalence (f.app x))
    (surj : ∀ x, Function.Surjective (g.app x)) :
    s.EssentiallySurjective ↔ t.EssentiallySurjective :=
  ⟨a.essentiallySurjective df, a.essentiallySurjective_left (fun x => (df x).qff) surj⟩

private lemma comparison_detect {A B A' B' : MarkedDG} {i : A ⟶ A'} {j : B ⟶ B'}
    {a : A ⟶ B} {b : A' ⟶ B'} {p}
    (h : MarkedDG.Comparison (i ≫ b) (a ≫ j) p)
    (di : MarkedDG.DKEquivalence i) (dj : MarkedDG.DKEquivalence j) :
    MarkedDG.DKEquivalence a ↔ MarkedDG.DKEquivalence b :=
  ⟨fun da => di.of_comp_right (h.symm.dk (da.comp dj)),
    fun db => dj.of_comp_left (h.dk (di.comp db))⟩

lemma EssentiallySurjective.map_dk (hs : s.EssentiallySurjective)
    {x y : J} {f : x ⟶ y} (hf : Active f) :
    MarkedDG.DKEquivalence (s.induced.map hf) ↔ MarkedDG.DKEquivalence (X.map hf) :=
  comparison_detect (s.comparison_map hf) (hs.dk_inc x) (hs.dk_inc y)

lemma EssentiallySurjective.split_dk (hs : s.EssentiallySurjective)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    MarkedDG.DKEquivalence (s.induced.split c) ↔ MarkedDG.DKEquivalence (X.split c) :=
  comparison_detect (s.comparison_split c) (hs.dk_inc x) ((hs.dk_inc a).tensor (hs.dk_inc b))

lemma Hom.induced_dk (a : s.Hom t f g) (hs : s.EssentiallySurjective) (ht : t.EssentiallySurjective)
    (x) :
    MarkedDG.DKEquivalence (a.induced.app x) ↔ MarkedDG.DKEquivalence (f.app x) :=
  comparison_detect (a.comparison x) (hs.dk_inc x) (ht.dk_inc x)

structure StrictLabels (s : DiagramLabelling X L) : Prop where
  map {x y : J} {f : x ⟶ y} (hf : Active f) (z) : s.map hf z = 1
  unit {x : J} (hx : IsEmpty (Slot x)) (z) : s.unit hx z = 1
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (z) : s.split c z = 1

def StrictLabels.embed (hs : s.StrictLabels) : s.induced ⟶ X where
  app := s.inc
  natural ha := (MarkedDG.comparison_one.mp ((s.comparison_map ha).congr (hs.map ha))).symm
  unit he := MarkedDG.comparison_one.mp ((s.comparison_unit he).congr (hs.unit he))
  split c := MarkedDG.comparison_one.mp ((s.comparison_split c).congr (hs.split c))

lemma StrictLabels.embed_iso (hs : s.StrictLabels) (bij : ∀ x, Function.Bijective (s.mark x)) :
    IsIso hs.embed :=
  SplitDiagram.iso_of_app _ fun x => (s.qff_inc x).isIso (bij x)

lemma Hom.induced_embed (a : s.Hom t f g) (ha : ∀ x z, a.arrowUnit x z = 1)
    (hs : s.StrictLabels) (ht : t.StrictLabels) :
    a.induced ≫ ht.embed = hs.embed ≫ f :=
  SplitDiagram.Hom.ext <| funext fun x => (MarkedDG.comparison_one.mp ((a.comparison x).congr (ha x))).symm

lemma strictLabels_canonical (X : SplitDiagram J MarkedDG) : (canonical X).StrictLabels :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma essentiallySurjective_canonical (X : SplitDiagram J MarkedDG) :
    (canonical X).EssentiallySurjective :=
  fun _ y => ⟨y, 1, representsIso_one.mpr rfl⟩

end DiagramLabelling

end

end OAI.CategoryTheory.DG
