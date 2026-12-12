import OAI.CategoryTheory.DG.MarkedFamily
import OAI.CategoryTheory.DG.ParameterizedKan

/-!
A compatible retraction of evaluation functors transfers equality of marked roofs in the homotopy
category.
-/

/-! ## Pushing a comparison through restriction, with points -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

section

open _root_.CategoryTheory Category
attribute [local instance] DGCat.relativeDK

namespace RoofComparison

open MarkedFamily
universe v u v' u' v'' u'' w

variable {C : Type u} [Category.{v} C] [Relative C]
  {D : Type u'} [Category.{v'} D] [Relative D]
  {E : Type u''} [Category.{v''} E] [Relative E]
  {ι : Type w}

structure MarkedFunctor (X : ι → C ⥤ MarkedDG) (Y : ι → D ⥤ MarkedDG) where
  base : C ⥤ D
  homotopical : Homotopical base
  act (i : ι) (x : C) : (X i).obj x ⟶ (Y i).obj (base.obj x)
  natural (i : ι) {x y : C} (f : x ⟶ y) :
    (X i).map f ≫ act i y = act i x ≫ (Y i).map (base.map f)

  mapComponent (i : ι) (x : C) : ArrowUnit ((X i).obj x).dg → ArrowUnit ((Y i).obj (base.obj x)).dg :=
    fun p => (act i x).arrowUnit p
  component_eq (i : ι) (x : C) (p) : mapComponent i x p = (act i x).arrowUnit p := by intros; rfl

variable {X : ι → C ⥤ MarkedDG} {Y : ι → D ⥤ MarkedDG} {Z : ι → E ⥤ MarkedDG}
variable {x y : MarkedFamily X}

attribute [local irreducible] MarkedDG.Hom.arrowUnit

namespace MarkedFunctor

def obj (S : MarkedFunctor X Y) (x : MarkedFamily X) : MarkedFamily Y :=
  ⟨S.base.obj x.base, fun i => (S.act i x.base).obj (x.mark i)⟩

def map (S : MarkedFunctor X Y) (f : x ⟶ y) : S.obj x ⟶ S.obj y :=
  ⟨S.base.map f.base, S.homotopical f.weakEq, fun i => S.mapComponent i y.base (f.arrowUnit i), by
    intro i
    let u := (Y i).map (S.base.map f.base)
    change ArrowUnit.RepresentsIso ((S.act i x.base ≫ u).obj (x.mark i)) _ _
    rw [S.component_eq, ← S.natural]
    exact (S.act i y.base).representsIso (f.representsIso i)⟩

def send (S : MarkedFunctor X Y) : MarkedFamily X ⥤ MarkedFamily Y where
  obj := S.obj
  map := S.map
  map_id a := by
    apply hom_ext (S.base.map_id _)
    intro i
    change S.mapComponent _ _ 1 = 1
    rw [S.component_eq, map_one]
  map_comp {a b c} f g := by
    apply hom_ext (S.base.map_comp ..)
    intro i
    rw [comp_arrowUnit]
    change S.mapComponent i _ _ = ((Y i).map (S.base.map g.base)).arrowUnit (S.mapComponent i _ _) *
      S.mapComponent i _ _
    rw [S.component_eq, S.component_eq, S.component_eq, comp_arrowUnit, map_mul,
          ← MarkedDG.comp_arrowUnit, S.natural, MarkedDG.comp_arrowUnit]

def comp (S : MarkedFunctor X Y) (T : MarkedFunctor Y Z) : MarkedFunctor X Z where
  base := S.base ⋙ T.base
  homotopical _ _ _ h := T.homotopical (S.homotopical h)
  act i x := S.act i x ≫ T.act i _
  natural _ _ _ _ := by rw [← assoc, S.natural, assoc, T.natural, ← assoc]; rfl
  mapComponent i x p := T.mapComponent i _ (S.mapComponent i x p)
  component_eq _ _ _ := by rw [T.component_eq,S.component_eq,MarkedDG.comp_arrowUnit]; rfl

lemma homotopicalSend (S : MarkedFunctor X Y) : Homotopical S.send :=
  fun _ _ _ _ => MarkedFamily.weakEq _

def mapDerived (S : MarkedFunctor X Y) : DerivedHom x y → DerivedHom (S.obj x) (S.obj y) :=
  S.homotopicalSend.map

lemma mapDerived_ho (S : MarkedFunctor X Y) (f : x ⟶ y) :
    S.mapDerived (ho f) = ho (S.map f) := S.homotopicalSend.map_ho _

lemma mapDerived_comp (S : MarkedFunctor X Y) {z : MarkedFamily X} (f : DerivedHom x y)
    (g : DerivedHom y z) :
    S.mapDerived (f ≫ g) = S.mapDerived f ≫ S.mapDerived g := S.homotopicalSend.map_comp ..

lemma comp_mapDerived (S : MarkedFunctor X Y) (T : MarkedFunctor Y Z) (p : DerivedHom x y) :
    (S.comp T).mapDerived p = T.mapDerived (S.mapDerived p) :=
  S.homotopicalSend.through_map T.homotopicalSend p

lemma bijective (S : MarkedFunctor X Y) (h : S.send.IsEquivalence) :
    Function.Bijective (S.mapDerived (x := x) (y := y)) := by
  have : S.homotopicalSend.lift.IsEquivalence :=
    Homotopical.equivalence S.send.asEquivalence S.homotopicalSend (fun _ _ _ _ => MarkedFamily.weakEq _)
  exact ⟨S.homotopicalSend.lift.map_injective, _root_.CategoryTheory.Functor.map_surjective _⟩

variable {x' y' : MarkedFamily X}

lemma shift (S : MarkedFunctor X Y) (e : x ⟶ x') (i : y ⟶ y') (p : DerivedHom x y) :
    S.mapDerived ((weakEq e).isoHo.homCongr (weakEq i).isoHo p) =
    (weakEq (S.map e)).isoHo.homCongr (weakEq (S.map i)).isoHo (S.mapDerived p) := by
  rw [← cancel_epi (weakEq (S.map e)).isoHo.hom, Iso.homCongr_apply, Iso.homCongr_apply,
    Iso.hom_inv_id_assoc, WeakEq.isoHo_hom, WeakEq.isoHo_hom, WeakEq.isoHo_hom,
    ← mapDerived_ho, ← mapDerived_comp, ← (weakEq e).isoHo_hom, Iso.hom_inv_id_assoc, mapDerived_comp, mapDerived_ho]

lemma bijective_iff (S : MarkedFunctor X Y) (e : x ⟶ x') (i : y ⟶ y') :
    Function.Bijective (S.mapDerived (x := x) (y := y)) ↔ Function.Bijective
      (S.mapDerived (x := x') (y := y')) := by
  exact (((weakEq (S.map e)).isoHo.homCongr
    (weakEq (S.map i)).isoHo).bijective.of_comp_iff' _).symm.trans
    ((iff_of_eq (congrArg Function.Bijective (funext (shift S e i)).symm)).trans
      (((weakEq e).isoHo.homCongr (weakEq i).isoHo).bijective.of_comp_iff _))

/-- Two signal calculations give the same tests up to bijection. -/
def IdentifiesDerivedHom (S T : MarkedFunctor X Y) (x y : MarkedFamily X) : Prop :=
  ∃ e : DerivedHom (S.obj x) (S.obj y) ≃ DerivedHom (T.obj x) (T.obj y),
    ∀ p : DerivedHom x y, e (S.mapDerived p) = T.mapDerived p

namespace IdentifiesDerivedHom

variable {S T U : MarkedFunctor X Y}

lemma symm (h : S.IdentifiesDerivedHom T x y) : T.IdentifiesDerivedHom S x y :=
  let ⟨e, he⟩ := h
  ⟨e.symm, fun p => e.symm_apply_eq.mpr (he p).symm⟩

lemma trans (h : S.IdentifiesDerivedHom T x y) (h' : T.IdentifiesDerivedHom U x y) :
    S.IdentifiesDerivedHom U x y :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := h'
  ⟨e.trans f, fun p => (congrArg f (he p)).trans (hf p)⟩

lemma eq (h : S.IdentifiesDerivedHom T x y) {p q : DerivedHom x y}
    (a : S.mapDerived p = S.mapDerived q) :
    T.mapDerived p = T.mapDerived q :=
  let ⟨e, he⟩ := h
  (he p).symm.trans ((congrArg e a).trans (he q))

lemma bijective (h : S.IdentifiesDerivedHom T x y) (a : Function.Bijective
      (S.mapDerived (x := x) (y := y))) :
    Function.Bijective (T.mapDerived (x := x) (y := y)) :=
  let ⟨e, he⟩ := h
  (iff_of_eq (congrArg Function.Bijective (funext he))).mp (e.bijective.comp a)

end IdentifiesDerivedHom

structure Comparison (S T : MarkedFunctor X Y) (j : S.base ⟶ T.base) : Prop where
  square (i : ι) (x : C) : S.act i x ≫ (Y i).map (j.app x) = T.act i x

namespace Comparison

variable {S T : MarkedFunctor X Y} {j : S.base ⟶ T.base}

def point (h : Comparison S T j) (x : MarkedFamily X) (w : WeakEq (j.app x.base)) :
    S.obj x ⟶ T.obj x :=
  ⟨_, w, fun _ => 1, fun i => ArrowUnit.representsIso_one.mpr
    (congrArg (fun p => p.obj (x.mark i)) (h.square i _))⟩

lemma across (j : S.base ⟶ T.base) (f : x ⟶ y) :
    WeakEq (j.app x.base) ↔ WeakEq (j.app y.base) :=
  (T.homotopical f.weakEq).left.symm.trans
    ((iff_of_eq (congrArg WeakEq (j.naturality f.base).symm)).trans (S.homotopical f.weakEq).right)

lemma spans (j : S.base ⟶ T.base) (p : DerivedHom x y) :
    WeakEq (j.app x.base) ↔ WeakEq (j.app y.base) := by
  induction p using DerivedHom.induct with
  | arr f => exact across j f
  | @rev _ _ f => exact (across j f).symm
  | comp _ _ a b => exact a.trans b

lemma strict (h : Comparison S T j) (w : WeakEq (j.app x.base)) (v : WeakEq (j.app y.base))
    (f : x ⟶ y) :
    S.mapDerived (ho f) ≫ ho (h.point y v) = ho (h.point x w) ≫ T.mapDerived (ho f) := by
  rw [mapDerived_ho, mapDerived_ho, ← ho_comp, ← ho_comp]
  refine congrArg ho (hom_ext (j.naturality f.base) (fun i => ?_))
  rw [comp_arrowUnit, comp_arrowUnit]
  change ((Y i).map (j.app y.base)).arrowUnit (S.mapComponent i y.base (f.arrowUnit i)) * 1 =
    ((Y i).map (T.base.map f.base)).arrowUnit 1 * T.mapComponent i y.base (f.arrowUnit i)

  rw [S.component_eq, T.component_eq, mul_one, map_one, one_mul, ← MarkedDG.comp_arrowUnit,
      h.square]

lemma mapDerived_hom_inv (S : MarkedFunctor X Y) {f : x ⟶ y} (w : WeakEq f) :
    S.mapDerived (ho f) ≫ S.mapDerived w.isoHo.inv = 𝟙 _ := by
  rw [← mapDerived_comp, ← w.isoHo_hom, w.isoHo.hom_inv_id]
  exact S.homotopicalSend.map_id _

lemma commute (h : Comparison S T j) (w : WeakEq (j.app x.base)) (v : WeakEq (j.app y.base))
    (p : DerivedHom x y) :
    S.mapDerived p ≫ ho (h.point y v) = ho (h.point x w) ≫ T.mapDerived p := by
  induction p using DerivedHom.induct with
  | arr f => exact h.strict w v f
  | @rev _ _ f hf =>
    have := isIso_path (S.mapDerived (ho f))
    rw [← cancel_epi (S.mapDerived (ho f)), ← assoc, mapDerived_hom_inv, id_comp,
      ← assoc, h.strict v w, assoc, mapDerived_hom_inv, comp_id]
  | comp p q a b =>
    have u := (spans j p).mp w
    rw [mapDerived_comp, mapDerived_comp, assoc, b u v, ← assoc, a w u, assoc]

lemma identifiesDerivedHom (h : Comparison S T j) (w : WeakEq (j.app x.base))
    (v : WeakEq (j.app y.base)) :
    S.IdentifiesDerivedHom T x y := by
  refine ⟨(weakEq (h.point x w)).isoHo.homCongr (weakEq (h.point y v)).isoHo, fun p => ?_⟩
  rw [← cancel_epi (weakEq (h.point x w)).isoHo.hom, Iso.homCongr_apply,
    Iso.hom_inv_id_assoc, WeakEq.isoHo_hom, WeakEq.isoHo_hom, h.commute]

end Comparison

end MarkedFunctor

/-- `MarkedFamily` pullback. -/
abbrev pullTests (F : C ⥤ D) (Y : ι → D ⥤ MarkedDG) : ι → C ⥤ MarkedDG :=
  fun i => F ⋙ Y i

def pushforward {F : C ⥤ D} (d : Homotopical F) (Y : ι → D ⥤ MarkedDG) :
    MarkedFunctor (pullTests F Y) Y where
  base := F
  homotopical := d
  act _ _ := 𝟙 _
  natural _ _ _ _ := by rw [comp_id,id_comp]; rfl
  mapComponent _ _ p := p
  component_eq _ _ _ := (MarkedDG.id_arrowUnit _).symm

section
variable {F G : C ⥤ D}

/-- Change of test along a base transformation. -/
def mapTests (t : F ⟶ G) (Y : ι → D ⥤ MarkedDG) :
    MarkedFunctor (pullTests F Y) (pullTests G Y) where
  base := 𝟭 _
  homotopical _ _ _ h := h
  act i x := (Y i).map (t.app x)
  natural i _ _ f := by
    change (Y i).map _ ≫ _ = _ ≫ (Y i).map (G.map f)
    rw [← (Y i).map_comp, ← (Y i).map_comp, t.naturality]

end

/-- Vertical iso over the identity. -/
def vertical (x : MarkedFamily X) (b : ∀ i, ((X i).obj x.base).Obj)
    (p : ∀ i, ArrowUnit ((X i).obj x.base).dg)
    (h : ∀ i, ArrowUnit.RepresentsIso (x.mark i) (b i) (p i)) :
    x ≅ ⟨x.base, b⟩ where
  hom := ⟨𝟙 _, WeakEq.id _, p, fun i => by rw [(X i).map_id]; exact h i⟩
  inv := ⟨𝟙 _, WeakEq.id _, fun i => (p i)⁻¹, fun i => by rw [(X i).map_id]; exact (h i).inv⟩
  hom_inv_id := by
    apply hom_ext (comp_id _)
    intro i
    rw [comp_arrowUnit, id_arrowUnit]
    change ((X i).map (𝟙 x.base)).arrowUnit (p i) * (p i)⁻¹ = 1
    rw [(X i).map_id, MarkedDG.id_arrowUnit, mul_inv_cancel]
  inv_hom_id := by
    apply hom_ext (comp_id _)
    intro i
    rw [comp_arrowUnit, id_arrowUnit]
    change ((X i).map (𝟙 x.base)).arrowUnit ((p i)⁻¹) * p i = 1
    rw [(X i).map_id, MarkedDG.id_arrowUnit, inv_mul_cancel]

namespace mapTests

omit [Relative D]

variable {F G : C ⥤ D} {t : F ⟶ G}

def PointwiseDK (t : F ⟶ G) (Y : ι → D ⥤ MarkedDG) : Prop :=
  ∀ i x, MarkedDG.DKEquivalence ((Y i).map (t.app x))

lemma lift (h : PointwiseDK t Y) (x : MarkedFamily (pullTests G Y)) :
    ∃ y : MarkedFamily (pullTests F Y), y.base = x.base ∧ Nonempty (x ≅ (mapTests t Y).obj y) := by
  choose m p hp using fun i => (h i x.base).cover (x.mark i)
  exact ⟨⟨_, m⟩, rfl, ⟨vertical x _ p hp⟩⟩

lemma equivalence (h : PointwiseDK t Y) : (mapTests t Y).send.IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨fun x => ?_⟩⟩
  · intro x y f g e
    have b : f.base = g.base := by
      have := congrArg Hom.base e
      exact this
    refine hom_ext b fun i => (h i _).1.arrowUnit_inj (f.representsIso i) ?_ ?_
    · rw [b]; exact g.representsIso i
    · exact congrArg (fun a => a.arrowUnit i) e
  · intro x y f
    let s := mapTests t Y
    let b : x.base ⟶ y.base := f.base
    have hf (i) : ArrowUnit.RepresentsIso
        ((s.act i y.base).obj (((pullTests F Y i).map b).obj (x.mark i)))
        ((s.act i y.base).obj (y.mark i)) (f.arrowUnit i) := by
      change ArrowUnit.RepresentsIso (((pullTests F Y i).map b ≫ s.act i y.base).obj (x.mark i)) _ _
      rw [s.natural]
      exact f.representsIso i
    choose p hp ep using fun i => (h i y.base).1.arrowUnit_surj (hf i)
    exact ⟨⟨b, f.weakEq, p, hp⟩, hom_ext rfl ep⟩
  · obtain ⟨y, _, ⟨e⟩⟩ := lift h x
    exact ⟨y, ⟨e.symm⟩⟩

end mapTests

namespace MarkedFunctor

lemma Comparison.post {S T : MarkedFunctor X Y} {j : S.base ⟶ T.base}
    (h : Comparison S T j) (R : MarkedFunctor Y Z) :
    Comparison (S.comp R) (T.comp R) (Functor.whiskerRight j R.base) := by
  constructor
  intro i a
  change (S.act i a ≫ R.act i _) ≫ (Z i).map (R.base.map (j.app a)) =
    T.act i a ≫ R.act i _
  rw [assoc, ← R.natural, ← assoc, h.square]

open Function

def EqualAfterMap (S : MarkedFunctor X Y) (p q : DerivedHom x y) : Prop :=
  S.mapDerived p = S.mapDerived q

lemma IdentifiesDerivedHom.equalAfterMap {S T : MarkedFunctor X Y}
    (h : S.IdentifiesDerivedHom T x y) {p q : DerivedHom x y} :
    S.EqualAfterMap p q → T.EqualAfterMap p q := h.eq

/-- Bijection on paths. -/
def BijectiveOnHom (S : MarkedFunctor X Y) (x y : MarkedFamily X) :=
  Bijective (S.mapDerived (x := x) (y := y))

lemma BijectiveOnHom.of_equivalence {S : MarkedFunctor X Y} (h : S.send.IsEquivalence) :
    S.BijectiveOnHom x y := S.bijective h

lemma IdentifiesDerivedHom.bijectiveOnHom {S T : MarkedFunctor X Y}
    (h : S.IdentifiesDerivedHom T x y) :
    S.BijectiveOnHom x y → T.BijectiveOnHom x y :=
  h.bijective

lemma BijectiveOnHom.shift {S : MarkedFunctor X Y} {x' y' : MarkedFamily X} (e : x ⟶ x')
    (i : y ⟶ y') :
    S.BijectiveOnHom x y ↔ S.BijectiveOnHom x' y' := S.bijective_iff e i

lemma EqualAfterMap.shift {S : MarkedFunctor X Y} {x' y' : MarkedFamily X} (e : x ⟶ x') (i : y ⟶ y')
    (p q : DerivedHom x y) :
    S.EqualAfterMap p q ↔ S.EqualAfterMap ((weakEq e).isoHo.homCongr (weakEq i).isoHo p)
                           ((weakEq e).isoHo.homCongr (weakEq i).isoHo q) := by
  unfold EqualAfterMap
  rw [S.shift, S.shift]
  exact (Equiv.apply_eq_iff_eq ..).symm

variable {S : MarkedFunctor X Y}

lemma equalAfterMap_comp {T : MarkedFunctor Y Z} {p q : DerivedHom x y} :
    (S.comp T).EqualAfterMap p q ↔ T.EqualAfterMap (S.mapDerived p) (S.mapDerived q) := by
  simp only [EqualAfterMap, comp_mapDerived]

lemma EqualAfterMap.post {p q : DerivedHom x y} (h : S.EqualAfterMap p q) (T : MarkedFunctor Y Z) :
    (S.comp T).EqualAfterMap p q := equalAfterMap_comp.mpr (congrArg T.mapDerived h)

lemma BijectiveOnHom.equalAfterMap {T : MarkedFunctor Y Z}
    (ht : T.BijectiveOnHom (S.obj x) (S.obj y))
    {p q : DerivedHom x y} (h : (S.comp T).EqualAfterMap p q) : S.EqualAfterMap p q :=
  ht.injective (equalAfterMap_comp.mp h)

universe v''' u'''
variable {L : Type u'''} [Category.{v'''} L] [Relative L]
  {W : ι → L ⥤ MarkedDG}

/-- Lift a comparison through an equivalence on paths. -/
lemma BijectiveOnHom.lift (hs : S.BijectiveOnHom x y) {T : MarkedFunctor Y Z}
    {U : MarkedFunctor Y W} {x' y' : MarkedFamily Y}
    (e : x' ⟶ S.obj x) (i : y' ⟶ S.obj y)
    (h : ∀ p q : DerivedHom x y, (S.comp T).EqualAfterMap p q → (S.comp U).EqualAfterMap p q)
    {p q : DerivedHom x' y'} (t : T.EqualAfterMap p q) : U.EqualAfterMap p q := by
  rw [EqualAfterMap.shift e i] at t ⊢
  obtain ⟨p', a⟩ := hs.surjective ((weakEq e).isoHo.homCongr (weakEq i).isoHo p)
  rw [← a] at t ⊢

  obtain ⟨q', b⟩ := hs.surjective ((weakEq e).isoHo.homCongr (weakEq i).isoHo q)
  rw [← b] at t ⊢
  exact equalAfterMap_comp.mp (h p' q' (equalAfterMap_comp.mpr t))

lemma bijectiveOnHom_comp {T : MarkedFunctor Y Z} :
    (S.comp T).BijectiveOnHom x y ↔ Bijective (T.mapDerived ∘ S.mapDerived (x := x) (y := y)) :=
  iff_of_eq (congrArg Bijective (funext (S.comp_mapDerived T)))

lemma BijectiveOnHom.right (hs : S.BijectiveOnHom x y) {T : MarkedFunctor Y Z} :
    (S.comp T).BijectiveOnHom x y ↔ T.BijectiveOnHom (S.obj x) (S.obj y) :=
  bijectiveOnHom_comp.trans (hs.of_comp_iff _)

lemma BijectiveOnHom.left {T : MarkedFunctor Y Z} (ht : T.BijectiveOnHom (S.obj x) (S.obj y)) :
    (S.comp T).BijectiveOnHom x y ↔ S.BijectiveOnHom x y :=
  bijectiveOnHom_comp.trans (ht.of_comp_iff' _)

lemma BijectiveOnHom.between {T : MarkedFunctor Y Z} {U : MarkedFunctor Z W}
    (h : (S.comp T).BijectiveOnHom x y) (k : (T.comp U).BijectiveOnHom (S.obj x) (S.obj y)) :
    T.BijectiveOnHom (S.obj x) (S.obj y) :=
  ⟨fun _ _ e => (bijectiveOnHom_comp.mp k).injective (congrArg U.mapDerived e),
    fun _ => let ⟨p, hp⟩ := (bijectiveOnHom_comp.mp h).surjective _; ⟨S.mapDerived p, hp⟩⟩

end MarkedFunctor
end RoofComparison

end

section

open _root_.CategoryTheory Category
attribute [local instance] DGCat.relativeDK

namespace RoofComparison

open MarkedFamily Functor

universe v u v' u' v'' u'' w

variable {C : Type u} [Category.{v} C] [Relative C]
  {D : Type u'} [Category.{v'} D] [Relative D]
  {E : Type u''} [Category.{v''} E] [Relative E]
  {ι : Type w}

/-- Abstract replacement-and-comparison data. -/
structure DerivedRetraction (U : C ⥤ D) where
  inverse : D ⥤ C
  sourceResolution : D ⥤ D
  targetResolution : C ⥤ C
  augment : sourceResolution ⟶ 𝟭 _
  unitLift : sourceResolution ⟶ inverse ⋙ U
  counitLift : U ⋙ inverse ⟶ targetResolution
  coaugment : 𝟭 _ ⟶ targetResolution
  triangle (x) : unitLift.app (U.obj x) ≫ U.map (counitLift.app x) =
    augment.app (U.obj x) ≫ U.map (coaugment.app x)
  derivesForward : Homotopical U
  derivesInverse : Homotopical inverse
  derivesTargetResolution : Homotopical targetResolution
  augment_we (x) : WeakEq (augment.app x)

namespace DerivedRetraction

variable {U : C ⥤ D} (a : DerivedRetraction U) (Y : ι → D ⥤ MarkedDG)

/-- Left induction matches at x after further restriction V. -/
def InvertsCospan (V : C ⥤ E) (x : C) : Prop :=
  WeakEq (V.map (a.counitLift.app x)) ∧ WeakEq (V.map (a.coaugment.app x))

private lemma shiftInvertsCospan {F G : C ⥤ E} (d : Homotopical F) (e : Homotopical G) (j : F ⟶ G)
    {x y : C} {f : x ⟶ y} (h : WeakEq f) :
    WeakEq (j.app x) ↔ WeakEq (j.app y) :=
  (e h).left.symm.trans
    ((iff_of_eq (congrArg WeakEq (j.naturality f).symm)).trans (d h).right)

lemma invertsCospan_iff {V : C ⥤ E} (d : Homotopical V) {x y : C} {f : x ⟶ y} (h : WeakEq f) :
    a.InvertsCospan V x ↔ a.InvertsCospan V y :=
  and_congr (shiftInvertsCospan ((a.derivesForward.through a.derivesInverse).through d)
      (a.derivesTargetResolution.through d)
    (whiskerRight a.counitLift V) h) (shiftInvertsCospan d (a.derivesTargetResolution.through d) (whiskerRight a.coaugment V) h)

lemma derivesSourceResolution : Homotopical a.sourceResolution := by
  intro x y f h
  exact (a.augment_we y).left.mp (by rw [a.augment.naturality f]; exact (a.augment_we x).comp h)

private abbrev augmentD : MarkedFunctor (pullTests a.sourceResolution Y) Y := mapTests a.augment Y

private abbrev augmentC :
    MarkedFunctor (pullTests U (pullTests a.sourceResolution Y)) (pullTests U Y) :=
  mapTests (whiskerLeft U a.augment) Y

private abbrev pushTestsQ :
    MarkedFunctor (pullTests U (pullTests a.sourceResolution Y)) (pullTests a.sourceResolution Y) :=
  pushforward a.derivesForward _

private def liftTests : MarkedFunctor (pullTests a.sourceResolution Y) (pullTests U Y) :=
  (mapTests a.unitLift Y).comp (pushforward a.derivesInverse (pullTests U Y))

private def pushTests : MarkedFunctor (pullTests U Y) Y := pushforward a.derivesForward Y

private abbrev returnC := (a.pushTestsQ Y).comp (a.liftTests Y)

private abbrev returnD := (a.liftTests Y).comp (a.pushTests Y)

private def comparisonTests :
    MarkedFunctor (pullTests U (pullTests a.sourceResolution Y)) (pullTests U Y) :=
  (a.augmentC Y).comp
    ((mapTests (whiskerRight a.coaugment U) Y).comp (pushforward a.derivesTargetResolution
          (pullTests U Y)))

private lemma augment_comparison :
    MarkedFunctor.Comparison (a.augmentC Y) (a.comparisonTests Y) a.coaugment := by
  constructor
  intro i x
  change (Y i).map _ ≫ (Y i).map _ =
    (Y i).map _ ≫ (Y i).map _ ≫ 𝟙 _
  rw [comp_id]; rfl

private lemma counitLift_comparison :
    MarkedFunctor.Comparison (a.returnC Y) (a.comparisonTests Y) a.counitLift := by
  constructor
  intro i x
  change (𝟙 _ ≫ (Y i).map (a.unitLift.app (U.obj x)) ≫ 𝟙 _) ≫ (Y i).map
    (U.map (a.counitLift.app x)) =
    (Y i).map (a.augment.app (U.obj x)) ≫ (Y i).map (U.map (a.coaugment.app x)) ≫ 𝟙 _
  rw [id_comp, comp_id, comp_id, ← (Y i).map_comp, ← (Y i).map_comp, a.triangle]

private lemma commute {x y : MarkedFamily (pullTests U (pullTests a.sourceResolution Y))} :
    ((a.augmentC Y).comp (a.pushTests Y)).IdentifiesDerivedHom ((a.pushTestsQ Y).comp
        (a.augmentD Y)) x y := by
  have h :
      MarkedFunctor.Comparison ((a.augmentC Y).comp (a.pushTests Y))
        ((a.pushTestsQ Y).comp (a.augmentD Y))
      (𝟙 U) := by
    constructor
    intro i c
    change ((Y i).map _ ≫ 𝟙 _) ≫ (Y i).map (𝟙 _) = 𝟙 _ ≫ (Y i).map _
    rw [(Y i).map_id, comp_id, comp_id, id_comp]; rfl
  exact h.identifiesDerivedHom (.id _) (.id _)

open MarkedFunctor

variable {Y} {Z : ι → E ⥤ MarkedDG}

private lemma horizontal (s : MarkedFunctor (pullTests U Y) Z)
    {x y : MarkedFamily (pullTests U (pullTests a.sourceResolution Y))}
    (hx : a.InvertsCospan s.base x.base) (hy : a.InvertsCospan s.base y.base) :
    ((a.returnC Y).comp s).IdentifiesDerivedHom ((a.augmentC Y).comp s) x y :=
  (((a.counitLift_comparison Y).post s).identifiesDerivedHom hx.1 hy.1).trans
    (((a.augment_comparison Y).post s).identifiesDerivedHom hx.2 hy.2).symm

private lemma transfer' (h : mapTests.PointwiseDK a.augment Y) (s : MarkedFunctor (pullTests U Y) Z)
    {x y : MarkedFamily (pullTests U (pullTests a.sourceResolution Y))}
    (hx : a.InvertsCospan s.base x.base) (hy : a.InvertsCospan s.base y.base)
    (p q : DerivedHom x y)
    (e : ((a.augmentC Y).comp (a.pushTests Y)).EqualAfterMap p q) :
    ((a.augmentC Y).comp s).EqualAfterMap p q := by
  apply (a.horizontal s hx hy).equalAfterMap
  apply EqualAfterMap.post
  apply EqualAfterMap.post
  have b : ∀ {x y}, (a.augmentD Y).BijectiveOnHom x y :=
    BijectiveOnHom.of_equivalence (mapTests.equivalence h)
  exact b.equalAfterMap ((a.commute Y).equalAfterMap e)

lemma transfer (h : mapTests.PointwiseDK a.augment Y) (s : MarkedFunctor (pullTests U Y) Z)
    {x y : MarkedFamily (pullTests U Y)} (hx : a.InvertsCospan s.base x.base)
      (hy : a.InvertsCospan s.base y.base)
    {p q : DerivedHom x y} (e : (pushforward a.derivesForward Y).EqualAfterMap p q) :
    s.EqualAfterMap p q := by
  have c : mapTests.PointwiseDK (whiskerLeft U a.augment) Y := fun i b => h i (U.obj b)
  obtain ⟨_, lx, ⟨fx⟩⟩ := mapTests.lift c x
  obtain ⟨_, ly, ⟨fy⟩⟩ := mapTests.lift c y
  exact (BijectiveOnHom.of_equivalence (mapTests.equivalence c)).lift fx.hom fy.hom
    (transfer' a h s (lx.symm ▸ hx) (ly.symm ▸ hy)) e

lemma weakEq_unitLift (x : C) (h : a.InvertsCospan (𝟭 _) x) : WeakEq (a.unitLift.app (U.obj x)) :=
  (a.derivesForward (show WeakEq (a.counitLift.app x) from h.1)).left.mp <| by
    rw [a.triangle]
    exact (a.augment_we _).comp (a.derivesForward h.2)

private lemma returnC_bijectiveOnHom (h : mapTests.PointwiseDK a.augment Y)
    {x y : MarkedFamily (pullTests U (pullTests a.sourceResolution Y))}
    (hx : a.InvertsCospan (𝟭 _) x.base) (hy : a.InvertsCospan (𝟭 _) y.base) :
    (a.returnC Y).BijectiveOnHom x y :=
  ((a.counitLift_comparison Y).identifiesDerivedHom hx.1 hy.1).symm.bijectiveOnHom
    (((a.augment_comparison Y).identifiesDerivedHom hx.2 hy.2).bijectiveOnHom
      (BijectiveOnHom.of_equivalence (mapTests.equivalence (fun i c => h i (U.obj c)))))

private lemma returnD_bijectiveOnHom (h : mapTests.PointwiseDK a.augment Y)
    {x y : MarkedFamily (pullTests a.sourceResolution Y)}
    (hx : WeakEq (a.unitLift.app x.base)) (hy : WeakEq (a.unitLift.app y.base)) :
    (a.returnD Y).BijectiveOnHom x y := by
  have g : Comparison (pushforward a.derivesSourceResolution Y) (a.augmentD Y) a.augment :=
    ⟨fun _ _ => id_comp _⟩
  have m : Comparison (pushforward a.derivesSourceResolution Y) (a.returnD Y) a.unitLift := by
    constructor
    intro i c
    change 𝟙 _ ≫ (Y i).map _ = ((Y i).map _ ≫ 𝟙 _) ≫ 𝟙 _
    rw [id_comp, comp_id, comp_id]
  exact (m.identifiesDerivedHom hx hy).bijectiveOnHom
    ((g.identifiesDerivedHom (a.augment_we _) (a.augment_we _)).symm.bijectiveOnHom
      (BijectiveOnHom.of_equivalence (mapTests.equivalence h)))

private lemma pushforward_bijectiveOnHom' (h : mapTests.PointwiseDK a.augment Y)
    {x y : MarkedFamily (pullTests U (pullTests a.sourceResolution Y))}
    (hx : a.InvertsCospan (𝟭 _) x.base) (hy : a.InvertsCospan (𝟭 _) y.base) :
    ((a.augmentC Y).comp (a.pushTests Y)).BijectiveOnHom x y := by
  apply (a.commute Y).symm.bijectiveOnHom
  have b : ∀ {x y}, (a.augmentD Y).BijectiveOnHom x y :=
    BijectiveOnHom.of_equivalence (mapTests.equivalence h)
  apply (BijectiveOnHom.left b).mpr
  have c := a.returnC_bijectiveOnHom h hx hy
  exact (BijectiveOnHom.between c
    (a.returnD_bijectiveOnHom h (a.weakEq_unitLift _ hx) (a.weakEq_unitLift _ hy))).left.mp c

/-- In particular restriction is bijective on paths between marks on the stages that are
recovered. -/
lemma pushforward_bijectiveOnHom (h : mapTests.PointwiseDK a.augment Y)
    {x y : MarkedFamily (pullTests U Y)} (hx : a.InvertsCospan (𝟭 _) x.base)
      (hy : a.InvertsCospan (𝟭 _) y.base) :
    (pushforward a.derivesForward Y).BijectiveOnHom x y := by
  have c : mapTests.PointwiseDK (whiskerLeft U a.augment) Y := fun i b => h i (U.obj b)
  obtain ⟨_, lx, ⟨fx⟩⟩ := mapTests.lift c x
  obtain ⟨_, ly, ⟨fy⟩⟩ := mapTests.lift c y
  rw [BijectiveOnHom.shift fx.hom fy.hom]
  exact (BijectiveOnHom.of_equivalence (mapTests.equivalence c)).right.mp
    (a.pushforward_bijectiveOnHom' h (lx.symm ▸ hx) (ly.symm ▸ hy))

end DerivedRetraction
end RoofComparison

end

open _root_.CategoryTheory Category
attribute [local instance] DGCat.relativeDK

namespace RoofComparison

universe v u v' u' v'' u'' w

open MarkedFamily

section

variable {C : Type u} [Category.{v} C] [Relative C]
  {D : Type u'} [Category.{v'} D] [Relative D]
  {ι : Type w} {X : ι → C ⥤ MarkedDG} {Y : ι → D ⥤ MarkedDG}

structure MarkedRoof (x y : MarkedFamily X) where
  tip : C
  left : x.base ⟶ tip
  right : y.base ⟶ tip
  left_we : WeakEq left
  right_we : WeakEq right
  component (i : ι) : ArrowUnit ((X i).obj tip).dg
  representsIso (i : ι) : ArrowUnit.RepresentsIso (((X i).map left).obj (x.mark i))
    (((X i).map right).obj (y.mark i)) (component i)

namespace MarkedRoof

variable {x y : MarkedFamily X}

def rightRoof (a : MarkedRoof x y) : RightRoof x y :=
  roof a.left a.right a.left_we a.right_we a.component a.representsIso

def send (s : MarkedFunctor X Y) (a : MarkedRoof x y)
    (p : ∀ i, ArrowUnit ((Y i).obj (s.base.obj a.tip)).dg)
    (hp : ∀ i, s.mapComponent i _ (a.component i) = p i) : MarkedRoof (s.obj x) (s.obj y) where
  tip := s.base.obj a.tip
  left := s.base.map a.left
  right := s.base.map a.right
  left_we := s.homotopical a.left_we
  right_we := s.homotopical a.right_we
  component := p
  representsIso i := by
    rw [← hp, s.component_eq]
    change ArrowUnit.RepresentsIso
      ((s.act i x.base ≫ (Y i).map _).obj _) ((s.act i y.base ≫ (Y i).map _).obj _) _
    rw [← s.natural, ← s.natural]
    exact (s.act i _).representsIso (a.representsIso i)

lemma mapDerived (s : MarkedFunctor X Y) (a : MarkedRoof x y) (p hp) :
    s.mapDerived a.rightRoof.toHomotopy = (a.send s p hp).rightRoof.toHomotopy := by
  let t := a.rightRoof.send s.homotopicalSend
  let r := (a.send s p hp).rightRoof
  have eq : t.Refines r := by
    refine (le_iff _ _).mpr ⟨𝟙 (s.base.obj a.tip), .id _, comp_id _, comp_id _, fun i => ?_⟩
    let st := s.base.obj a.tip
    have h : ((Y i).map (𝟙 st)).arrowUnit
      (s.mapComponent i _ (a.component i) * (s.mapComponent i a.tip 1)⁻¹) =
      p i * 1⁻¹ := by
      rw [hp, s.component_eq, map_one, (Y i).map_id, MarkedDG.id_arrowUnit]
    exact h
  exact (RightRoof.toHomotopy_send s.homotopicalSend a.rightRoof).symm.trans
    (congrArg RightRoof.Class.toHomotopy eq.cls)

def Equivalent (a b : MarkedRoof x y) : Prop := a.rightRoof.toHomotopy = b.rightRoof.toHomotopy

lemma equivalent_send (s : MarkedFunctor X Y) (a b : MarkedRoof x y) (p hp q hq) :
    (a.send s p hp).Equivalent (b.send s q hq) ↔
      s.EqualAfterMap a.rightRoof.toHomotopy b.rightRoof.toHomotopy := by
  unfold Equivalent MarkedFunctor.EqualAfterMap
  rw [a.mapDerived s p hp, b.mapDerived s q hq]

variable {x' y' : MarkedFamily X}

def CommSquare (a : MarkedRoof x y) (b : MarkedRoof x' y') (f : x ⟶ x') (g : y ⟶ y') : Prop :=
  ∃ h : a.tip ⟶ b.tip, a.left ≫ h = f.base ≫ b.left ∧ a.right ≫ h = g.base ≫ b.right ∧
    ∀ i, ((X i).map h).arrowUnit (a.component i) * ((X i).map b.right).arrowUnit (g.arrowUnit i) =
      ((X i).map b.left).arrowUnit (f.arrowUnit i) * b.component i

variable {a b : MarkedRoof x y} {a' b' : MarkedRoof x' y'} {f : x ⟶ x'} {g : y ⟶ y'}

lemma CommSquare.read (d : a.CommSquare a' f g) :
    a.rightRoof.toHomotopy ≫ ho g = ho f ≫ a'.rightRoof.toHomotopy := by
  obtain ⟨h, l, r, t⟩ := d
  obtain ⟨k, ek, hk⟩ := lift_before a.rightRoof.right (g ≫ a'.rightRoof.right) h r
  have hk' : a.rightRoof.left ≫ k = f ≫ a'.rightRoof.left := by
    refine hom_ext ?_ fun i => ?_
    · rw [comp_base, comp_base, ek]
      exact l
    · have v := congrArg (fun p => p.arrowUnit i) hk
      rw [comp_arrowUnit, comp_arrowUnit] at v ⊢
      have one : a.rightRoof.right.arrowUnit i = 1 := rfl
      have one' : a'.rightRoof.right.arrowUnit i = 1 := rfl
      rw [one, one', map_one, one_mul, mul_one] at v
      rw [v, ek]
      exact t i

  have := isIso_path (ho a'.rightRoof.right)
  rw [← cancel_mono (ho a'.rightRoof.right), assoc, assoc, RightRoof.triangle,
    ← ho_comp, ← ho_comp, ← hk, ← hk', ho_comp, ho_comp, RightRoof.triangle_assoc]

lemma Equivalent.transport (h : a.Equivalent b)
    (ha : a.CommSquare a' f g) (hb : b.CommSquare b' f g) : a'.Equivalent b' := by
  have := isIso_path (ho f)
  unfold Equivalent at *
  rw [← cancel_epi (ho f), ← ha.read, ← hb.read, h]

end MarkedRoof
end

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {L : Type u''} [Category.{v''} L] [HasProjections L]
  {ι : Type w}

abbrev evaluations (x : ι → J) := fun i => view (x i)

variable {F : K ⥤ J} {G : L ⥤ J}

lemma DerivedRetraction.augment_dk {s : PreservesCuts F} (a : DerivedRetraction (s.pull DG.DGCat))
    (x : ι → K) :
    mapTests.PointwiseDK a.augment (evaluations x) :=
  fun _ b => (MarkedDG.Q_dk _).mpr ((a.augment_we b) _)

lemma DerivedRetraction.bijective {s : PreservesCuts F} (a : DerivedRetraction (s.pull DG.DGCat))
    {x : ι → K} {b c : DiagramMarks (F.obj ∘ x)}
    (hb : a.InvertsCospan (𝟭 _) b.base) (hc : a.InvertsCospan (𝟭 _) c.base) :
    Function.Bijective fun p : DerivedHom b c => (DiagramMarks.homotopical
        (DiagramMarks.restrict s x)).map p :=
  a.pushforward_bijectiveOnHom (a.augment_dk x) hb hc

/-- Assemble marks by active arrows, then restrict. -/
def restrictMarks (t : PreservesCuts G) {x : ι → J} {y : ι → L} {f : ∀ i, x i ⟶ G.obj (y i)}
    (h : ∀ i, Active (f i)) : MarkedFunctor (evaluations x) (evaluations y) where
  base := t.pull DG.DGCat
  homotopical := t.homotopical_pull _
  act i b := MarkedDG.Q.map (b.map (h i))
  natural i _ _ g := by
    change MarkedDG.Q.map _ ≫ _ = _ ≫ MarkedDG.Q.map (g.app (G.obj (y i)))
    rw [← MarkedDG.Q.map_comp, ← MarkedDG.Q.map_comp, g.natural]

namespace RoofPair

variable {W : SplitDiagram J DG.DGCat}

section
variable (e : RoofPair W) {x : ι → J} (d : ∀ i, e.RelatedPair (x i))

def upperRoof : MarkedRoof (e.leftObj d) (e.rightObj d) :=
  ⟨W, e.upperLeft, e.upperRight, e.upperLeft_we, e.upperRight_we, fun _ => 1,
    fun i => ArrowUnit.representsIso_one.mpr (e.match_up (d i).rel)⟩

def lowerRoof : MarkedRoof (e.leftObj d) (e.rightObj d) :=
  ⟨_, e.lowerLeft, e.lowerRight, e.lowerLeft_we, e.lowerRight_we, fun i => (d i).tag,
      fun i => e.representsIso (d i).rel⟩

def EqualAt : Prop := (e.upperRoof d).Equivalent (e.lowerRoof d)

lemma equalAt_iff :
    e.EqualAt d ↔ (e.upperFraction d).toHomotopy = (e.lowerFraction d).toHomotopy := Iff.rfl

end

variable (e : RoofPair W)

lemma equalAt_pushforward (s : PreservesCuts F) {x : ι → K}
    (d : ∀ i, e.RelatedPair ((F.obj ∘ x) i)) :
    (e.pull s).EqualAt (x := x) d ↔
    (pushforward (s.homotopical_pull DG.DGCat) (evaluations x)).EqualAfterMap
      (e.upperFraction (x := F.obj ∘ x) d).toHomotopy (e.lowerFraction (x := F.obj ∘
            x) d).toHomotopy :=
  MarkedRoof.equivalent_send (pushforward (s.homotopical_pull DG.DGCat) (evaluations x))
    (e.upperRoof d) (e.lowerRoof d) _ (fun _ => rfl) _ (fun _ => rfl)

variable {e}

def RelatedPair.map {u v : J} (d : e.RelatedPair u) {f : u ⟶ v} (h : Active f) : e.RelatedPair v :=
  ⟨_, _, _, e.active h d.rel⟩

variable {x : ι → J} {y : ι → L}

lemma equalAt_restrictMarks (t : PreservesCuts G) {f : ∀ i, x i ⟶ G.obj (y i)}
    (h : ∀ i, Active (f i))
    (d : ∀ i, e.RelatedPair (x i)) :
    (e.pull t).EqualAt (x := y) (fun i => RelatedPair.map (e := e) (d i) (h i)) ↔
    (restrictMarks t h).EqualAfterMap (e.upperFraction d).toHomotopy
      (e.lowerFraction d).toHomotopy :=
  MarkedRoof.equivalent_send (restrictMarks t h) (e.upperRoof d) (e.lowerRoof d)
    (fun _ => 1) (fun _ => map_one _) _ (fun _ => rfl)

open MarkedDG

def CompatibleIso {x : J} (d d' : e.RelatedPair x) : Prop :=
  ∃ p q, ArrowUnit.RepresentsIso d.left d'.left p ∧ ArrowUnit.RepresentsIso d.right d'.right q ∧
    (strict (e.upperLeft.app x)).arrowUnit p = (strict (e.upperRight.app x)).arrowUnit q ∧
    (strict (e.lowerLeft.app x)).arrowUnit p * d'.tag = d.tag *
      (strict (e.lowerRight.app x)).arrowUnit q

lemma CompatibleIso.trans {x : J} {d d' d'' : e.RelatedPair x} (h : CompatibleIso d d')
    (k : CompatibleIso d' d'') :
    CompatibleIso d d'' := by
  obtain ⟨p, q, ep, eq, a, b⟩ := h
  obtain ⟨p', q', ep', eq', a', b'⟩ := k
  refine ⟨p*p', q*q', ep.mul ep', eq.mul eq', by rw [map_mul, map_mul, a, a'], ?_⟩
  rw [map_mul, map_mul, mul_assoc, b', ← mul_assoc, b, mul_assoc]

lemma EqualAt.compatibleIso {d d' : ∀ i, e.RelatedPair (x i)} (h : e.EqualAt d)
    (w : ∀ i, CompatibleIso (d i) (d' i)) : e.EqualAt d' := by
  choose p q ep eq a b using w
  let f : e.leftObj d ⟶ e.leftObj d' := (vertical _ _ p ep).hom
  let g : e.rightObj d ⟶ e.rightObj d' := (vertical _ _ q eq).hom
  refine MarkedRoof.Equivalent.transport (f := f) (g := g) h ⟨𝟙 _, ?_, ?_, fun i => ?_⟩
    ⟨𝟙 _, ?_, ?_, fun i => ?_⟩
  · exact (comp_id _).trans (id_comp _).symm
  · exact (comp_id _).trans (id_comp _).symm
  · erw [CategoryTheory.Functor.map_id, MarkedDG.id_arrowUnit]
    change 1 * _ = _ * 1
    rw [one_mul, mul_one]; exact (a i).symm
  · exact (comp_id _).trans (id_comp _).symm
  · exact (comp_id _).trans (id_comp _).symm
  · erw [CategoryTheory.Functor.map_id, MarkedDG.id_arrowUnit]; exact (b i).symm

theorem from_derivedRetraction (s : PreservesCuts F) (t : PreservesCuts G)
    (a : DerivedRetraction (s.pull DG.DGCat))
    (m : (e.pull s).EqualEverywhere) (hot : a.InvertsCospan (t.pull DG.DGCat) W)
    (d : ∀ i, e.RelatedPair ((G.obj ∘ y) i))
    (from_disk : ∀ i, ∃ (u : K) (c : e.RelatedPair (F.obj u)) (f : F.obj u ⟶ G.obj (y i))
        (h : Active f),
      CompatibleIso (RelatedPair.map c h) (d i)) :
    (e.pull t).EqualAt (x := y) d := by
  choose u c f h l using from_disk
  refine EqualAt.compatibleIso (e := e.pull t) (x := y) (d := fun i => RelatedPair.map (e := e)
      (c i) (h i)) ?_ l
  let v := F.obj ∘ u
  apply (equalAt_restrictMarks (x := v) t h c).mpr
  have hb : a.InvertsCospan (t.pull DG.DGCat) e.leftDiagram :=
    (a.invertsCospan_iff (t.homotopical_pull _) e.upperLeft_we).mpr hot
  have hc : a.InvertsCospan (t.pull DG.DGCat) e.rightDiagram :=
    (a.invertsCospan_iff (t.homotopical_pull _) e.upperRight_we).mpr hot
  exact a.transfer (a.augment_dk u) (restrictMarks (x := v) t h)
    (x := e.leftObj (x := v) c) (y := e.rightObj (x := v) c) hb hc
    ((e.equalAt_pushforward s c).mp (m.any c))

lemma equalEverywhere_of_surj (s : PreservesCuts F) (a : DerivedRetraction (s.pull DG.DGCat))
    (m : (e.pull s).EqualEverywhere) (hot : a.InvertsCospan (𝟭 _) W)
      (onto : Function.Surjective F.obj) :
    e.EqualEverywhere := by
  intro ι x
  choose y eq using fun i => onto (x i)
  rw [show x = F.obj ∘ y from (funext eq).symm]
  intro d
  have hotB : a.InvertsCospan (𝟭 _) (e.leftObj d).base :=
    (a.invertsCospan_iff (V := 𝟭 _) (fun _ _ _ h => h) e.upperLeft_we).mpr hot
  have hotC : a.InvertsCospan (𝟭 _) (e.rightObj d).base :=
    (a.invertsCospan_iff (V := 𝟭 _) (fun _ _ _ h => h) e.upperRight_we).mpr hot
  exact (a.pushforward_bijectiveOnHom (a.augment_dk y) (x := e.leftObj d)
      (y := e.rightObj d) hotB hotC).injective
    ((e.equalAt_pushforward s d).mp (m.any d))

end RoofPair
end RoofComparison

end

end OAI.CategoryTheory.DG
