import OAI.CategoryTheory.DG.ZigzagEquivalence

/-!
A displayed category assigns objects to base objects and morphisms to base arrows. Sections of a
pullback describe lifts of a functor.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
universe v v' v'' v''' u u' u'' u''' w w' z z'

variable {C : Type u} {D : Type u'} {E : Type u''} {K : Type u'''}
  [Category.{v} C] [Category.{v'} D] [Category.{v''} E] [Category.{v'''} K]

open Function (Bijective)

structure Displayed (C : Type u) [Category.{v} C] where
  Obj (i : C) : Type w
  Hom {i j : C} (f : i ⟶ j) (x : Obj i) (y : Obj j) : Type z
  id' {i} {f : i ⟶ i} (x : Obj i) (e : f = 𝟙 i) : Hom f x x
  comp' {i j k} {f : i ⟶ j} {g : j ⟶ k} {h : i ⟶ k} {x y z}
      (a : Hom f x y) (b : Hom g y z) (e : f ≫ g = h) : Hom h x z
  id_comp' {i j} {f : i ⟶ i} {g : i ⟶ j} {x y} (e : f = 𝟙 i) (a : Hom g x y) :
      comp' (id' _ e) a (by rw [e, id_comp]) = a
  comp_id' {i j} {f : i ⟶ j} {g : j ⟶ j} {x y} (a : Hom f x y) (e : g = 𝟙 j) :
      comp' a (id' _ e) (by rw [e, comp_id]) = a
  assoc' {i j k l} {f : i ⟶ j} {g : j ⟶ k} {h : k ⟶ l} {x y z w}
      {p q r} (a : Hom f x y) (b : Hom g y z) (c : Hom h z w)
      (e : f ≫ g = p) (e' : g ≫ h = q) (t : p ≫ h = r) (t' : f ≫ q = r) :
      comp' (comp' a b e) c t = comp' a (comp' b c e') t'

namespace Displayed
variable (W : Displayed C)

/-- A family of groupoids, locally constant. -/
structure GroupoidalBifibration : Prop where
  src {i j} (f : i ⟶ j) (x : W.Obj i) : ∃ y, Nonempty (W.Hom f x y)
  tgt {i j} (f : i ⟶ j) (y : W.Obj j) : ∃ x, Nonempty (W.Hom f x y)
  pre {i j k} {f : i ⟶ j} {g : j ⟶ k} {h} {x y z}
      (a : W.Hom f x y) (e : f ≫ g = h) :
    Bijective (fun b : W.Hom g y z => W.comp' a b e)
  post {i j k} {f : i ⟶ j} {g : j ⟶ k} {h} {x y z}
      (b : W.Hom g y z) (e : f ≫ g = h) :
    Bijective (fun a : W.Hom f x y => W.comp' a b e)

structure Total where
  base : C
  val : W.Obj base

variable {W}

structure Arrow (x y : W.Total) where
  base : x.base ⟶ y.base
  val : W.Hom base x.val y.val

variable {x y z t : W.Total}

section

local instance : CategoryStruct W.Total where
  Hom := Arrow
  id x := ⟨𝟙 _, W.id' x.val rfl⟩
  comp a b := ⟨_, W.comp' a.val b.val rfl⟩

def arrow (x y : W.Total) {f : x.base ⟶ y.base} (a : W.Hom f x.val y.val) : x ⟶ y :=
  ⟨f, a⟩

lemma arrow_id {f : x.base ⟶ x.base} (e : f = 𝟙 _) :
    arrow x x (W.id' _ e) = 𝟙 x := by
  subst f
  rfl

lemma arrow_comp (a : x ⟶ y) (b : y ⟶ z) {h} (e : a.base ≫ b.base = h) :
    arrow x z (W.comp' a.val b.val e) = a ≫ b := by
  subst h
  rfl

lemma arrow_inj {f : x.base ⟶ y.base} {a b : W.Hom f x.val y.val} :
    arrow x y a = arrow x y b ↔ a = b := by
  change (Arrow.mk f a : Arrow x y) = Arrow.mk f b ↔ _
  simp only [Arrow.mk.injEq, true_and, heq_eq_eq]

instance : Category W.Total where
  id_comp {x y} a := (arrow_comp (𝟙 x) a (id_comp a.base)).symm.trans
    (congrArg (arrow x y) (W.id_comp' rfl a.val))
  comp_id {x y} a := (arrow_comp a (𝟙 y) (comp_id a.base)).symm.trans
    (congrArg (arrow x y) (W.comp_id' a.val rfl))
  assoc {x _ _ w} a b c := (arrow_comp (a ≫ b) c (assoc a.base b.base c.base)).symm.trans
    (congrArg (arrow x w) (W.assoc' a.val b.val c.val rfl rfl (assoc ..) rfl))

end

def fst (W : Displayed C) : W.Total ⥤ C where
  obj x := x.base
  map a := a.base
  map_id _ := rfl
  map_comp _ _ := rfl

lemma exists_overHom (a : x ⟶ y) {f} (e : a.base = f) :
    ∃ b : W.Hom f x.val y.val, arrow x y b = a := by
  subst f
  exact ⟨a.val, rfl⟩

lemma GroupoidalBifibration.iso (h : W.GroupoidalBifibration) (a : x ⟶ y) (ha : IsIso a.base) :
    IsIso a := by
  obtain ⟨b, e⟩ := (h.pre a.val (IsIso.hom_inv_id a.base)).2 (W.id' x.val rfl)
  obtain ⟨c, r⟩ := (h.post a.val (IsIso.inv_hom_id a.base)).2 (W.id' y.val rfl)
  have i : a ≫ arrow y x b = 𝟙 _ :=
    (arrow_comp a (arrow y x b) (IsIso.hom_inv_id a.base)).symm.trans
      (congrArg (arrow x x) e)
  have j : arrow y x c ≫ a = 𝟙 _ :=
    (arrow_comp (arrow y x c) a (IsIso.inv_hom_id a.base)).symm.trans
      (congrArg (arrow y y) r)
  exact ⟨_, i, by
    have u : arrow y x b = arrow y x c := by
      rw [← id_comp (arrow y x b), ← j, assoc, i, comp_id]
    rw [u, j]⟩

private lemma map_eq_id (F : C ⥤ D) {i : C} {f : i ⟶ i} (e : f = 𝟙 _) : F.map f = 𝟙 _ := by
  rw [e, F.map_id]

private lemma map_eq_comp (F : C ⥤ D) {i j k} {f : i ⟶ j} {g : j ⟶ k} {h} (e : f ≫ g = h) :
    F.map f ≫ F.map g = F.map h := by
  rw [← F.map_comp, e]

def pull (V : Displayed D) (F : C ⥤ D) : Displayed C where
  Obj i := V.Obj (F.obj i)
  Hom f := V.Hom (F.map f)
  id' x e := V.id' x (map_eq_id F e)
  comp' a b e := V.comp' a b (map_eq_comp F e)
  id_comp' e _ := V.id_comp' (map_eq_id F e) _
  comp_id' _ e := V.comp_id' _ (map_eq_id F e)
  assoc' a b c e e' t t' := V.assoc' a b c (map_eq_comp F e) (map_eq_comp F e') (map_eq_comp F t) (map_eq_comp F t')

variable {V : Displayed D}

lemma GroupoidalBifibration.pull (h : V.GroupoidalBifibration) (F : C ⥤ D) :
    (V.pull F).GroupoidalBifibration where
  src f := h.src (F.map f)
  tgt f := h.tgt (F.map f)
  pre a e := h.pre a (map_eq_comp F e)
  post b e := h.post b (map_eq_comp F e)

/-- Functor of displayed categories. -/
structure DisplayedFunctor (W : Displayed C) (V : Displayed D) (F : C ⥤ D) where
  obj {i} : W.Obj i → V.Obj (F.obj i)
  map {i j} {f : i ⟶ j} {x y} : W.Hom f x y → V.Hom (F.map f) (obj x) (obj y)
  map_id' {i} {f : i ⟶ i} (x) (e : f = 𝟙 _) :
    map (W.id' x e) = V.id' _ (map_eq_id F e)
  map_comp' {i j k} {f : i ⟶ j} {g : j ⟶ k} {h} {x y z}
      (a : W.Hom f x y) (b : W.Hom g y z) (e : f ≫ g = h) :
    map (W.comp' a b e) = V.comp' (map a) (map b) (map_eq_comp F e)

def cart (V : Displayed D) (F : C ⥤ D) : DisplayedFunctor (V.pull F) V F where
  obj x := x
  map a := a
  map_id' _ _ := rfl
  map_comp' _ _ _ := rfl

variable {F : C ⥤ D}

namespace DisplayedFunctor
variable (r : W.DisplayedFunctor V F)

def onObj (x : W.Total) : V.Total := ⟨F.obj x.base, r.obj x.val⟩

def onMap (a : x ⟶ y) : r.onObj x ⟶ r.onObj y :=
  ⟨F.map a.base, r.map a.val⟩

def total : W.Total ⥤ V.Total where
  obj := r.onObj
  map := r.onMap
  map_id x := (congrArg (arrow (r.onObj x) (r.onObj x)) (r.map_id' x.val rfl)).trans
    (arrow_id ..)
  map_comp {x _ z} a b := (congrArg (arrow (r.onObj x) (r.onObj z))
    (r.map_comp' a.val b.val rfl)).trans (arrow_comp (r.onMap a) (r.onMap b) (map_eq_comp F rfl))

/-- Equivalence relative to base. -/
structure FiberwiseEquivalence : Prop where
  bijective_map {i j} {f : i ⟶ j} {x y} : Bijective (fun a : W.Hom f x y => r.map a)
  essentiallySurjective {i} (y : V.Obj (F.obj i)) : ∃ x, Nonempty (V.Hom (𝟙 _) (r.obj x) y)

def toPullback : DisplayedFunctor W (V.pull F) (𝟭 C) where
  obj := r.obj
  map := r.map
  map_id' := r.map_id'
  map_comp' := r.map_comp'

lemma FiberwiseEquivalence.toPullback {r : DisplayedFunctor W V F} (h : r.FiberwiseEquivalence) :
    r.toPullback.FiberwiseEquivalence where
  bijective_map := h.bijective_map
  essentiallySurjective {i} y := by
    obtain ⟨x, a⟩ := h.essentiallySurjective y
    refine ⟨x, ?_⟩
    change Nonempty (V.Hom (F.map (𝟙 i)) _ y)
    rwa [F.map_id]

lemma FiberwiseEquivalence.equivalence {U : Displayed C} {s : DisplayedFunctor W U (𝟭 C)}
    (h : s.FiberwiseEquivalence)
    (u : U.GroupoidalBifibration) : s.total.IsEquivalence where
  faithful := ⟨by
    rintro x y ⟨f, a⟩ ⟨g, b⟩ e
    obtain rfl : f = g := congrArg Arrow.base e
    exact congrArg (arrow x y) (h.bijective_map.1 ((arrow_inj (x := s.onObj x) (y := s.onObj y)).mp e))⟩
  full := ⟨fun {x y} a => by
    obtain ⟨b, e⟩ := (h.bijective_map (x := x.val) (y := y.val) (f := a.base)).2 a.val
    exact ⟨arrow x y b, congrArg (arrow (s.onObj x) (s.onObj y)) e⟩⟩
  essSurj := ⟨fun y => by
    obtain ⟨x, ⟨a⟩⟩ := h.essentiallySurjective y.val
    let j := arrow (s.onObj ⟨_, x⟩) y a
    have := u.iso j (show IsIso (𝟙 _) by infer_instance)
    exact ⟨_, ⟨asIso j⟩⟩⟩

end DisplayedFunctor

def totalHom {i j} {x : W.Obj i} {y : W.Obj j} {f : i ⟶ j} (a : W.Hom f x y) :
    (⟨i, x⟩ : W.Total) ⟶ ⟨j, y⟩ := ⟨_, a⟩

lemma totalHom_comp {i j k} {f : i ⟶ j} {g : j ⟶ k} {h} {x y z}
    (a : W.Hom f x y) (b : W.Hom g y z) (e : f ≫ g = h) :
    totalHom (W.comp' a b e) = totalHom a ≫ totalHom b := by
  subst h; rfl

lemma totalHom_id {i} {f : i ⟶ i} (x : W.Obj i) (e : f = 𝟙 _) :
    totalHom (W.id' x e) = 𝟙 _ := arrow_id ..

namespace GroupoidalBifibration

/- Lift a base homotopy, using chosen lifts on its components. -/
variable {G : C ⥤ D} (H : V.GroupoidalBifibration) (η : F ⟶ G)

def push {i} (x : V.Obj (F.obj i)) : V.Obj (G.obj i) :=
  (H.src (η.app i) x).choose

def leg {i} (x : V.Obj (F.obj i)) : V.Hom (η.app i) x (H.push η x) :=
  (H.src (η.app i) x).choose_spec.some

section
variable {i j : C} {x : V.Obj (F.obj i)} {y : V.Obj (F.obj j)} (f : i ⟶ j)

def across : V.Hom (F.map f) x y ≃ V.Hom (G.map f) (H.push η x) (H.push η y) :=
  (Equiv.ofBijective _ (H.post (H.leg η y) (η.naturality f))).trans
    (Equiv.ofBijective _ (H.pre (H.leg η x) rfl)).symm

lemma across_eq (a : V.Hom (F.map f) x y) (b : V.Hom (G.map f) (H.push η x) (H.push η y)) :
    H.across η f a = b ↔
    totalHom a ≫ totalHom (H.leg η y) = totalHom (H.leg η x) ≫ totalHom b := by
  rw [← totalHom_comp a (H.leg η y) (η.naturality f), ← totalHom_comp (H.leg η x) b rfl]
  dsimp only [across, Equiv.trans_apply]
  rw [Equiv.symm_apply_eq]
  exact (arrow_inj (x := (⟨_, x⟩ : V.Total)) (y := ⟨_, H.push η y⟩)).symm

lemma square (a : V.Hom (F.map f) x y) :
    totalHom a ≫ totalHom (H.leg η y) = totalHom (H.leg η x) ≫ totalHom (H.across η f a) :=
  (H.across_eq η ..).mp rfl

end

def transport : DisplayedFunctor (V.pull F) (V.pull G) (𝟭 C) where
  obj x := H.push η x
  map a := H.across η _ a
  map_id' x e := (H.across_eq η _ (V.id' x (map_eq_id F e)) (V.id' _ (map_eq_id G e))).mpr (by
    rw [totalHom_id, totalHom_id, id_comp, comp_id])
  map_comp' {_ _ _ f g _ _ _ _} a b e :=
    (H.across_eq η _ (V.comp' a b (map_eq_comp F e))
      (V.comp' (H.across η f a) (H.across η g b) (map_eq_comp G e))).mpr (by
        rw [totalHom_comp, totalHom_comp, assoc, H.square η g b, ← assoc, H.square η f a, assoc])

lemma transport_fiberwiseEquivalence : (H.transport η).FiberwiseEquivalence where
  bijective_map := (H.across η _).bijective
  essentiallySurjective {i} y := by
    obtain ⟨x, ⟨a⟩⟩ := H.tgt (η.app i) y
    exact ⟨x, ⟨((H.pre (H.leg η x) (show _ ≫ G.map (𝟙 i) = η.app i by
      rw [G.map_id, comp_id])).2 a).choose⟩⟩

def comparison : (cart V F).total ⟶ (H.transport η).total ⋙ (cart V G).total where
  app x := totalHom (H.leg η x.val)
  naturality _ _ a := H.square η a.base a.val

include H η in
lemma step : ZigzagEquivalence (cart V F).total ↔ ZigzagEquivalence (cart V G).total :=
  have := (H.transport_fiberwiseEquivalence η).equivalence (H.pull G)
  (ZigzagEquivalence.zigzag_iff (.of_hom (H.comparison η))).trans
    (ZigzagEquivalence.equivalence (H.transport η).total).right_iff

include H

lemma zigzag (z : Zigzag F G) :
    ZigzagEquivalence (cart V F).total ↔ ZigzagEquivalence (cart V G).total := by
  induction z with
  | refl => exact .rfl
  | tail _ s ih =>
    rcases s with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ih.trans (H.step e)
    · exact ih.trans (H.step e).symm

lemma of_identity {I : D ⥤ D} (z : Zigzag I (𝟭 D)) :
    ZigzagEquivalence (cart V I).total :=
  (H.zigzag z).mpr (show ZigzagEquivalence (𝟭 V.Total) from .id)

/-- Pullback of a flat family along a homotopy equivalence. -/
lemma zigzagEquivalence (f : ZigzagEquivalence F) : ZigzagEquivalence (cart V F).total := by
  obtain ⟨L, i, e⟩ := f
  have s : ZigzagEquivalence ((cart (V.pull F) L).total ⋙ (cart V F).total) := H.of_identity e
  have t : ZigzagEquivalence ((cart ((V.pull F).pull L) F).total ⋙ (cart (V.pull F) L).total) :=
    (H.pull F).of_identity i
  exact (t.middle s).right_iff.mp s

end GroupoidalBifibration

lemma DisplayedFunctor.FiberwiseEquivalence.zigzagEquivalence {r : DisplayedFunctor W V F}
    (h : r.FiberwiseEquivalence) (H : V.GroupoidalBifibration) (f : ZigzagEquivalence F) :
      ZigzagEquivalence r.total := by
  have := h.toPullback.equivalence (H.pull F)
  exact (ZigzagEquivalence.equivalence r.toPullback.total).comp (H.zigzagEquivalence f)

end Displayed

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.Displayed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe w
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
variable (W : Displayed.{0, 0, w, 0} I)

variable {i j : I}

structure FiberCat (i : I) where
  val : W.Obj i

instance : Category (W.FiberCat i) where
  Hom x y := W.Hom (𝟙 i) x.val y.val
  id x := W.id' x.val rfl
  comp a b := W.comp' a b (id_comp _)
  id_comp a := W.id_comp' rfl a
  comp_id a := W.comp_id' a rfl
  assoc a b c := W.assoc' a b c _ _ _ _

def IsPrecartesian {f : i ⟶ j} {x : W.Obj i} {y : W.Obj j} (a : W.Hom f x y) : Prop :=
  ∀ z, Function.Bijective (fun b : W.Hom (𝟙 i) z x => W.comp' b a (id_comp _))

def HasPrecartesianLifts : Prop :=
  ∀ {i j} (f : i ⟶ j) (y : W.Obj j), ∃ (x : W.Obj i) (a : W.Hom f x y), W.IsPrecartesian a

variable {W} in
lemma via_totalHom {f : i ⟶ j} {x : W.Obj i} {y : W.Obj j} {a b : W.Hom f x y}
    (h : totalHom a = totalHom b) : a = b := arrow_inj.mp h

/-- A section over a given functor. -/
structure FunctorLift (p : J ⥤ I) where
  obj (x : J) : W.Obj (p.obj x)
  map {x y} (f : x ⟶ y) : W.Hom (p.map f) (obj x) (obj y)
  map_id (x) : map (𝟙 x) = W.id' _ (p.map_id x)
  map_comp {x y z} (f : x ⟶ y) (g : y ⟶ z) :
    map (f ≫ g) = W.comp' (map f) (map g) (p.map_comp f g).symm

namespace FunctorLift
variable {W} {p : J ⥤ I} {S T : W.FunctorLift p}

def intro (S : W.FunctorLift p) : J ⥤ W.Total where
  obj x := ⟨_, S.obj x⟩
  map f := totalHom (S.map f)
  map_id x := by rw [map_id]; exact totalHom_id ..
  map_comp f g := by rw [map_comp]; exact totalHom_comp ..

lemma map_id' (S : W.FunctorLift p) {x : J} {f : x ⟶ x} (e : f = 𝟙 x) :
    S.map f = W.id' _ (by rw [e, p.map_id]) := by subst f; exact S.map_id _

lemma map_comp' (S : W.FunctorLift p) {x y z : J} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}
    (e : f ≫ g = h) :
    S.map h = W.comp' (S.map f) (S.map g) (by rw [← p.map_comp, e]) := by subst h; exact S.map_comp ..

@[ext]
structure Hom (S T : W.FunctorLift p) where
  app (x : J) : W.Hom (𝟙 _) (S.obj x) (T.obj x)
  natural {x y} (f : x ⟶ y) :
    W.comp' (S.map f) (app y) (comp_id _) = W.comp' (app x) (T.map f) (id_comp _)

instance : Category (W.FunctorLift p) where
  Hom := Hom
  id S := {
    app _ := W.id' _ rfl
    natural f := (W.comp_id' (S.map f) rfl).trans (W.id_comp' rfl _).symm
  }
  comp α β := {
    app x := W.comp' (α.app x) (β.app x) (id_comp _)
    natural {x y} f := by
      rw [← W.assoc' _ (α.app y) _ (comp_id _) _ (comp_id _) _, α.natural,
        W.assoc' (α.app x) _ _ _ (comp_id _) _ (id_comp _), β.natural]
      exact (W.assoc' _ _ _ _ _ _ _).symm
  }
  id_comp _ := Hom.ext (funext fun _ => W.id_comp' rfl _)
  comp_id _ := Hom.ext (funext fun _ => W.comp_id' _ rfl)
  assoc _ _ _ := Hom.ext (funext fun _ => W.assoc' _ _ _ _ _ _ _)

def transform (α : S ⟶ T) : S.intro ⟶ T.intro where
  app x := totalHom (α.app x)
  naturality _ _ f := (totalHom_comp _ _ (comp_id _)).symm.trans
    ((congrArg totalHom (α.natural f)).trans (totalHom_comp ..))

lemma hom_ext {α β : S ⟶ T} (e : ∀ x, α.app x = β.app x) : α = β :=
  Hom.ext (funext e)

end FunctorLift

def restrictLift (p : J ⥤ I) (q : K ⥤ J) : W.FunctorLift p ⥤ W.FunctorLift (q ⋙ p) where
  obj S := {
    obj x := S.obj (q.obj x)
    map f := S.map (q.map f)
    map_id x := S.map_id' (q.map_id x)
    map_comp f g := S.map_comp' (q.map_comp f g).symm
  }
  map α := {
    app x := α.app (q.obj x)
    natural f := α.natural (q.map f)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

def restrictSection (p : J ⥤ I) : W.FunctorLift (𝟭 I) ⥤ W.FunctorLift p :=
  W.restrictLift (𝟭 I) p

/-! ## Parameterized restriction along sections -/

namespace FunctorLift
variable {W}
variable {V : Displayed.{0, 0, 0, 0} I}
variable (t : K ⥤ V.FunctorLift (𝟭 I))

/-- Apply H to a family of sections. -/
def restrictFamilyObj (H : W.FunctorLift V.fst) : K ⥤ W.FunctorLift (𝟭 I) where
  obj k := (W.restrictLift V.fst (t.obj k).intro).obj H
  map f := {
    app i := H.map ((transform (t.map f)).app i)
    natural g := by
      apply via_totalHom
      rw [totalHom_comp, totalHom_comp]
      exact (whiskerRight (transform (t.map f)) H.intro).naturality g
  }
  map_id k := hom_ext fun i => H.map_id' (by rw [t.map_id]; rfl)
  map_comp f g := hom_ext fun i => H.map_comp' (by rw [t.map_comp]; exact (totalHom_comp ..).symm)

def restrictFamily : W.FunctorLift V.fst ⥤ (K ⥤ W.FunctorLift (𝟭 I)) where
  obj := restrictFamilyObj t
  map α := {
    app k := (W.restrictLift V.fst (t.obj k).intro).map α
    naturality _ _ f := hom_ext fun i => α.natural ((transform (t.map f)).app i)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma restrictFamily_restrictSection (z : W.FunctorLift (𝟭 I)) :
    (restrictFamily t).obj ((W.restrictSection V.fst).obj z) = (const K).obj z :=
  Functor.hext (fun _ => rfl) fun _ _ _ =>
    heq_of_eq (hom_ext fun i => z.map_id i)

end FunctorLift

end

end OAI.CategoryTheory.DG.Displayed

namespace OAI.CategoryTheory.DG.Displayed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

/-! ## Partial transport of discrete data -/

universe w
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
variable (W : Displayed.{0, 0, w, 0} I)

universe z

structure Marking where
  Mark (x : W.Total) : Type z
  Compatible {x y : W.Total} (f : x ⟶ y) (a : Mark x) (b : Mark y) : Prop
  id {x} (a : Mark x) : Compatible (𝟙 x) a a
  cancelLeft {x y z} {f : x ⟶ y} {g : y ⟶ z} {a b c} :
    Compatible f a b → (Compatible (f ≫ g) a c ↔ Compatible g b c)
  cancelRight {x y z} {f : x ⟶ y} {g : y ⟶ z} {a b c} :
    Compatible g b c → (Compatible (f ≫ g) a c ↔ Compatible f a b)
  src {i} {x y : W.Obj i} (f : W.Hom (𝟙 i) x y)
      (a : Mark ⟨_, x⟩) : ∃ b, Compatible (totalHom f) a b
  tgt {i} {x y : W.Obj i} (f : W.Hom (𝟙 i) x y)
      (b : Mark ⟨_, y⟩) : ∃ a, Compatible (totalHom f) a b

namespace Marking
variable {W} (d : W.Marking)

def addMarks : Displayed I where
  Obj i := Σ x : W.Obj i, d.Mark ⟨_, x⟩
  Hom f x y := {a : W.Hom f x.1 y.1 // d.Compatible (totalHom a) x.2 y.2}
  id' x e := ⟨W.id' x.1 e, by rw [totalHom_id]; exact d.id _⟩
  comp' a b e := ⟨W.comp' a.1 b.1 e, by rw [totalHom_comp]; exact (d.cancelLeft a.2).mpr b.2⟩
  id_comp' e a := Subtype.ext (W.id_comp' e a.1)
  comp_id' a e := Subtype.ext (W.comp_id' a.1 e)
  assoc' a b c e f g h := Subtype.ext (W.assoc' a.1 b.1 c.1 e f g h)

lemma preCartesian
    (lift : ∀ {i j} (f : i ⟶ j) (y : W.Obj j) (b : d.Mark ⟨_, y⟩),
      ∃ (x : W.Obj i) (a : d.Mark ⟨_, x⟩) (g : W.Hom f x y),
        W.IsPrecartesian g ∧ d.Compatible (totalHom g) a b) :
    d.addMarks.HasPrecartesianLifts := by
  rintro i j f ⟨y, b⟩
  obtain ⟨x, a, g, h, u⟩ := lift f y b
  refine ⟨⟨x, a⟩, ⟨g, u⟩, fun z => ⟨fun _ _ e => Subtype.ext ((h z.1).1 (congrArg Subtype.val e)),
        ?_⟩⟩
  rintro ⟨k, l⟩
  obtain ⟨p, rfl⟩ := (h z.1).2 k
  rw [totalHom_comp] at l
  exact ⟨⟨p, (d.cancelRight u).mp l⟩, rfl⟩

variable {p : J ⥤ I}

structure LiftMarking (s : W.FunctorLift p) where
  app (x : J) : d.Mark ⟨_, s.obj x⟩
  respects {x y} (f : x ⟶ y) : d.Compatible (totalHom (s.map f)) (app x) (app y)

def PreservesMarks {s t : W.FunctorLift p} (α : s ⟶ t) (a : d.LiftMarking s) (b : d.LiftMarking t) :
    Prop :=
  ∀ j, d.Compatible (totalHom (α.app j)) (a.app j) (b.app j)

lemma preservesMarks_cancelLeft {s t u : W.FunctorLift p} {α : s ⟶ t} {β : t ⟶ u} {a b c}
    (h : d.PreservesMarks α a b) : d.PreservesMarks (α ≫ β) a c ↔ d.PreservesMarks β b c :=
  forall_congr' fun j => by
    change d.Compatible (totalHom (W.comp' (α.app j) (β.app j) (id_comp _))) _ _ ↔ _
    rw [totalHom_comp]
    exact d.cancelLeft (h j)

lemma preservesMarks_cancelRight {s t u : W.FunctorLift p} {α : s ⟶ t} {β : t ⟶ u} {a b c}
    (h : d.PreservesMarks β b c) : d.PreservesMarks (α ≫ β) a c ↔ d.PreservesMarks α a b :=
  forall_congr' fun j => by
    change d.Compatible (totalHom (W.comp' (α.app j) (β.app j) (id_comp _))) _ _ ↔ _
    rw [totalHom_comp]
    exact d.cancelRight (h j)

variable (p)

/-- Partial decoration becomes flat on sections. -/
def markedLifts : Displayed (W.FunctorLift p) where
  Obj := d.LiftMarking
  Hom α a b := PLift (d.PreservesMarks α a b)
  id' a e := by subst_vars; exact ⟨fun _ => d.id _⟩
  comp' a b e := by subst_vars; exact ⟨(d.preservesMarks_cancelLeft a.down).mpr b.down⟩
  id_comp' _ _ := Subsingleton.elim ..
  comp_id' _ _ := Subsingleton.elim ..
  assoc' _ _ _ _ _ _ _ := Subsingleton.elim ..

instance {s t} (α : s ⟶ t) (a b) : Subsingleton ((d.markedLifts p).Hom α a b) :=
  inferInstanceAs (Subsingleton (PLift _))

lemma markedLifts_groupoidalBifibration : (d.markedLifts p).GroupoidalBifibration where
  src {s t} α a := by
    choose b h using fun j => d.src (α.app j) (a.app j)
    refine ⟨⟨b, ?_⟩, ⟨⟨h⟩⟩⟩
    intro i j f
    apply (d.cancelLeft (h i)).mp
    rw [← totalHom_comp _ _ (id_comp _), ← α.natural f, totalHom_comp]
    exact (d.cancelLeft (a.respects f)).mpr (h j)
  tgt {s t} α b := by
    choose a h using fun j => d.tgt (α.app j) (b.app j)
    refine ⟨⟨a, ?_⟩, ⟨⟨h⟩⟩⟩
    intro i j f
    apply (d.cancelRight (h j)).mp
    rw [← totalHom_comp _ _ (comp_id _), α.natural f, totalHom_comp]
    exact (d.cancelLeft (h i)).mpr (b.respects f)

  pre a e := by
    subst_vars
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun h =>
      ⟨⟨(d.preservesMarks_cancelLeft a.down).mp h.down⟩, Subsingleton.elim ..⟩⟩
  post b e := by
    subst_vars
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun h =>
      ⟨⟨(d.preservesMarks_cancelRight b.down).mp h.down⟩, Subsingleton.elim ..⟩⟩

def assemble : (d.markedLifts p).Total ⥤ d.addMarks.FunctorLift p where
  obj x := {
    obj j := ⟨x.base.obj j, x.val.app j⟩
    map f := ⟨x.base.map f, x.val.respects f⟩
    map_id j := Subtype.ext (x.base.map_id j)
    map_comp f g := Subtype.ext (x.base.map_comp f g)
  }
  map α := {
    app j := ⟨α.base.app j, α.val.down j⟩
    natural f := Subtype.ext (α.base.natural f)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

def separate : d.addMarks.FunctorLift p ⥤ (d.markedLifts p).Total where
  obj x := {
    base := {
      obj j := (x.obj j).1
      map f := (x.map f).1
      map_id j := congrArg Subtype.val (x.map_id j)
      map_comp f g := congrArg Subtype.val (x.map_comp f g)
    }
    val := {
      app j := (x.obj j).2
      respects f := (x.map f).2
    }
  }
  map α := {
    base := {
      app j := (α.app j).1
      natural f := congrArg Subtype.val (α.natural f)
    }
    val := ⟨fun j => (α.app j).2⟩
  }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma zigzagEquivalence_assemble : ZigzagEquivalence (d.assemble p) :=
  ⟨d.separate p, .refl _, .refl _⟩

end Marking

end

end OAI.CategoryTheory.DG.Displayed
