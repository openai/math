import OAI.CategoryTheory.DG.NerveCocone

/-!
Strict pullback squares induce functors on fibers and categories of lifts.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

section

universe v v' u u'

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]

structure SameEdge {x y x' y' : A} (f : x ⟶ y) (g : x' ⟶ y') : Prop where
  src : x = x'
  dst : y = y'
  w : f ≫ eqToHom dst = eqToHom src ≫ g

namespace SameEdge

variable {x y x' y' x'' y'' : A} {f : x ⟶ y} {g : x' ⟶ y'}

theorem refl (f : x ⟶ y) : SameEdge f f :=
  ⟨rfl, rfl, by simp⟩

theorem of_eq {f g : x ⟶ y} (h : f = g) : SameEdge f g :=
  h ▸ refl _

theorem eq {f g : x ⟶ y} (h : SameEdge f g) : f = g := by
  simpa using h.w

theorem symm (h : SameEdge f g) : SameEdge g f := by
  cases h.src; cases h.dst; cases h.eq; exact refl _

theorem trans {j : x'' ⟶ y''} (h : SameEdge f g) (k : SameEdge g j) :
    SameEdge f j := by
  cases h.src; cases h.dst; cases h.eq; exact k

theorem comp {f' : y ⟶ x''} {g' : y' ⟶ y''}
    (h : SameEdge f g) (k : SameEdge f' g') : SameEdge (f ≫ f') (g ≫ g') := by
  cases h.src; cases h.dst; cases h.eq
  cases k.dst; cases k.eq; exact refl _

theorem id (h : x = x') : SameEdge (𝟙 x) (𝟙 x') := by
  cases h; exact refl _

theorem pre (e : x' = x) (f : x ⟶ y) : SameEdge (eqToHom e ≫ f) f := by
  cases e
  exact of_eq (id_comp _)

theorem adapt (f : x ⟶ y) (e : x = x') (e' : y = y') :
    ∃ g : x' ⟶ y', SameEdge f g := by
  cases e; cases e'; exact ⟨f, refl _⟩

theorem map (h : SameEdge f g) (F : A ⥤ B) :
    SameEdge (F.map f) (F.map g) := by
  cases h.src; cases h.dst; cases h.eq; exact refl _

theorem congr {F G : A ⥤ B} (e : F = G) (f : x ⟶ y) :
    SameEdge (F.map f) (G.map f) := by
  cases e; exact refl _

theorem functor_ext {F G : A ⥤ B}
    (h : ∀ {x y} (f : x ⟶ y), SameEdge (F.map f) (G.map f)) : F = G := by
  refine CategoryTheory.Functor.ext (fun x => (h (𝟙 x)).src) ?_
  intro x y f
  rw [← assoc, ← (h f).w, assoc, eqToHom_trans, eqToHom_refl, comp_id]

theorem heq (h : SameEdge f g) : HEq f g := by
  cases h.src; cases h.dst; cases h.eq; rfl

theorem lift {F : A ⥤ B} {z z' : B} {p : z ⟶ z'} (h : SameEdge (F.map f) p) :
    F.IsHomLift p f :=
  IsHomLift.of_commsq _ _ _ _ _ h.w

theorem of_lift {F : A ⥤ B} {z z' : B} {p : z ⟶ z'} (h : F.IsHomLift p f) :
    SameEdge (F.map f) p := by
  cases h; exact refl _

end SameEdge

end

theorem fiber_edge {u : I ⥤ J} {j : J} {x y : u.Fiber j} (f : x ⟶ y) :
    SameEdge (u.map f.1) (𝟙 j) :=
  .of_lift f.2

variable {P : Type} [SmallCategory P]

/-- A strict pullback square of categories, presented elementwise. -/
structure IsStrictPullback (q : P ⥤ I) (r : P ⥤ K) (u : I ⥤ J) (b : K ⥤ J) : Prop where
  w : q ⋙ u = r ⋙ b
  surj (i : I) (k : K) (e : u.obj i = b.obj k) :
    ∃ x, q.obj x = i ∧ r.obj x = k
  inj {x y} (hq : q.obj x = q.obj y) (hr : r.obj x = r.obj y) : x = y
  full {x y} (a : q.obj x ⟶ q.obj y) (c : r.obj x ⟶ r.obj y)
    (h : SameEdge (u.map a) (b.map c)) : ∃ d : x ⟶ y, q.map d = a ∧ r.map d = c
  faithful {x y} {c d : x ⟶ y} (hq : q.map c = q.map d) (hr : r.map c = r.map d) : c = d

namespace IsStrictPullback

variable {q : P ⥤ I} {r : P ⥤ K} {u : I ⥤ J} {b : K ⥤ J} (h : IsStrictPullback q r u b)
include h

theorem edge {x y : P} (f : x ⟶ y) : SameEdge (u.map (q.map f)) (b.map (r.map f)) :=
  .congr h.w f

theorem flip : IsStrictPullback r q b u where
  w := h.w.symm
  surj k i e := by
    obtain ⟨x, a, c⟩ := h.surj i k e.symm
    exact ⟨x, c, a⟩
  inj a c := h.inj c a
  full c a f := by
    obtain ⟨d, m, n⟩ := h.full a c f.symm
    exact ⟨d, n, m⟩
  faithful a c := h.faithful c a

theorem full_edge {x y : P} {i i' : I} {k k' : K}
    (a : i ⟶ i') (c : k ⟶ k') (e : SameEdge (u.map a) (b.map c))
    (qx : q.obj x = i) (rx : r.obj x = k)
    (qy : q.obj y = i') (ry : r.obj y = k') :
    ∃ f : x ⟶ y, SameEdge (q.map f) a ∧ SameEdge (r.map f) c := by
  subst i i' k k'
  obtain ⟨f, m, n⟩ := h.full a c e
  exact ⟨f, .of_eq m, .of_eq n⟩

variable {P' L : Type} [SmallCategory P'] [SmallCategory L]
variable {q' : P' ⥤ P} {r' : P' ⥤ L} {b' : L ⥤ K}

theorem cancel (e : q' ⋙ r = r' ⋙ b') (j : IsStrictPullback (q' ⋙ q) r' u (b' ⋙ b)) :
    IsStrictPullback q' r' r b' where
  w := e
  surj x l g := by
    obtain ⟨y, p, t⟩ := j.surj (q.obj x) l
      ((congr_obj h.w x).trans (congrArg b.obj g))
    exact ⟨y, h.inj p (((congr_obj e y).trans (congrArg b'.obj t)).trans g.symm), t⟩
  inj a c := j.inj (congrArg q.obj a) c
  full a c g := by
    obtain ⟨f, p, t⟩ := j.full (q.map a) c ((h.edge a).trans (g.map b))
    refine ⟨f, h.faithful p ?_, t⟩
    exact ((SameEdge.congr e f).trans
      ((SameEdge.of_eq (congrArg b'.map t)).trans g.symm)).eq
  faithful a c := j.faithful (congrArg q.map a) c

end IsStrictPullback

/-- A particular strict pullback. -/
structure StrictPullback (u : I ⥤ J) (b : K ⥤ J) where
  left : I
  right : K
  eqn : u.obj left = b.obj right

namespace StrictPullback

variable {u : I ⥤ J} {b : K ⥤ J}

theorem ext {x y : StrictPullback u b} (hl : x.left = y.left)
    (hr : x.right = y.right) : x = y := by
  cases x; cases y
  cases hl; cases hr; rfl

structure Hom (x y : StrictPullback u b) where
  left : x.left ⟶ y.left
  right : x.right ⟶ y.right
  edge : SameEdge (u.map left) (b.map right)

theorem Hom.ext {x y : StrictPullback u b} {f g : Hom x y}
    (hl : f.left = g.left) (hr : f.right = g.right) : f = g := by
  cases f; cases g
  cases hl; cases hr; rfl

instance : Category (StrictPullback u b) where
  Hom := Hom
  id x := ⟨𝟙 _, 𝟙 _, by rw [u.map_id, b.map_id]; exact .id x.eqn⟩
  comp f g := ⟨f.left ≫ g.left, f.right ≫ g.right,
    by rw [u.map_comp, b.map_comp]; exact f.edge.comp g.edge⟩
  id_comp _ := Hom.ext (id_comp _) (id_comp _)
  comp_id _ := Hom.ext (comp_id _) (comp_id _)
  assoc _ _ _ := Hom.ext (assoc ..) (assoc ..)

def fst (u : I ⥤ J) (b : K ⥤ J) : StrictPullback u b ⥤ I where
  obj x := x.left
  map f := f.left
  map_id _ := rfl
  map_comp _ _ := rfl

def snd (u : I ⥤ J) (b : K ⥤ J) : StrictPullback u b ⥤ K where
  obj x := x.right
  map f := f.right
  map_id _ := rfl
  map_comp _ _ := rfl

theorem square (u : I ⥤ J) (b : K ⥤ J) :
    IsStrictPullback (fst u b) (snd u b) u b where
  w := SameEdge.functor_ext fun f => f.edge
  surj i k e := ⟨⟨i, k, e⟩, rfl, rfl⟩
  inj := ext
  full a c e := ⟨⟨a, c, e⟩, rfl, rfl⟩
  faithful := Hom.ext

def lift (q : P ⥤ I) (r : P ⥤ K) (w : q ⋙ u = r ⋙ b) :
    P ⥤ StrictPullback u b where
  obj x := ⟨q.obj x, r.obj x, congr_obj w x⟩
  map f := ⟨q.map f, r.map f, .congr w f⟩
  map_id _ := Hom.ext (q.map_id _) (r.map_id _)
  map_comp _ _ := Hom.ext (q.map_comp ..) (r.map_comp ..)

end StrictPullback

theorem comma_edge {L : I ⥤ J} {R : K ⥤ J} {x y : Comma L R} (e : x = y) :
    SameEdge x.hom y.hom := by
  cases e; exact .refl _

open Fiber

/-- Projection on fibers for a composite. -/
def fiberPre (u : I ⥤ J) (v : J ⥤ K) (k : K) :
    (u ⋙ v).Fiber k ⥤ v.Fiber k where
  obj x := ⟨u.obj x.1, x.2⟩
  map f := ⟨u.map f.1, SameEdge.lift (F := v) (fiber_edge f)⟩
  map_id _ := Fiber.hom_ext (u.map_id _)
  map_comp _ _ := Fiber.hom_ext (u.map_comp ..)

namespace IsStrictPullback

theorem fiber (u : I ⥤ J) (v : J ⥤ K) (k : K) :
    IsStrictPullback fiberInclusion (fiberPre u v k) u fiberInclusion where
  w := rfl
  surj i x e := ⟨⟨i, (congrArg v.obj e).trans x.2⟩, rfl, Subtype.ext e⟩
  inj a _ := Subtype.ext a
  full a c h := ⟨⟨a, SameEdge.lift (F := u ⋙ v) ((h.map v).trans (fiber_edge c))⟩, rfl, Fiber.hom_ext h.eq⟩
  faithful a _ := Fiber.hom_ext a

theorem costructured (u : I ⥤ J) (v : J ⥤ K) (k : K) :
    IsStrictPullback (CostructuredArrow.proj _ _) (CostructuredArrow.pre u v k)
      u (CostructuredArrow.proj v k) where
  w := rfl
  surj i x e := by
    obtain ⟨j, _, f⟩ := x
    change u.obj i = j at e
    subst j
    exact ⟨CostructuredArrow.mk f, rfl, rfl⟩
  inj a c := Comma.ext a (Subsingleton.elim ..) (comma_edge c).heq
  full {x y} a c h := by
    refine ⟨CostructuredArrow.homMk a ?_, rfl, CostructuredArrow.hom_ext _ _ h.eq⟩
    change v.map (u.map a) ≫ y.hom = x.hom
    rw [h.eq]
    exact CostructuredArrow.w c
  faithful a _ := CostructuredArrow.hom_ext _ _ a

theorem fiberTest_square (u : I ⥤ J) (v : J ⥤ K) (k : K) :
    IsStrictPullback (fiberTest (u ⋙ v) k) (fiberPre u v k)
      (CostructuredArrow.pre u v k) (fiberTest v k) :=
  (costructured u v k).cancel rfl (fiber u v k)

theorem prod_left (u : I ⥤ J) (K : Type) [SmallCategory K] :
    IsStrictPullback (CategoryTheory.Prod.fst I K) (u.prod (𝟭 K))
      u (CategoryTheory.Prod.fst J K) where
  w := rfl
  surj i x e := ⟨(i, x.2), rfl, Prod.ext e rfl⟩
  inj a c := Prod.ext a (by have := congrArg Prod.snd c; exact this)
  full a c h := ⟨(a, c.2), rfl, Prod.hom_ext h.eq rfl⟩
  faithful a c := Prod.hom_ext a (by have := congrArg Prod.snd c; exact this)

end IsStrictPullback

namespace LiftCat

variable {u : I ⥤ J} {i : I} {j : J} {f : u.obj i ⟶ j}
    {x y : LiftCat u i f}

abbrev tgt (x : LiftCat u i f) : I := x.right.1

abbrev arrow (x : LiftCat u i f) : i ⟶ x.tgt := x.hom.left

abbrev leg (g : x ⟶ y) : x.tgt ⟶ y.tgt := g.right.1

theorem edge (x : LiftCat u i f) : SameEdge (u.map x.arrow) f :=
  ⟨rfl, x.right.2, (CostructuredArrow.w x.hom).trans (id_comp _).symm⟩

def mk {t : I} (a : i ⟶ t) (h : SameEdge (u.map a) f) : LiftCat u i f :=
  StructuredArrow.mk (C := u.Fiber j) (Y := (⟨t, h.dst⟩ : u.Fiber j))
    (CostructuredArrow.homMk a (h.w.trans (id_comp _)))

theorem obj_ext {x y : LiftCat u i f} (h : SameEdge x.arrow y.arrow) :
    x = y := by
  have e : x.right = y.right := Subtype.ext h.dst
  refine StructuredArrow.obj_ext x y e
    (CostructuredArrow.hom_ext _ _ ?_)
  change x.arrow ≫ fiberInclusion.map (eqToHom e) = y.arrow
  rw [eqToHom_map]
  exact h.w.trans (id_comp _)

theorem w (g : x ⟶ y) : x.arrow ≫ leg g = y.arrow :=
  congrArg (fun t => t.left) (StructuredArrow.w g)

theorem leg_edge (g : x ⟶ y) : SameEdge (u.map (leg g)) (𝟙 j) :=
  fiber_edge g.right

def homMk (d : x.tgt ⟶ y.tgt) (e : SameEdge (u.map d) (𝟙 j))
    (p : x.arrow ≫ d = y.arrow) : x ⟶ y :=
  StructuredArrow.homMk ⟨d, e.lift⟩ (CostructuredArrow.hom_ext _ _ p)

theorem hom_ext {g g' : x ⟶ y} (h : leg g = leg g') : g = g' :=
  StructuredArrow.hom_ext _ _ (Fiber.hom_ext h)

end LiftCat

variable {q : P ⥤ I} {r : P ⥤ K} {u : I ⥤ J} {b : K ⥤ J}
  (w : q ⋙ u = r ⋙ b) {k : K}

include w in
private theorem square_edge {x y : P} {d : x ⟶ y} {k' : K} {f : k ⟶ k'}
    (h : SameEdge (r.map d) f) : SameEdge (u.map (q.map d)) (b.map f) :=
  (SameEdge.congr w d).trans (h.map b)

include w in
private theorem square_vert {x y : P} {d : x ⟶ y}
    (h : SameEdge (r.map d) (𝟙 k)) : SameEdge (u.map (q.map d)) (𝟙 (b.obj k)) := by
  rw [← b.map_id]
  exact square_edge w h

/-- Fiber comparison associated to a strict square. -/
def fiberInto (k : K) : r.Fiber k ⥤ u.Fiber (b.obj k) where
  obj x := ⟨q.obj x.1, (congr_obj w x.1).trans (congrArg b.obj x.2)⟩
  map f := ⟨q.map f.1, (square_vert w (fiber_edge f)).lift⟩
  map_id _ := Fiber.hom_ext (q.map_id _)
  map_comp _ _ := Fiber.hom_ext (q.map_comp ..)

open LiftCat

def liftInto {x : P} (f : r.obj x ⟶ k) :
    LiftCat r x f ⥤ LiftCat u (q.obj x) (eqToHom (congr_obj w x) ≫ b.map f) where
  obj y := LiftCat.mk (q.map y.arrow)
    ((square_edge w y.edge).trans (SameEdge.pre _ _).symm)
  map g := homMk (q.map (leg g)) (square_vert w (leg_edge g))
    ((q.map_comp ..).symm.trans (congrArg q.map (LiftCat.w g)))
  map_id _ := LiftCat.hom_ext (q.map_id _)
  map_comp _ _ := LiftCat.hom_ext (q.map_comp ..)

variable (h : IsStrictPullback q r u b)

private theorem fill_vert {x y : P}
    (d : q.obj x ⟶ q.obj y)
    (hd : SameEdge (u.map d) (𝟙 (b.obj k))) (rx : r.obj x = k) (ry : r.obj y = k)
    (hs : IsStrictPullback q r u b) :
    ∃ g : x ⟶ y, q.map g = d ∧ SameEdge (r.map g) (𝟙 k) := by
  rw [← b.map_id] at hd
  obtain ⟨g, m, n⟩ := hs.full_edge d (𝟙 k) hd rfl rx rfl ry
  exact ⟨g, m.eq, n⟩

theorem IsStrictPullback.fiber_equiv (k : K) : (fiberInto h.w k).IsEquivalence where
  faithful := ⟨by
    intro x y f g e
    exact Fiber.hom_ext (h.faithful (by
      have := congrArg Subtype.val e
      exact this) ((fiber_edge f).trans (fiber_edge g).symm).eq)⟩
  full := ⟨by
    intro x y d
    obtain ⟨g, m, n⟩ := fill_vert d.1 (fiber_edge d) x.2 y.2 h
    exact ⟨⟨g, n.lift⟩, Fiber.hom_ext m⟩⟩
  essSurj := essSurj_of_surj (by
    intro y
    obtain ⟨x, m, n⟩ := h.surj y.1 k y.2
    exact ⟨⟨x, n⟩, Subtype.ext m⟩)

theorem IsStrictPullback.lift_equiv {x : P} (f : r.obj x ⟶ k) :
    (liftInto h.w f).IsEquivalence where
  faithful := ⟨by
    intro y z g g' e
    exact LiftCat.hom_ext (h.faithful (by
      have := congrArg leg e
      exact this) ((leg_edge g).trans (leg_edge g').symm).eq)⟩
  full := ⟨by
    intro y z d
    obtain ⟨g, m, n⟩ := fill_vert (leg d) (leg_edge d) y.right.2 z.right.2 h
    refine ⟨homMk g n (h.faithful ?_ ?_), LiftCat.hom_ext m⟩
    · rw [q.map_comp, m]
      exact LiftCat.w d
    · rw [r.map_comp]
      have t := y.edge.comp n
      rw [comp_id] at t
      exact (t.trans z.edge.symm).eq⟩
  essSurj := essSurj_of_surj (by
    intro z
    obtain ⟨y, qy, ry⟩ := h.surj z.tgt k z.right.2
    obtain ⟨g, m, n⟩ := h.full_edge z.arrow f (z.edge.trans (.pre _ _)) rfl rfl qy ry
    exact ⟨LiftCat.mk g n, obj_ext m⟩)

theorem AsphericLifts.pull (a : AsphericLifts u) (h : IsStrictPullback q r u b) :
    AsphericLifts r := by
  intro x k f
  have := h.lift_equiv f
  exact (aspheric_iff_of_equivalence (liftInto h.w f).asEquivalence).mpr (a _ _)

theorem AsphericCover.pull (a : AsphericCover u) (h : IsStrictPullback q r u b) :
    AsphericCover r where
  asphericLifts := a.asphericLifts.pull h
  aspheric k := by
    have := h.fiber_equiv k
    exact (aspheric_iff_of_equivalence (fiberInto h.w k).asEquivalence).mpr (a.aspheric _)

end

end OAI.CategoryTheory.DG
