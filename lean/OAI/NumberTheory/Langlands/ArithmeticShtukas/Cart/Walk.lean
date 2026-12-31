module

public import OAI.NumberTheory.Langlands.DG.QuiverRep

/-!
# The zigzag calculus

Each edge may be specified as a target edge, or as a four-part zigzag of
target edges at which the two backwards arrows give isomorphisms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open DG CategoryTheory

variable {G H : Graph} {C D : Type} [SmallCategory C] [SmallCategory D]

inductive Trail (G : Graph) (x y : G.Obj) where
  | edge : G.edge x y → Trail G x y
  | zag {x' z y'} : G.edge x x' → G.edge z x' → G.edge z y' → G.edge y y' → Trail G x y

namespace Trail

variable {x y : G.Obj}

def map (u : G.Map H) : Trail G x y → Trail H (u.obj x) (u.obj y)
  | .edge e => .edge (u.map e)
  | .zag i a b j => .zag (u.map i) (u.map a) (u.map b) (u.map j)

/-- Invertible denominators and indicated value. -/
def Costs (X : G.Rep C) (t : Trail G x y) (f : X.obj x ⟶ X.obj y) : Prop :=
  match t with
  | .edge e => f = X.map e
  | .zag i a b j =>
    ∃ (_ : IsIso (X.map a)) (_ : IsIso (X.map j)),
      f = X.map i ≫ inv (X.map a) ≫ X.map b ≫ inv (X.map j)

lemma costs_map {u : G.Map H} {X : H.Rep C} {t : Trail G x y} {f} :
    (t.map u).Costs X f ↔ t.Costs (X.pre u) f := by cases t <;> rfl

variable {X Y : G.Rep C} {t : Trail G x y}

lemma Costs.unique {f g} (h : t.Costs X f) (k : t.Costs X g) : f = g := by
  cases t with
  | edge e => exact Eq.trans h (Eq.symm k)
  | zag =>
    obtain ⟨_,_,rfl⟩ := h
    obtain ⟨_,_,rfl⟩ := k
    rfl

lemma Costs.post {f} (h : t.Costs X f) (F : C ⥤ D) : t.Costs (X.post F) (F.map f) := by
  cases t with
  | edge e => exact congrArg F.map h
  | zag i a b j =>
    obtain ⟨_,_,rfl⟩ := h
    refine ⟨inferInstanceAs (IsIso (F.map (X.map a))),
      inferInstanceAs (IsIso (F.map (X.map j))), ?_⟩
    simp only [Functor.map_comp, Functor.map_inv]

private lemma conjugate (e : X ≅ Y) {u v} (a : G.edge u v) :
    (Graph.Rep.isoAt e u).inv ≫ X.map a ≫ (Graph.Rep.isoAt e v).hom = Y.map a := by
  have : X.map a ≫ (Graph.Rep.isoAt e v).hom = (Graph.Rep.isoAt e u).hom ≫ Y.map a :=
    e.hom.naturality a
  rw [this, Iso.inv_hom_id_assoc]

private lemma sends_iso (e : X ≅ Y) {u v} (a : G.edge u v)
    [IsIso (X.map a)] : IsIso (Y.map a) := by
  rw [← conjugate e a]
  infer_instance

private lemma conjugateInv (e : X ≅ Y) {u v} (a : G.edge u v)
    [IsIso (X.map a)] [IsIso (Y.map a)] :
    (Graph.Rep.isoAt e v).inv ≫ inv (X.map a) ≫ (Graph.Rep.isoAt e u).hom = inv (Y.map a) := by
  rw [← cancel_epi (Y.map a), IsIso.hom_inv_id, ← conjugate e a]
  simp

lemma Costs.iso {f} (h : t.Costs X f) (e : X ≅ Y) :
    t.Costs Y ((Graph.Rep.isoAt e x).inv ≫ f ≫ (Graph.Rep.isoAt e y).hom) := by
  cases t with
  | edge a =>
    rw [show f = X.map a from h]
    exact conjugate e a
  | zag i a b j =>
    obtain ⟨_,_,rfl⟩ := h
    have := sends_iso e a
    have := sends_iso e j
    refine ⟨inferInstance,inferInstance,?_⟩
    rw [← conjugate e i, ← conjugateInv e a, ← conjugate e b, ← conjugateInv e j]
    simp

end Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

/-! # Map generators, allowing zigzags -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open DG CategoryTheory

variable {G H K : Graph} {C D : Type} [SmallCategory C] [SmallCategory D]

structure Walk (G H : Graph) where
  obj : G.Obj → H.Obj
  path {x y} : G.edge x y → Trail H (obj x) (obj y)

namespace Walk

def strict (u : G.Map H) : Walk G H where
  obj := u.obj
  path e := .edge (u.map e)

def pre (w : Walk G H) (v : K.Map G) : Walk K H where
  obj x := w.obj (v.obj x)
  path e := w.path (v.map e)

def post (w : Walk G H) (u : H.Map K) : Walk G K where
  obj x := u.obj (w.obj x)
  path e := (w.path e).map u

/-- Evaluate with vertex isomorphisms. -/
structure Ride (w : Walk G H) (X : G.Rep C) (Y : H.Rep C) where
  iso (x) : X.obj x ≅ Y.obj (w.obj x)
  costs {x y} (e : G.edge x y) :
    (w.path e).Costs Y ((iso x).inv ≫ X.map e ≫ (iso y).hom)

def Follows (w : Walk G H) (X : G.Rep C) (Y : H.Rep C) : Prop := Nonempty (w.Ride X Y)

variable {w : Walk G H} {X X' : G.Rep C} {Y Y' : H.Rep C} {Z : K.Rep C}

namespace Ride

def post (r : w.Ride X Y) (F : C ⥤ D) : w.Ride (X.post F) (Y.post F) where
  iso x := F.mapIso (r.iso x)
  costs e := by simpa using! (r.costs e).post F

def right (r : w.Ride X Y) (i : Y ≅ Y') : w.Ride X Y' where
  iso x := r.iso x ≪≫ Graph.Rep.isoAt i _
  costs e := by simpa using (r.costs e).iso i

def left (r : w.Ride X Y) (i : X' ≅ X) : w.Ride X' Y where
  iso x := Graph.Rep.isoAt i x ≪≫ r.iso x
  costs {x y} e := by
    simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
    have n : X'.map e ≫ (Graph.Rep.isoAt i y).hom = (Graph.Rep.isoAt i x).hom ≫ X.map e :=
      i.hom.naturality e
    rw [← Category.assoc (X'.map e), n, Category.assoc, Iso.inv_hom_id_assoc]
    exact r.costs e

def compare (r : w.Ride X Y) (s : w.Ride X' Y) : X ≅ X' :=
  Graph.Rep.isoMk (fun x => r.iso x ≪≫ (s.iso x).symm) (by
    intro x y e
    rw [← cancel_epi (r.iso x).inv, ← cancel_mono (s.iso y).hom]
    simpa using (r.costs e).unique (s.costs e))

end Ride

namespace Follows

lemma post (h : w.Follows X Y) (F : C ⥤ D) : w.Follows (X.post F) (Y.post F) :=
  ⟨h.some.post F⟩

lemma right (h : w.Follows X Y) (i : Y ≅ Y') : w.Follows X Y' := ⟨h.some.right i⟩

lemma left (h : w.Follows X Y) (i : X' ≅ X) : w.Follows X' Y := ⟨h.some.left i⟩

lemma compare (h : w.Follows X Y) (k : w.Follows X' Y) : Nonempty (X ≅ X') :=
  ⟨h.some.compare k.some⟩

lemma pull (h : w.Follows X Y) (v : K.Map G) : (w.pre v).Follows (X.pre v) Y := by
  obtain ⟨r⟩ := h
  exact ⟨⟨fun x => r.iso (v.obj x), fun e => r.costs (v.map e)⟩⟩

lemma push {u : H.Map K} (h : w.Follows X (Z.pre u)) : (w.post u).Follows X Z := by
  obtain ⟨r⟩ := h
  exact ⟨⟨r.iso, fun e => Trail.costs_map.mpr (r.costs e)⟩⟩

end Follows

lemma strict_follows {u : G.Map H} :
    (strict u).Follows X Y ↔ Nonempty (X ≅ Y.pre u) := by
  have a : (strict u).Follows (Y.pre u) Y := by
    refine ⟨⟨fun _ => Iso.refl _, fun e => ?_⟩⟩
    change 𝟙 _ ≫ Y.map (u.map e) ≫ 𝟙 _ = Y.map (u.map e)
    simp
  exact ⟨fun h => h.compare a, fun h => a.left h.some⟩

end Walk
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
