module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGFiber

/-!
# Evaluation of a cone is the fiber

For a cone view, the comparison uses the rows of the biproduct decomposition.
It is natural and respects theory morphisms. As a special case we have pairs;
here the evaluation is the fiber definitionally.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace Dia

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n : ℤ}
variable {D' E' K' D'' E'' K'' : Dia C}
  {f : D ⟶ᵈ E} {f' : D' ⟶ᵈ E'} {f'' : D'' ⟶ᵈ E''}
  {T U : Theory C} {R : Type} [CommRing R]

namespace ConeView

variable (b : ConeView f K) (T : Theory C)

lemma nullhomotopy (x : K.eval T) :
    f.eval T (b.ι.eval T x) =
      (D.eval T).d (D.pull K T b.inl x) + D.pull K T b.inl ((K.eval T).d x) := by
  rw [D.d_pull K T b.inl_deg, b.inl_δ]
  simp [D.pull_seq E K, Hom.eval_apply]

/-- The evaluation of a cone is the fiber of the pullback. -/
def toFiber : (K.eval T).Hom (f.eval T).Fiber :=
  (f.eval T).toFiber (b.ι.eval T) (D.pull K T b.inl)
    (D.ofDeg_pull K T b.inl_deg) (b.nullhomotopy T)

@[simp] lemma toFiber_fst (x) :
    (b.toFiber T x).1 = b.ι.eval T x := rfl

lemma toFiber_snd (x) :
    (b.toFiber T x).2 = D.pull K T b.inl x := rfl

lemma toFiber_apply (x) :
    b.toFiber T x = (E.pull K T b.inr x, D.pull K T b.inl x) := rfl

lemma toFiber_π (x) :
    b.toFiber T (b.π.eval T x) = (f.eval T).fiberIn x := by
  rw [toFiber_apply]
  simp [Hom.eval_apply, ← pull_seq]

lemma toFiber_snd_pull (x) :
    b.toFiber T (K.pull E T b.snd x) = (x,0) := by
  simp [toFiber_apply, ← pull_seq]

lemma toFiber_right (y : (f.eval T).Fiber) :
    b.toFiber T (K.pull D T b.fst y.2 + K.pull E T b.snd y.1) = y := by
  rw [toFiber_apply]
  ext <;> simp [← pull_seq]

lemma toFiber_left (x) :
    K.pull D T b.fst (b.toFiber T x).2 + K.pull E T b.snd (b.toFiber T x).1 = x := by
  rw [toFiber_apply]
  dsimp only
  rw [← pull_seq, ← pull_seq, ← pull_add, b.total, pull_id]

lemma toFiber_bijective : Function.Bijective (b.toFiber T) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun y => K.pull D T b.fst y.2 + K.pull E T b.snd y.1,
      b.toFiber_left T, b.toFiber_right T⟩

def fromFiber : (f.eval T).Fiber.Hom (K.eval T) :=
  (b.toFiber T).inverse₀ (b.toFiber_bijective T)

@[simp] lemma toFiber_fromFiber (x) : b.toFiber T (b.fromFiber T x) = x :=
  DG.Hom.apply_inverse₀ ..

@[simp] lemma fromFiber_toFiber (x) : b.fromFiber T (b.toFiber T x) = x :=
  DG.Hom.inverse₀_apply ..

lemma fromFiber_bijective : Function.Bijective (b.fromFiber T) :=
  Function.bijective_iff_has_inverse.mpr ⟨_, b.toFiber_fromFiber T, b.fromFiber_toFiber T⟩

lemma fromFiber_apply (x) :
    b.fromFiber T x = K.pull D T b.fst x.2 + K.pull E T b.snd x.1 :=
  (b.toFiber_bijective T).1 (by rw [toFiber_fromFiber, toFiber_right])

@[simp] lemma fromFiber_fiberIn (x) :
    b.fromFiber T ((f.eval T).fiberIn x) = b.π.eval T x := by
  rw [← b.toFiber_π T, fromFiber_toFiber]

@[simp] lemma ι_fromFiber (x) :
    b.ι.eval T (b.fromFiber T x) = x.1 := by
  rw [← b.toFiber_fst, toFiber_fromFiber]

lemma toFiber_linear (R : Type) [CommRing R] [∀ X, Module R (T.obj X)] [T.Linear R] :
    (b.toFiber T).Linear R := by
  intro r x
  ext <;> simp [toFiber_snd, pull_smul]

lemma fromFiber_linear (R : Type) [CommRing R] [∀ X, Module R (T.obj X)] [T.Linear R] :
    (b.fromFiber T).Linear R :=
  (b.toFiber_linear T R).inverse _

section Square

variable (c : ConeView f' K') (x : D ⟶ᵈ D') (y : E ⟶ᵈ E')
    (sq : f ≫ᵈ y = x ≫ᵈ f')

include sq in
lemma eval_sq (z) : f.eval T (y.eval T z) = x.eval T (f'.eval T z) := by
  rw [← DG.Hom.composeRight_apply, ← Hom.eval_post, sq, Hom.eval_post,
    DG.Hom.composeRight_apply]

lemma toFiber_square_apply (z) :
    b.toFiber T ((b.square c x y sq).eval T z) =
      (y.eval T (c.toFiber T z).1, x.eval T (c.toFiber T z).2) := by
  simp [toFiber_apply, Hom.eval_apply, ← pull_seq]

lemma toFiber_square (z) :
    b.toFiber T ((b.square c x y sq).eval T z) =
      (f'.eval T).fiberMap (f.eval T) (y.eval T) (x.eval T)
        (eval_sq T x y sq) (c.toFiber T z) :=
  b.toFiber_square_apply ..

end Square

@[simp] lemma toFiber_iso (c : ConeView f L) (z) :
    b.toFiber T ((b.iso c).hom.eval T z) = c.toFiber T z := by
  rw [hom_iso, toFiber_square_apply]
  simp only [Hom.eval_id, DG.id_apply, Prod.mk.eta]

lemma eval_iso (c : ConeView f L) (z) :
    (b.iso c).hom.eval T z = b.fromFiber T (c.toFiber T z) :=
  (b.toFiber_bijective T).1 (by simp)

lemma toFiber_map (F : C ⥤ C') (T : Theory C') :
    (b.map F).toFiber T = b.toFiber (T.pre F) := rfl

lemma fromFiber_map (F : C ⥤ C') (T : Theory C') :
    (b.map F).fromFiber T = b.fromFiber (T.pre F) := rfl

variable {T}

lemma theory_sq (α : T.Hom U k) (z) :
    f.eval U (α.eval E z) = α.eval D (f.eval T z) := by
  simp [α.eval_natural_tw]

lemma toFiber_theory_apply (α : T.Hom U k) (x) :
    b.toFiber U (α.eval K x) =
      (α.eval E (b.toFiber T x).1, tw k (α.eval D (b.toFiber T x).2)) := by
  rw [toFiber_apply, toFiber_apply]
  simp [α.eval_pull E K b.inr_deg, α.eval_pull D K b.inl_deg]

lemma toFiber_theory (α : T.Hom U k) (x) :
    b.toFiber U (α.eval K x) =
      (f.eval T).fiberMap (f.eval U) (α.eval E) (α.eval D) (theory_sq α)
        (b.toFiber T x) :=
  b.toFiber_theory_apply ..

end ConeView

instance (f : D ⟶ᵈ E) [∀ X, Module R (T.obj X)] [T.Linear R] :
    (f.eval T).Fiber.Linear R :=
  (f.eval_linear T R).fiber

instance {X Y : C} (u : X ⟶ Y) [∀ X, Module R (T.obj X)] [T.Linear R] :
    (T.pull u).Fiber.Linear R :=
  (T.pull_linear R u).fiber

namespace Hom

variable (f : D ⟶ᵈ E) (T : Theory C)

/-- Cone evaluation as fiber. -/
abbrev toFiber : (f.cone.eval T).Hom (f.eval T).Fiber :=
  f.view.toFiber T

abbrev fromFiber : (f.eval T).Fiber.Hom (f.cone.eval T) :=
  f.view.fromFiber T

lemma get_toFiber_fst (x) (i) :
    E.get T (f.toFiber T x).1 i = f.cone.get T x (.inr i) := by
  rw [ConeView.toFiber_apply]
  dsimp only
  rw [get_pull]
  exact T.pull_id (E.X i) _

lemma get_toFiber_snd (x) (i) :
    D.get T (f.toFiber T x).2 i = f.cone.get T x (.inl i) := by
  rw [ConeView.toFiber_snd, get_pull]
  exact T.pull_id (D.X i) _

@[simp] lemma get_fromFiber_inl (x) (i) :
    f.cone.get T (f.fromFiber T x) (.inl i) = D.get T x.2 i := by
  rw [← get_toFiber_snd, ConeView.toFiber_fromFiber]

@[simp] lemma get_fromFiber_inr (x) (i) :
    f.cone.get T (f.fromFiber T x) (.inr i) = E.get T x.1 i := by
  rw [← get_toFiber_fst, ConeView.toFiber_fromFiber]

lemma get_eval_ι (x) (i) :
    E.get T (f.ι.eval T x) i = f.cone.get T x (.inr i) :=
  get_toFiber_fst ..

lemma get_eval_π_inl (x) (i) :
    f.cone.get T (f.π.eval T x) (.inl i) = D.get T x i := by
  rw [← get_toFiber_snd, ConeView.toFiber_π, DG.Hom.fiberIn_apply]

lemma get_eval_π_inr (x) (i) :
    f.cone.get T (f.π.eval T x) (.inr i) = 0 := by
  rw [← get_toFiber_fst, ConeView.toFiber_π]
  simp

lemma toFiber_mapConeIso (F : C ⥤ C') (T : Theory C') (x) :
    f.toFiber (T.pre F) ((f.mapConeIso F).hom.eval T x) = (f.map F).toFiber T x :=
  (f.view.map F).toFiber_iso T (f.map F).view x

end Hom

section Pair

variable {X Y X' Y' : C} {u : X ⟶ Y} {u' : X' ⟶ Y'}

lemma eval_pair (u : X ⟶ Y) (T : Theory C) :
    (pair u).eval T = (T.pull u).Fiber := rfl

lemma get_pair_inr (u : X ⟶ Y) (T : Theory C) (x) :
    (pair u).get T x (.inr ()) = x.1 := rfl

lemma get_pair_inl (u : X ⟶ Y) (T : Theory C) (x) :
    (pair u).get T x (.inl ()) = x.2 := rfl

lemma toFiber_pair (u : X ⟶ Y) (T : Theory C) :
    (ofHom u).toFiber T = (T.pull u).Fiber.id :=
  DG.Hom.ext fun x => Prod.ext
    ((ofHom u).get_toFiber_fst T x ())
    ((ofHom u).get_toFiber_snd T x ())

lemma fromFiber_pair (u : X ⟶ Y) (T : Theory C) :
    (ofHom u).fromFiber T = (T.pull u).Fiber.id :=
  DG.Hom.ext fun x => Prod.ext
    ((ofHom u).get_fromFiber_inr T x ())
    ((ofHom u).get_fromFiber_inl T x ())

lemma eval_pairι (u : X ⟶ Y) (T : Theory C) :
    (pairι u).eval T = (T.pull u).fiberFst :=
  DG.Hom.ext fun x => (ofHom u).get_eval_ι T x ()

lemma eval_pairπ (u : X ⟶ Y) (T : Theory C) :
    (pairπ u).eval T = (T.pull u).fiberIn :=
  DG.Hom.ext fun x => Prod.ext
    ((ofHom u).get_eval_π_inr T x ())
    ((ofHom u).get_eval_π_inl T x ())

lemma eval_pairMap (x : X ⟶ X') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u') (T : Theory C) :
    (pairMap x y sq).eval T =
      (T.pull u').fiberMap (T.pull u) (T.pull y) (T.pull x)
        (fun z => by rw [← T.pull_comp, ← T.pull_comp, sq]) := rfl

lemma eval_pairMap_apply (x : X ⟶ X') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u') (T : Theory C) (z) :
    (pairMap x y sq).eval T z = (T.pull y z.1, T.pull x z.2) := rfl

/-- Pair comparison under a functor. -/
abbrev mapPairIso (u : X ⟶ Y) (F : C ⥤ C') :
    ((pair u).map F).Iso (pair (F.map u)) :=
  (ofHom u).mapConeIso F

lemma eval_mapPairIso (u : X ⟶ Y) (F : C ⥤ C') (T : Theory C') :
    (mapPairIso u F).hom.eval T = (T.pull (F.map u)).Fiber.id := by
  refine DG.Hom.ext fun x => ?_
  have h : (ofHom u).toFiber (T.pre F) ((mapPairIso u F).hom.eval T x) =
      (ofHom (F.map u)).toFiber T x :=
    (ofHom u).toFiber_mapConeIso F T x
  rw [toFiber_pair, toFiber_pair] at h
  exact h

end Pair
end Dia

namespace Theory.Hom

open Dia

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {T U V W : Theory C} {k l : ℤ}
  {R S : Type} [CommRing R] [CommRing S]

lemma eval_pair {X Y : C} (α : T.Hom U k) (u : X ⟶ Y) :
    α.eval (pair u) =
      (T.pull u).fiberMap (U.pull u) (α.app Y) (α.app X)
        (fun z => (α.natural u z).symm) := by
  refine DG.Hom.ext fun x => ?_
  refine Prod.ext rfl ?_
  change Index.Mode.fastTw k 1 (α.app X x.2) = tw k (α.app X x.2)
  rw [Index.Mode.fastTw_eq, mul_one]

lemma eval_pair₀ {X Y : C} (α : T.Hom U) (u : X ⟶ Y) (x) :
    α.eval (pair u) x = (α.app Y x.1, α.app X x.2) := rfl

end Theory.Hom
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
