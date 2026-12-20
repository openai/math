module

public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Ops
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Bundle links

Links identify a family with a single image bundle. We use links wherever
possible instead of an arbitrary choice of image bundle: for example,
forming the tensor product of two links gives a link to the actual tensor
product, avoiding coherence isomorphisms.

* `P.has`: any UI family has a link.
* `Link.map`, `Link.mapIso`, `Link.change`: transport arrows, compare links.
* `Link.relHom` and `Link.relIso`: predicates of correspondence of a
  family of arrows and one arrow.
* `Link.prod`, `Link.pi`, `Link.tens`, `P.unit`: basic constructors.

See also the corresponding Stage APIs applied to
`l.obj` (additive and monoidal coherent transport) and
`l.fiber` (exact monoidal generic transport).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}

theorem adm_fiber (h : UI u X) : P.G.adm (fun i => (X i).fiber) :=
  P.square.adm_left (fun i => (X i).link) (P.C.root (P.adm_ui h))

section

variable (h : UI u X) {o : B.C.Obj} {z : B.G.Obj}
variable (a : P.C.Link (fun i => (X i).obj) o)
variable (b : P.G.Link (fun i => (X i).fiber) z)

/-- Target bundle using prescribed representatives on both sides. -/
@[implicit_reducible] def image (h : UI u X)
    (a : P.C.Link (fun i => (X i).obj) o)
    (b : P.G.Link (fun i => (X i).fiber) z) : B.Bundle :=
  ⟨o, z, P.square.right (fun i => (X i).link) a b, P.free h a⟩

@[implicit_reducible] def imageLink : P.Link X (P.image h a b) :=
  ⟨h, a, b, P.square.compat_right (fun i => (X i).link) a b⟩

/-- Standard target bundle (using both standard objects). -/
@[implicit_reducible] def bundle (h : UI u X) : B.Bundle :=
  P.image h (P.C.root (P.adm_ui h)) (P.G.root (P.adm_fiber h))

@[implicit_reducible] def root : P.Link X (P.bundle h) :=
  P.imageLink h _ _

theorem has (h : UI u X) : ∃ x, Nonempty (P.Link X x) :=
  ⟨_, ⟨P.root h⟩⟩

/-- Construct a bundle link using an object link. -/
@[implicit_reducible] def ofObj (h : UI u X) (x : B.Bundle)
    (l : P.C.Link (fun i => (X i).obj) x.obj) : P.Link X x :=
  ⟨h, l, _, P.square.compat_bottom ..⟩

end

namespace Link
variable {P} (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

@[ext] theorem ext {l m : P.Link X x} (h : l.obj = m.obj) : l = m := by
  rcases l with ⟨_, _, _, cl⟩
  rcases m with ⟨_, _, _, cm⟩
  cases h
  cases cl.bottom_unique cm
  rfl

def map (f : ∀ i, X i ⟶ᵦ Y i) : x ⟶ᵦ y where
  obj := l.obj.map m.obj fun i => (f i).obj
  fiber := l.fiber.map m.fiber fun i => (f i).fiber
  comm := (l.comm.relHom m.comm rfl (fun i => (f i).comm)).mpr rfl

def relHom (f : ∀ i, X i ⟶ᵦ Y i) (a : x ⟶ᵦ y) : Prop :=
  l.obj.relHom m.obj (fun i => (f i).obj) a.obj

theorem rel_map (f : ∀ i, X i ⟶ᵦ Y i) : l.relHom m f (l.map m f) := rfl

@[simp] theorem map_obj (f : ∀ i, X i ⟶ᵦ Y i) :
    (l.map m f).obj = l.obj.map m.obj fun i => (f i).obj := rfl

@[simp] theorem map_fiber (f : ∀ i, X i ⟶ᵦ Y i) :
    (l.map m f).fiber = l.fiber.map m.fiber fun i => (f i).fiber := rfl

theorem map_integral (f : ∀ i, (X i).fiber ⟶ₒ (Y i).fiber)
    (h : ∀ i, (X i).Integral (Y i) (f i)) :
    x.Integral y (l.fiber.map m.fiber f) :=
  (l.map m (fun i => (h i).lift)).integral

-- API adapted from BSD.Cat.Ultra.Link.

@[simp]
theorem map_id : l.map l (fun i => (X i).id) = x.id :=
  Bundle.Hom.ext l.obj.map_id

theorem map_comp (g : ∀ i, Y i ⟶ᵦ Z i) (f : ∀ i, X i ⟶ᵦ Y i) :
    l.map n (fun i => g i ∘ᵦ f i) = m.map n g ∘ᵦ l.map m f :=
  Bundle.Hom.ext (l.obj.map_comp m.obj n.obj _ _)

theorem map_add (f g : ∀ i, X i ⟶ᵦ Y i) :
    l.map m (fun i => f i + g i) = l.map m f + l.map m g :=
  Bundle.Hom.ext (l.obj.map_add m.obj _ _)

@[simp] theorem map_zero : l.map m 0 = 0 := by
  have h : l.map m (0 + 0) = l.map m 0 + l.map m 0 := l.map_add m 0 0
  apply add_left_cancel (a := l.map m 0)
  rw [← h, add_zero, add_zero]

def mapAdd : (∀ i, X i ⟶ᵦ Y i) →+ (x ⟶ᵦ y) where
  toFun := l.map m
  map_zero' := l.map_zero m
  map_add' := l.map_add m

theorem map_neg (f : ∀ i, X i ⟶ᵦ Y i) :
    l.map m (fun i => -f i) = -(l.map m f) :=
  (l.mapAdd m).map_neg _

theorem map_sub (f g : ∀ i, X i ⟶ᵦ Y i) :
    l.map m (fun i => f i - g i) = l.map m f - l.map m g :=
  (l.mapAdd m).map_sub _ _

theorem map_sum {α : Type*} (s : Finset α) (f : ∀ _ : α, ∀ i, X i ⟶ᵦ Y i) :
    l.map m (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, l.map m (f j) := by
  rw [show (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, f j from
    funext fun _ => (Finset.sum_apply ..).symm]
  exact _root_.map_sum (l.mapAdd m) f s

@[xfer]
theorem rel_id : l.relHom l (fun i => (X i).id) x.id :=
  l.obj.rel_id

@[xfer]
theorem rel_zero : l.relHom m (fun _ => 0) 0 :=
  l.obj.rel_zero m.obj

theorem relHom_iff {f : ∀ i, X i ⟶ᵦ Y i} {a : x ⟶ᵦ y} :
    l.relHom m f a ↔ l.map m f = a :=
  ⟨fun h => Bundle.Hom.ext h, by rintro rfl; rfl⟩

variable {l m n}
variable {f f₁ : ∀ i, X i ⟶ᵦ Y i} {g : ∀ i, Y i ⟶ᵦ Z i}
variable {a a₁ : x ⟶ᵦ y} {b : y ⟶ᵦ z}

namespace relHom
theorem eq (h : l.relHom m f a) : l.map m f = a := Bundle.Hom.ext h

theorem obj (h : l.relHom m f a) :
    l.obj.relHom m.obj (fun i => (f i).obj) a.obj := h

theorem fiber (h : l.relHom m f a) :
    l.fiber.relHom m.fiber (fun i => (f i).fiber) a.fiber := by rw [← h.eq]; rfl

theorem unique (h : l.relHom m f a) (k : l.relHom m f a₁) : a = a₁ :=
  h.eq.symm.trans k.eq
theorem congr (h : l.relHom m f a) (e : ∀ i, f i = f₁ i) : l.relHom m f₁ a :=
  (funext e) ▸ h
theorem congr_eq (h : l.relHom m f a) (k : l.relHom m f₁ a₁) (e : ∀ i, f i = f₁ i) : a = a₁ :=
  (h.congr e).unique k
@[xfer]
theorem comp (k : m.relHom n g b) (h : l.relHom m f a) :
    l.relHom n (fun i => g i ∘ᵦ f i) (b ∘ᵦ a) :=
  k.obj.comp h.obj

@[xfer]
theorem add (h : l.relHom m f a) (k : l.relHom m f₁ a₁) :
    l.relHom m (fun i => f i + f₁ i) (a + a₁) := by
  rw [relHom_iff, map_add, h.eq, k.eq]

@[xfer]
theorem neg (h : l.relHom m f a) : l.relHom m (fun i => -f i) (-a) := by
  rw [relHom_iff, map_neg, h.eq]

@[xfer]
theorem sub (h : l.relHom m f a) (k : l.relHom m f₁ a₁) :
    l.relHom m (fun i => f i - f₁ i) (a - a₁) := by
  rw [relHom_iff, map_sub, h.eq, k.eq]

@[xfer]
theorem sum {α : Type*} {s : Finset α} {f : ∀ _ : α, ∀ i, X i ⟶ᵦ Y i} {a : α → x ⟶ᵦ y}
    (h : ∀ j ∈ s, l.relHom m (f j) (a j)) :
    l.relHom m (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, a j) := by
  rw [relHom_iff, map_sum]
  exact Finset.sum_congr rfl fun j hj => (h j hj).eq

end relHom

theorem relHom_iff_fiber :
    l.relHom m f a ↔ l.fiber.relHom m.fiber (fun i => (f i).fiber) a.fiber :=
  ⟨relHom.fiber, fun h => (l.relHom_iff m).mpr (Bundle.Hom.ext_fiber h)⟩

theorem eq_of_rel_id {l m : P.Link X x} (h : l.relHom m (fun i => (X i).id) x.id) :
    l = m :=
  ext (Stage.Transport.Link.eq_of_rel_id h.obj)

theorem ext_fiber {l m : P.Link X x} (h : l.fiber = m.fiber) : l = m := by
  apply eq_of_rel_id
  rw [relHom_iff_fiber, h]
  exact m.fiber.rel_id

theorem relHom.short (h : l.relHom m f a) (k : m.relHom n g b)
    (hs : ∀ i, (f i).obj.Short (g i).obj) : a.obj.Short b.obj := by
  rw [← h.eq, ← k.eq]
  exact P.short l.obj m.obj n.obj _ _ hs

theorem relHom.injective (h : l.relHom m f a) (hf : ∀ i, Injective (f i).obj) :
    Injective a.obj := by
  rw [← Bundle.Hom.injective_iff]
  exact h.fiber.injective (fun i => (f i).injective_iff.mpr (hf i))

variable (l m n)

def mapIso (e : ∀ i, X i ≅ᵦ Y i) : x ≅ᵦ y where
  obj := l.obj.mapIso m.obj fun i => (e i).obj
  fiber := l.fiber.mapIso m.fiber fun i => (e i).fiber
  comm := (l.map m fun i => (e i).hom).comm

def relIso (e : ∀ i, X i ≅ᵦ Y i) (p : x ≅ᵦ y) : Prop :=
  l.relHom m (fun i => (e i).hom) p.hom

@[simp] theorem mapIso_obj (e : ∀ i, X i ≅ᵦ Y i) :
    (l.mapIso m e).obj = l.obj.mapIso m.obj fun i => (e i).obj := rfl

@[simp] theorem mapIso_fiber (e : ∀ i, X i ≅ᵦ Y i) :
    (l.mapIso m e).fiber = l.fiber.mapIso m.fiber fun i => (e i).fiber := rfl

@[simp] theorem mapIso_hom (e : ∀ i, X i ≅ᵦ Y i) :
    (l.mapIso m e).hom = l.map m (fun i => (e i).hom) := rfl

theorem rel_mapIso (e : ∀ i, X i ≅ᵦ Y i) : l.relIso m e (l.mapIso m e) := rfl
@[xfer]
theorem rel_refl : l.relIso l (fun i => .refl (X i)) (.refl x) := l.rel_id

variable {l m n}
namespace relIso
variable {e e₁ : ∀ i, X i ≅ᵦ Y i} {p p₁ : x ≅ᵦ y}

@[xfer]
theorem hom (h : l.relIso m e p) : l.relHom m (fun i => (e i).hom) p.hom := h

theorem obj (h : l.relIso m e p) :
    l.obj.relIso m.obj (fun i => (e i).obj) p.obj := h

theorem fiber (h : l.relIso m e p) :
    l.fiber.relIso m.fiber (fun i => (e i).fiber) p.fiber := h.hom.fiber

theorem eq (h : l.relIso m e p) : l.mapIso m e = p :=
  Bundle.Iso.ext h.obj.eq

theorem unique (h : l.relIso m e p) (k : l.relIso m e p₁) : p = p₁ :=
  h.eq.symm.trans k.eq

theorem congr (h : l.relIso m e p) (he : ∀ i, e i = e₁ i) : l.relIso m e₁ p :=
  (funext he) ▸ h

theorem congr_eq (h : l.relIso m e p) (k : l.relIso m e₁ p₁) (he : ∀ i, e i = e₁ i) : p = p₁ :=
  (h.congr he).unique k

@[xfer]
theorem trans {g : ∀ i, Y i ≅ᵦ Z i} {q : y ≅ᵦ z}
    (h : l.relIso m e p) (k : m.relIso n g q) :
    l.relIso n (fun i => (e i).trans (g i)) (p.trans q) :=
  k.hom.comp h.hom

@[xfer]
theorem symm (h : l.relIso m e p) : m.relIso l (fun i => (e i).symm) p.symm :=
  h.obj.symm

end relIso

theorem relIso_iff_fiber {e : ∀ i, X i ≅ᵦ Y i} {p : x ≅ᵦ y} :
    l.relIso m e p ↔ l.fiber.relIso m.fiber (fun i => (e i).fiber) p.fiber :=
  relHom_iff_fiber

variable (l m)

/-- Compare links on the same family. -/
def change (m : P.Link X y) : x ≅ᵦ y where
  obj := l.obj.change m.obj
  fiber := l.fiber.change m.fiber
  comm := (l.comm.relIso m.comm (l.obj.rel_change m.obj) (fun i => (X i).link.rel_refl)).mpr
    (l.fiber.rel_change m.fiber)

theorem rel_change (m : P.Link X y) :
    l.relIso m (fun i => .refl (X i)) (l.change m) :=
  l.obj.rel_change m.obj

/-- Isomorphism with the standard target bundle. -/
def iso : P.bundle l.ui ≅ᵦ x where
  obj := l.obj.iso
  fiber := l.fiber.iso
  comm := ((P.root l.ui).comm.relIso l.comm l.obj.root_rel (fun i => (X i).link.rel_refl)).mpr
    l.fiber.root_rel

theorem root_rel : (P.root l.ui).relIso l (fun i => .refl (X i)) l.iso :=
  l.obj.root_rel

/-- Move the target by a chosen isomorphism. -/
@[implicit_reducible] def relink (p : x ≅ᵦ y) : P.Link X y where
  ui := l.ui
  obj := l.obj.relink p.obj
  fiber := l.fiber.relink p.fiber
  comm := l.comm.of_surjective (l.obj.rel_relink p.obj).hom (l.fiber.rel_relink p.fiber).hom
    (fun i => (X i).link.rel_id) p.comm.hom p.fiber.surjective

theorem rel_relink (p : x ≅ᵦ y) :
    l.relIso (l.relink p) (fun i => .refl (X i)) p :=
  l.obj.rel_relink p.obj

/-- Move source and target. -/
@[implicit_reducible] def move (e : ∀ i, X i ≅ᵦ Y i) (p : x ≅ᵦ y) : P.Link Y y where
  ui := P.stable.iso l.ui e
  obj := l.obj.move (fun i => (e i).obj) p.obj
  fiber := l.fiber.move (fun i => (e i).fiber) p.fiber
  comm := l.comm.of_surjective (l.obj.rel_move _ _).hom (l.fiber.rel_move _ _).hom
    (fun i => (e i).comm.hom) p.comm.hom p.fiber.surjective

theorem rel_move (e : ∀ i, X i ≅ᵦ Y i) (p : x ≅ᵦ y) :
    l.relIso (l.move e p) e p :=
  l.obj.rel_move _ _

@[implicit_reducible] def pre (e : ∀ i, Y i ≅ᵦ X i) : P.Link Y x :=
  l.move (fun i => (e i).symm) (.refl x)

theorem rel_pre (e : ∀ i, Y i ≅ᵦ X i) :
    (l.pre e).relIso l e (.refl x) :=
  l.obj.rel_pre (fun i => (e i).obj)

/-- Copy a link to use a literally specified fiber link. -/
@[implicit_reducible] def copy (k : P.G.Link (fun i => (X i).fiber) x.fiber)
    (h : l.fiber = k) : P.Link X x :=
  ⟨l.ui, l.obj, k, h ▸ l.comm⟩

/-- Move with explicitly specified fiber link. -/
@[implicit_reducible] def moveTo (e : ∀ i, X i ≅ᵦ Y i) (p : x ≅ᵦ y)
    (k : P.G.Link (fun i => (Y i).fiber) y.fiber)
    (h : l.fiber.relIso k (fun i => (e i).fiber) p.fiber) : P.Link Y y :=
  (l.move e p).copy k
    (Stage.Transport.Link.eq_of_epi (l.rel_move e p).fiber.hom h.hom p.fiber.surjective)

theorem rel_moveTo (e : ∀ i, X i ≅ᵦ Y i) (p : x ≅ᵦ y)
    (k : P.G.Link (fun i => (Y i).fiber) y.fiber)
    (h : l.fiber.relIso k (fun i => (e i).fiber) p.fiber) :
    l.relIso (l.moveTo e p k h) e p :=
  l.rel_move e p

@[acproj] theorem change_obj (m : P.Link X y) :
    (l.change m).obj = l.obj.change m.obj := rfl

@[acproj] theorem change_fiber (m : P.Link X y) :
    (l.change m).fiber = l.fiber.change m.fiber := rfl

@[acproj] theorem iso_obj :
    (l.iso).obj = l.obj.iso := rfl

@[acproj] theorem iso_fiber :
    (l.iso).fiber = l.fiber.iso := rfl

@[acproj] theorem relink_obj (p : x ≅ᵦ y) :
    (l.relink p).obj = l.obj.relink p.obj := rfl

@[acproj] theorem relink_fiber (p : x ≅ᵦ y) :
    (l.relink p).fiber = l.fiber.relink p.fiber := rfl

@[acproj] theorem move_obj (e : ∀ i, X i ≅ᵦ Y i) (p : x ≅ᵦ y) :
    (l.move e p).obj = l.obj.move (fun i => (e i).obj) p.obj := rfl

@[acproj] theorem move_fiber (e : ∀ i, X i ≅ᵦ Y i) (p : x ≅ᵦ y) :
    (l.move e p).fiber = l.fiber.move (fun i => (e i).fiber) p.fiber := rfl

@[acproj] theorem pre_obj (e : ∀ i, Y i ≅ᵦ X i) :
    (l.pre e).obj = l.obj.pre (fun i => (e i).obj) := rfl

@[acproj] theorem pre_fiber (e : ∀ i, Y i ≅ᵦ X i) :
    (l.pre e).fiber = l.fiber.pre (fun i => (e i).fiber) := rfl

@[implicit_reducible, xfer]
def prod : P.Link (fun i => X i ×ᵦ Y i) (x ×ᵦ y) :=
  ⟨P.stable.prod l.ui m.ui, l.obj.prod m.obj, l.fiber.prod m.fiber, l.comm.prod m.comm⟩

@[acproj] theorem prod_obj :
    (l.prod m).obj = l.obj.prod m.obj := rfl

@[acproj] theorem prod_fiber :
    (l.prod m).fiber = l.fiber.prod m.fiber := rfl

@[xfer]
theorem rel_fst :
    (l.prod m).relHom l (fun i => (X i).fst (Y i)) (x.fst y) :=
  l.obj.rel_fst m.obj

@[xfer]
theorem rel_snd :
    (l.prod m).relHom m (fun i => (X i).snd (Y i)) (x.snd y) :=
  l.obj.rel_snd m.obj

variable (n)

theorem rel_prod_of {f : ∀ i, X i ⟶ᵦ Y i ×ᵦ Z i} {a : x ⟶ᵦ y ×ᵦ z}
    (h : l.relHom m (fun i => (Y i).fst (Z i) ∘ᵦ f i) (y.fst z ∘ᵦ a))
    (k : l.relHom n (fun i => (Y i).snd (Z i) ∘ᵦ f i) (y.snd z ∘ᵦ a)) :
    l.relHom (m.prod n) f a :=
  l.obj.rel_prod_of m.obj n.obj h.obj k.obj

variable {l m n}

@[xfer]
theorem relHom.prod {f : ∀ i, X i ⟶ᵦ Y i} {g : ∀ i, X i ⟶ᵦ Z i}
    {a : x ⟶ᵦ y} {b : x ⟶ᵦ z} (h : l.relHom m f a) (k : l.relHom n g b) :
    l.relHom (m.prod n) (fun i => (f i).prod (g i)) (a.prod b) :=
  l.rel_prod_of _ _ h k

@[xfer]
theorem relHom.prodMap {W : ∀ i, (A i).Bundle} {w : B.Bundle} {t : P.Link W w}
    {f : ∀ i, X i ⟶ᵦ Y i} {g : ∀ i, Z i ⟶ᵦ W i}
    {a : x ⟶ᵦ y} {b : z ⟶ᵦ w} (h : l.relHom m f a) (k : n.relHom t g b) :
    (l.prod n).relHom (m.prod t) (fun i => (f i).prodMap (g i)) (a.prodMap b) :=
  (h.comp (l.rel_fst n)).prod (k.comp (l.rel_snd n))

variable (l m)

@[xfer]
theorem rel_inl :
    l.relHom (l.prod m) (fun i => (X i).inl (Y i)) (x.inl y) :=
  l.rel_id.prod (l.rel_zero m)

@[xfer]
theorem rel_inr :
    m.relHom (l.prod m) (fun i => (X i).inr (Y i)) (x.inr y) :=
  (m.rel_zero l).prod m.rel_id

theorem eq_prod {k : P.Link (fun i => X i ×ᵦ Y i) (x ×ᵦ y)}
    (h : k.relHom l (fun i => (X i).fst (Y i)) (x.fst y))
    (g : k.relHom m (fun i => (X i).snd (Y i)) (x.snd y)) :
    k = l.prod m :=
  eq_of_rel_id (h.prod g)

end Link

section
namespace Link
variable {P} (l : P.Link X x)
variable {κ : Type} [Finite κ]
variable {V W : κ → ∀ i, (A i).Bundle} {a b : κ → B.Bundle}
variable (k : ∀ j, P.Link (V j) (a j))

@[implicit_reducible, xfer]
def pi : P.Link (fun i => Bundle.pi (fun j => V j i)) (Bundle.pi a) :=
  ⟨P.stable.pi (fun j => (k j).ui), .pi (fun j => (k j).obj), .pi (fun j => (k j).fiber),
   .pi (fun j => (k j).comm)⟩

@[acproj] theorem pi_obj :
    (pi k).obj = .pi fun j => (k j).obj := rfl

@[acproj] theorem pi_fiber :
    (pi k).fiber = .pi fun j => (k j).fiber := rfl

@[xfer]
theorem rel_eval (j) :
    (pi k).relHom (k j) (fun i => Bundle.eval (fun t => V t i) j) (Bundle.eval a j) :=
  Stage.Transport.Link.rel_eval (fun j => (k j).obj) j

theorem rel_pi_of {f : ∀ i, X i ⟶ᵦ Bundle.pi (fun j => V j i)}
    {g : x ⟶ᵦ Bundle.pi a}
    (h : ∀ j, l.relHom (k j) (fun i => Bundle.eval (fun t => V t i) j ∘ᵦ f i) (Bundle.eval a j ∘ᵦ g)) :
    l.relHom (pi k) f g :=
  l.obj.rel_pi_of (fun j => (k j).obj) (fun j => (h j).obj)

theorem eq_pi {p : P.Link (fun i => Bundle.pi (fun j => V j i)) (Bundle.pi a)}
    (h : ∀ j, p.relHom (k j) (fun i => Bundle.eval (fun t => V t i) j) (Bundle.eval a j)) :
    p = pi k :=
  eq_of_rel_id (p.rel_pi_of k h)

@[xfer]
theorem rel_single [DecidableEq κ] (j) :
    (k j).relHom (pi k) (fun i => Bundle.single (fun t => V t i) j) (Bundle.single a j) :=
  Stage.Transport.Link.rel_single (fun j => (k j).obj) j

variable {l k}

@[xfer]
theorem rel_pi {f : ∀ j i, X i ⟶ᵦ V j i} {g : ∀ j, x ⟶ᵦ a j}
    (h : ∀ j, l.relHom (k j) (f j) (g j)) :
    l.relHom (pi k) (fun i => Bundle.Hom.pi fun j => f j i) (Bundle.Hom.pi g) :=
  l.rel_pi_of _ h

@[xfer]
theorem rel_piMap {k' : ∀ j, P.Link (W j) (b j)}
    {f : ∀ j i, V j i ⟶ᵦ W j i} {g : ∀ j, a j ⟶ᵦ b j}
    (h : ∀ j, (k j).relHom (k' j) (f j) (g j)) :
    (pi k).relHom (pi k') (fun i => Bundle.Hom.piMap fun j => f j i) (Bundle.Hom.piMap g) :=
  rel_pi fun j => (h j).comp (rel_eval k j)

end Link
end

@[implicit_reducible, xfer]
def unit : P.Link (fun i => (A i).unit) B.unit :=
  ⟨P.stable.unit, P.C.unitLink, P.G.unitLink, P.monoidalSquare.unit⟩

@[acproj] theorem unit_obj : P.unit.obj = P.C.unitLink := rfl
@[acproj] theorem unit_fiber : P.unit.fiber = P.G.unitLink := rfl

namespace Link
variable {P} (l : P.Link X x) (m : P.Link Y y)

@[implicit_reducible, xfer]
def tens : P.Link (fun i => X i ⊗ᵦ Y i) (x ⊗ᵦ y) :=
  ⟨P.stable.tens l.ui m.ui, l.obj.tens m.obj, l.fiber.tens m.fiber,
   P.monoidalSquare.tens l.comm m.comm⟩

@[acproj] theorem tens_obj :
    (l.tens m).obj = l.obj.tens m.obj := rfl

@[acproj] theorem tens_fiber :
    (l.tens m).fiber = l.fiber.tens m.fiber := rfl

end Link
end Transport
end OAI.NumberTheory.BSD.AC

/-!
# Transport depends only on germs

* UI is a germ property.
* Maps on coherent links (thus also bundles) only depend on germs.
* One may relink bundle representatives by isomorphisms valid on
  an ultrafilter set.
-/

namespace OAI.NumberTheory.BSD.AC

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC}
variable {X Y Z : ∀ i, (A i).Bundle}

theorem UI.congr_law (h : UI u X)
    (e : ∀ᶠ i in (u : Filter ι), (X i).law = (Y i).law) : UI u Y := by
  obtain ⟨⟨C,hC⟩,ht⟩ := h
  refine ⟨⟨C, ?_⟩, ?_⟩
  · filter_upwards [e,hC] with i he hc
    rwa [← he]
  intro ε hε
  obtain ⟨T,hT⟩ := ht ε hε
  refine ⟨T, ?_⟩
  filter_upwards [e,hT] with i he ht
  rwa [← he]

theorem UI.congr (h : UI u X)
    (e : ∀ᶠ i in (u : Filter ι), X i = Y i) : UI u Y :=
  h.congr_law (e.mono (fun _ => congrArg Bundle.law))

variable [∀ i, (A i).Tensor]

namespace UIStable

theorem sandwich_eventually (S : UIStable u A) (hx : UI u X) (hz : UI u Z)
    (h : ∀ᶠ i in (u : Filter ι), ∃ (f : X i ⟶ᵦ Y i) (g : Y i ⟶ᵦ Z i),
      Surjective f.fiber ∧ Injective g.fiber) :
    UI u Y := by
  classical
  let p (i : ι) (x z : (A i).Bundle) := ∃ (f : x ⟶ᵦ Y i) (g : Y i ⟶ᵦ z),
    Surjective f.fiber ∧ Injective g.fiber
  let X' i := if p i (X i) (Z i) then X i else Y i
  let Z' i := if p i (X i) (Z i) then Z i else Y i
  have hall (i) : p i (X' i) (Z' i) := by
    unfold X' Z'
    split
    · assumption
    · exact ⟨(Y i).id, (Y i).id, surjective_id, injective_id⟩
  choose f g hf hg using hall
  exact S.sandwich (hx.congr (h.mono fun _ hi => (ite_eq_left hi).symm))
    (hz.congr (h.mono fun _ hi => (ite_eq_left hi).symm)) f g hf hg

theorem iso_eventually (S : UIStable u A) (h : UI u X)
    (e : ∀ᶠ i in (u : Filter ι), Nonempty (X i ≅ᵦ Y i)) : UI u Y :=
  S.sandwich_eventually h h (e.mono fun _ ⟨q⟩ =>
    ⟨q.hom, q.symm.hom, q.fiber.surjective, q.fiber.symm.injective⟩)

end UIStable

namespace Transport
variable {B : AC} [B.Tensor] {P : Transport u A B}

namespace Link

variable {x y : B.Bundle} (l : P.Link X x) (m : P.Link Y y)

theorem map_congr {f g : ∀ i, X i ⟶ᵦ Y i}
    (h : ∀ᶠ i in (u : Filter ι), f i = g i) : l.map m f = l.map m g :=
  Bundle.Hom.ext_fiber (P.limit.hom_eq (l.rel_map m f).fiber (l.rel_map m g).fiber
    (h.mono fun _ => congrArg Bundle.Hom.fiber))

theorem relHom.congr' {l : P.Link X x} {m : P.Link Y y}
    {f g : ∀ i, X i ⟶ᵦ Y i} {a : x ⟶ᵦ y} (hf : l.relHom m f a)
    (h : ∀ᶠ i in (u : Filter ι), f i = g i) : l.relHom m g a :=
  (l.relHom_iff m).mpr ((l.map_congr m h).symm.trans hf.eq)

theorem map_integral_eventually (f : ∀ i, (X i).fiber ⟶ₒ (Y i).fiber)
    (h : ∀ᶠ i in (u : Filter ι), (X i).Integral (Y i) (f i)) :
    x.Integral y (l.fiber.map m.fiber f) := by
  classical
  let g i := if (X i).Integral (Y i) (f i) then f i else 0
  rw [P.limit.hom_eq (l.fiber.rel_map m.fiber f) (l.fiber.rel_map m.fiber g)
    (h.mono fun _ hi => (ite_eq_left hi).symm)]
  refine l.map_integral m g fun i => ?_
  unfold g
  split
  · assumption
  · exact Bundle.Integral.zero _ _

end Link

section coherent
variable {M N : ∀ i, (A i).C.Obj} {a b : B.C.Obj}
variable (P)

theorem map_congr (l : P.C.Link M a) (m : P.C.Link N b)
    {f g : ∀ i, M i ⟶ₒ N i}
    (h : ∀ᶠ i in (u : Filter ι), f i = g i) : l.map m f = l.map m g := by
  classical
  obtain ⟨r⟩ := P.admC.mp l.adm
  obtain ⟨x,⟨s⟩⟩ := P.has r.ui_cover
  obtain ⟨y,⟨t⟩⟩ := P.has r.ui_kernel
  have hs := P.short t.obj s.obj l _ _ r.short
  let q i := if f i = g i then (r.cover i).id else 0
  have hq : s.relHom s q x.id := s.rel_id.congr' (h.mono fun _ hi => (ite_eq_left hi).symm)
  have e := (s.obj.rel_map l r.proj).comp hq.obj
  have e' := ((l.rel_map m f).comp e).congr_eq ((l.rel_map m g).comp e)
    (fun i => by by_cases hi : f i = g i <;> simp [q, hi])
  exact (Hom.cancel_right hs.surjective).mp e'

theorem rel_congr {l : P.C.Link M a} {m : P.C.Link N b}
    {f g : ∀ i, M i ⟶ₒ N i} {α : a ⟶ₒ b} (hf : l.relHom m f α)
    (h : ∀ᶠ i in (u : Filter ι), f i = g i) : l.relHom m g α :=
  (P.map_congr l m h).symm.trans hf.eq

theorem rel_bijective {l : P.C.Link M a} {m : P.C.Link N b}
    {f : ∀ i, M i ⟶ₒ N i} {α : a ⟶ₒ b} (hf : l.relHom m f α)
    (h : ∀ᶠ i in (u : Filter ι), Bijective (f i)) : Bijective α := by
  classical
  let e i (hi : Bijective (f i)) : M i ≅ₒ N i := ⟨f i,hi⟩
  let g i := if hi : Bijective (f i) then (e i hi).symm.hom else 0
  have hg := m.rel_map l g
  refine bijective_iff_has_inverse.mpr ⟨m.map l g, ?_, ?_⟩
  · have q := (hg.comp hf).unique (P.rel_congr l.rel_id (h.mono fun i hi => by
      dsimp [g]; rw [dite_eq_left hi]; exact (Hom.ext (e i hi).symm_apply_apply).symm))
    exact DFunLike.congr_fun q
  · have q := (hf.comp hg).unique (P.rel_congr m.rel_id (h.mono fun i hi => by
      dsimp [g]; rw [dite_eq_left hi]; exact (Hom.ext (e i hi).apply_symm_apply).symm))
    exact DFunLike.congr_fun q

end coherent

namespace Link
variable {x y : B.Bundle}
variable (l : P.Link X x) (f : ∀ i, X i ⟶ᵦ Y i)
variable (h : ∀ᶠ i in (u : Filter ι), Bijective (f i).obj) (p : x ≅ᵦ y)

include h

theorem exists_patch : ∃ m : P.Link Y y, l.relHom m f p.hom := by
  obtain ⟨z, ⟨n⟩⟩ := P.has (P.stable.iso_eventually l.ui (h.mono fun i hi => ⟨(f i).toIso hi⟩))
  let q := (l.map n f).toIso (P.rel_bijective (l.rel_map n f).obj h)
  refine ⟨n.relink (q.symm.trans p), ?_⟩
  have g := (n.rel_relink (q.symm.trans p)).hom.comp (l.rel_map n f)
  have e : (q.symm.trans p).hom ∘ᵦ l.map n f = p.hom :=
    Bundle.Hom.ext (Hom.ext fun _ => congrArg p.obj (q.obj.symm_apply_apply _))
  rw [e] at g
  exact g

def patch (h : ∀ᶠ i in (u : Filter ι), Bijective (f i).obj) (p : x ≅ᵦ y) : P.Link Y y :=
  (l.exists_patch f h p).choose

theorem rel_patch : l.relHom (l.patch f h p) f p.hom :=
  (l.exists_patch f h p).choose_spec

end Link
end Transport
end OAI.NumberTheory.BSD.AC

/-! To let Stage xfer goals invoke bundle xfer when a projection occurs,
use `open scoped OAI.NumberTheory.BSD.AC.Transport.XferProj`. For example this can infer
a Stage link on the fiber of a direct sum using local bundle links for
the two summands. It's opt-in since not all transport problems on
objects of this form involve a bundle transport. -/

namespace OAI.NumberTheory.BSD.AC.Transport.XferProj
attribute [scoped xfer] Link.obj Link.fiber Link.relHom.obj Link.relHom.fiber
  Link.relIso.obj Link.relIso.fiber
end OAI.NumberTheory.BSD.AC.Transport.XferProj
