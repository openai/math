module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Affine

/-! # Cartesian bundles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory
namespace BSD.P6.PathMark

universe v u v' u'

namespace VB
variable {X Y Z : QP ℚ} (E F : VB X) {s t : Y ⟶ X}

def move (h : s = t) : E.pull s ⟶ E.pull t := eqToHom (congrArg E.pull h)

theorem move_id : E.move (rfl : s = s) = 𝟙 _ := rfl

instance (h : s = t) : IsIso (E.move h) := by unfold move; infer_instance

variable {F}

@[reassoc] theorem move_trans {r} (h : s = t) (k : t = r) :
    E.move h ≫ E.move k = E.move (h.trans k) := by
  cases h; cases k; rfl

theorem move_pull (h : s = t) (a : Z ⟶ Y) :
    (E.move h).pull a = E.move (show a ≫ s = a ≫ t by rw [h]) := by
  cases h; rfl

@[reassoc] theorem move_nat (h : s = t) (f : E ⟶ F) :
    E.move h ≫ f.pull t = f.pull s ≫ F.move h := by
  cases h; rfl

variable {E}
instance (f : E ⟶ F) [IsIso f] (u : Y ⟶ X) : IsIso (f.pull u) :=
  (pulling u).map_isIso f
end VB

/-- Cartesian family of vector bundles. Transitions assembled on all
probes into the base, to simplify transports. -/
structure VRep {C : Type u} [Category.{v} C] (X : C ⥤ QP ℚ) where
  obj (i : C) : VB (X.obj i)
  map {i j} {T} (f : i ⟶ j) (s : T ⟶ X.obj i) (t : T ⟶ X.obj j)
    (w : s ≫ X.map f = t) : (obj i).pull s ⟶ (obj j).pull t
  iso_map {i j} {T} (f : i ⟶ j) s t w : IsIso (map f (T := T) s t w)
  map_id {T} (i) (s : T ⟶ X.obj i) : map (𝟙 i) s s (by simp) = 𝟙 _
  map_comp {i j k} {T} (f : i ⟶ j) (g : j ⟶ k) (r : T ⟶ X.obj i) s t w w' :
    map (f ≫ g) r t (by rw [X.map_comp, ← Category.assoc, w, w']) =
      map f r s w ≫ map g s t w'
  map_pull {i j} {T T'} (f : i ⟶ j) (a : T' ⟶ T) s t w :
    (map f s t w).pull a = map f (a ≫ s) (a ≫ t) (by rw [Category.assoc, w])

namespace VRep
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {X Y Z : C ⥤ QP ℚ} {E F G : VRep X}

attribute [instance] iso_map

abbrev arrow (E : VRep X) {i j} (f : i ⟶ j) : E.obj i ⟶ (E.obj j).pull (X.map f) :=
  E.map f (𝟙 _) _ rfl

theorem pull_arrow (E : VRep X) {i j} {T} (f : i ⟶ j) (s : T ⟶ X.obj i) :
    (E.arrow f).pull s = E.map f s (s ≫ X.map f) rfl :=
  E.map_pull f s _ _ _

@[ext] structure Hom (E F : VRep X) where
  app (i : C) : E.obj i ⟶ F.obj i
  naturality {i j} {T} (f : i ⟶ j) (s : T ⟶ X.obj i) t w :
    E.map f s t w ≫ (app j).pull t = (app i).pull s ≫ F.map f s t w

attribute [reassoc] Hom.naturality

instance : Category (VRep X) where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, fun _ _ _ _ => rfl⟩
  comp a b := ⟨fun i => a.app i ≫ b.app i, fun f s t w =>
    (a.naturality_assoc f s t w ((b.app _).pull t)).trans
      (congrArg (_ ≫ ·) (b.naturality f s t w))⟩
  comp_id _ := rfl
  id_comp _ := rfl
  assoc _ _ _ := rfl

theorem hom_ext {f g : E ⟶ F} (h : ∀ i, f.app i = g.app i) : f = g :=
  Hom.ext (funext h)

@[simp] theorem id_app (i) : (𝟙 E : E ⟶ E).app i = 𝟙 _ := rfl
@[simp] theorem comp_app (a : E ⟶ F) (b : F ⟶ G) (i) :
    (a ≫ b).app i = a.app i ≫ b.app i := rfl

@[reassoc] theorem Hom.arrow (a : E ⟶ F) {i j} (f : i ⟶ j) :
    E.arrow f ≫ (a.app j).pull (X.map f) = a.app i ≫ F.arrow f :=
  a.naturality f (𝟙 _) _ _

def mkHom (app : ∀ i, E.obj i ⟶ F.obj i)
    (h : ∀ {i j} (f : i ⟶ j), E.arrow f ≫ (app j).pull (X.map f) =
      app i ≫ F.arrow f) : E ⟶ F :=
  ⟨app, by
    rintro i j T f s _ rfl
    erw [← E.pull_arrow, ← F.pull_arrow]
    exact congrArg (VB.Hom.pull · s) (h f)⟩

@[instance_reducible]
def eval (X : C ⥤ QP ℚ) (i : C) : VRep X ⥤ VB (X.obj i) where
  obj E := E.obj i
  map a := a.app i
  map_id _ := rfl
  map_comp _ _ := rfl

instance (a : E ⟶ F) [IsIso a] (i) : IsIso (a.app i) := (eval X i).map_isIso a

@[instance_reducible]
def appIso (e : E ≅ F) (i) : E.obj i ≅ F.obj i := (eval X i).mapIso e

@[instance_reducible]
def mkIso (e : ∀ i, E.obj i ≅ F.obj i)
    (h : ∀ {i j T} (f : i ⟶ j) (s : T ⟶ X.obj i) t w,
      E.map f s t w ≫ (e j).hom.pull t = (e i).hom.pull s ≫ F.map f s t w) :
    E ≅ F where
  hom := ⟨fun i => (e i).hom, h⟩
  inv := ⟨fun i => (e i).inv, by
    intro i j T f s t w
    change _ ≫ (VB.pullIso (e j) t).inv = (VB.pullIso (e i) s).inv ≫ _
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (h f s t w).symm⟩
  hom_inv_id := hom_ext fun i => (e i).hom_inv_id
  inv_hom_id := hom_ext fun i => (e i).inv_hom_id

theorem isIso (a : E ⟶ F) (h : ∀ i, IsIso (a.app i)) : IsIso a :=
  (mkIso (fun i => asIso (a.app i)) a.naturality).isIso_hom

def Rank (E : VRep X) (r : ℕ) := ∀ i, (E.obj i).Rank r
def Surj (a : E ⟶ F) := ∀ i, VB.Surj (a.app i)

theorem Rank.iso {r} (h : E.Rank r) (e : E ≅ F) : F.Rank r :=
  fun i => (h i).iso (appIso e i)

/-! ### Change of index category and base -/

theorem map_congr (E : VRep X) {i j T s t} {f g : i ⟶ j} (h : f = g) (w w') :
    E.map (T := T) f s t w = E.map g s t w' := by cases h; rfl

@[instance_reducible]
def pre (E : VRep X) (K : D ⥤ C) : VRep (K ⋙ X) where
  obj i := E.obj (K.obj i)
  map f := E.map (K.map f)
  iso_map f s t w := E.iso_map _ _ _ w
  map_id i s := (E.map_congr (K.map_id i) _ (by simp)).trans (E.map_id _ s)
  map_comp f g _ s _ w w' :=
    (E.map_congr (K.map_comp f g) _ (by
      rw [X.map_comp, ← Category.assoc]
      exact (congrArg (· ≫ _) w).trans w')).trans (E.map_comp _ _ _ s _ w w')
  map_pull f a s t w := E.map_pull (K.map f) a s t w

def Hom.pre (a : E ⟶ F) (K : D ⥤ C) : E.pre K ⟶ F.pre K :=
  ⟨fun i => a.app (K.obj i), fun f => a.naturality (K.map f)⟩

@[instance_reducible]
def preF (X : C ⥤ QP ℚ) (K : D ⥤ C) : VRep X ⥤ VRep (K ⋙ X) where
  obj E := E.pre K
  map a := a.pre K
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible]
def preIso (e : E ≅ F) (K : D ⥤ C) : E.pre K ≅ F.pre K :=
  (preF X K).mapIso e

theorem Rank.pre {r} (h : E.Rank r) (K : D ⥤ C) : (E.pre K).Rank r :=
  fun i => h (K.obj i)

theorem post (u : Y ⟶ X) {i j T} {f : i ⟶ j} {s : T ⟶ Y.obj i} {t}
    (w : s ≫ Y.map f = t) :
    (s ≫ u.app i) ≫ X.map f = t ≫ u.app j := by
  rw [Category.assoc, ← u.naturality, ← Category.assoc, w]

@[instance_reducible]
def pull (E : VRep X) (u : Y ⟶ X) : VRep Y where
  obj i := (E.obj i).pull (u.app i)
  map f _ _ w := E.map f _ _ (post u w)
  iso_map f _ _ w := E.iso_map f _ _ (post u w)
  map_id i _ := E.map_id i _
  map_comp f g _ _ _ w w' := E.map_comp f g _ _ _ (post u w) (post u w')
  map_pull f a _ _ w := E.map_pull f a _ _ (post u w)

def Hom.pull (a : E ⟶ F) (u : Y ⟶ X) : E.pull u ⟶ F.pull u :=
  ⟨fun i => (a.app i).pull (u.app i), fun f _ _ w => a.naturality f _ _ (post u w)⟩

@[instance_reducible]
def pulling (u : Y ⟶ X) : VRep X ⥤ VRep Y where
  obj E := E.pull u
  map a := a.pull u
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible]
def pullIso (e : E ≅ F) (u : Y ⟶ X) : E.pull u ≅ F.pull u :=
  (pulling u).mapIso e

theorem Rank.pull {r} (h : E.Rank r) (u : Y ⟶ X) : (E.pull u).Rank r :=
  fun i => (h i).pull _

@[instance_reducible]
def move (E : VRep X) {u v : Y ⟶ X} (w : u = v) : E.pull u ⟶ E.pull v :=
  eqToHom (congrArg E.pull w)

instance (E : VRep X) {u v : Y ⟶ X} (w : u = v) : IsIso (E.move w) := by
  unfold move; infer_instance

theorem move_app (E : VRep X) {u v : Y ⟶ X} (w : u = v) (i) :
    (E.move w).app i = (E.obj i).move (congrArg (fun a => a.app i) w) := by cases w; rfl

open Functor

theorem pull_id (E : VRep X) : E.pull (𝟙 _) = E := rfl
theorem pull_comp (E : VRep X) (u : Y ⟶ X) (v : Z ⟶ Y) :
    E.pull (v ≫ u) = (E.pull u).pull v := rfl
theorem pre_pull (E : VRep X) (u : Y ⟶ X) (K : D ⥤ C) :
    (E.pull u).pre K = (E.pre K).pull (whiskerLeft K u) := rfl

def along (E : VRep X) {K L : D ⥤ C} (α : K ⟶ L) :
    E.pre K ⟶ (E.pre L).pull (whiskerRight α X) :=
  ⟨fun i => E.arrow (α.app i), by
    intro i j T f s t w
    change E.map (K.map f) s t w ≫ (E.arrow (α.app j)).pull t =
      (E.arrow (α.app i)).pull s ≫
      E.map (L.map f) (s ≫ X.map (α.app i)) (t ≫ X.map (α.app j)) (post (whiskerRight α X) w)
    erw [E.pull_arrow, E.pull_arrow, ← E.map_comp, ← E.map_comp]
    exact E.map_congr (α.naturality f) _ _⟩

instance (E : VRep X) {K L : D ⥤ C} (α : K ⟶ L) : IsIso (E.along α) :=
  isIso _ fun i => E.iso_map (α.app i) (𝟙 _) _ rfl

/-! ### Constructor from transitions -/

section
variable (V : ∀ i, VB (X.obj i))
  (a : ∀ {i j} (f : i ⟶ j), V i ⟶ (V j).pull (X.map f))

@[instance_reducible]
def make
    (hid : ∀ i, a (𝟙 i) = (V i).move (X.map_id i).symm)
    (hcomp : ∀ {i j k} (f : i ⟶ j) (g : j ⟶ k), a (f ≫ g) =
      a f ≫ (a g).pull (X.map f) ≫ (V k).move (X.map_comp f g).symm)
    (hiso : ∀ {i j} (f : i ⟶ j), IsIso (a f)) :
    VRep X where
  obj := V
  map {_ j _} f s _ w := (a f).pull s ≫ (V j).move w
  iso_map f _ _ _ := by have := hiso f; infer_instance
  map_id i s := by
    rw [hid, VB.move_pull]
    exact (V i).move_trans _ _
  map_comp {i j k _} f g r _ _ w w' := by
    subst_vars
    rw [hcomp]
    change ((a f).pull r ≫ ((a g).pull (r ≫ X.map f)) ≫
      ((V k).move (X.map_comp f g).symm).pull r) ≫ (V k).move (show r ≫ X.map (f ≫ g) = (r ≫ X.map f) ≫ X.map g by simp) = _
    erw [VB.move_pull, Category.assoc ((a f).pull r), Category.assoc ((a g).pull _), VB.move_trans]
    rfl
  map_pull f a s _ w := by subst_vars; rfl
end

/-! ### Constant base -/
section
variable {S : QP ℚ}

/-- A functor inverting all arrows ("local system"). -/
@[instance_reducible]
def system (F : C ⥤ VB S) (h : ∀ {i j} (f : i ⟶ j), IsIso (F.map f)) :
    VRep ((const C).obj S) :=
  make F.obj F.map (fun i => F.map_id i) (fun f g => F.map_comp f g) h

theorem arrow_system (F : C ⥤ VB S) (h) {i j} (f : i ⟶ j) :
    (system F h).arrow f = F.map f := rfl

def systemMap {F G : C ⥤ VB S} (h k) (α : F ⟶ G) :
    system F h ⟶ system G k :=
  mkHom α.app (fun f => α.naturality f)

/-- Constant family over constant base. -/
@[instance_reducible]
def fixed (C : Type u) [Category.{v} C] (V : VB S) :
    VRep ((const C).obj S) :=
  system ((const C).obj V) (fun _ => IsIso.id _)

@[instance_reducible]
def fixedF (C : Type u) [Category.{v} C] (S : QP ℚ) :
    VB S ⥤ VRep ((const C).obj S) where
  obj := fixed C
  map a := mkHom (fun _ => a) (fun _ => rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem fixed_rank {V : VB S} {r} (h : V.Rank r) : (fixed C V).Rank r :=
  fun _ => h

/-- Construct an iso by specifying data-components
of transitions. In particular useful over constant base by reducing to arrows. -/
def ofArrows (E F : VRep X)
    (e : ∀ i, E.obj i ≅ F.obj i)
    (h : ∀ {i j} (f : i ⟶ j), E.arrow f ≫ (e j).hom.pull (X.map f) =
      (e i).hom ≫ F.arrow f) :
    E ≅ F :=
  mkIso e (mkHom _ h).naturality

def fixedPull {T} (V : VB S) (u : T ⟶ S) :
    fixed C (V.pull u) ≅ (fixed C V).pull ((const C).map u) :=
  ofArrows _ _ (fun _ => .refl _) (fun _ => rfl)

/-- Restriction along constant index, when base is also constant. -/
def fixedPre (E : VRep ((const C).obj S)) (i : C) :
    E.pre ((const D).obj i) ≅ fixed D (E.obj i) :=
  ofArrows _ _ (fun _ => .refl _) (fun _ => E.map_id i (𝟙 _))
end

/-- Restriction to one index. -/
def toFixed (E : VRep X) (i : C) :
    E.pre ((const D).obj i) ≅ (fixed D (E.obj i)).pull
      (constComp D i X).hom :=
  mkIso (fun _ => .refl _) (by
    intro a b T f s t w
    have h : s ≫ X.map (𝟙 i) = t := w
    have e : s = t := (congrArg (s ≫ ·) (X.map_id i).symm).trans h
    cases e
    exact E.map_id i s)

end VRep

/-! ## Universal category of bundles of given rank -/

structure VR (r : ℕ) where
  base : QP ℚ
  bundle : VB base
  rank : bundle.Rank r

namespace VR
variable {r : ℕ}

structure Hom (X Y : VR r) where
  base : X.base ⟶ Y.base
  map {T} (s : T ⟶ X.base) (t : T ⟶ Y.base) (w : s ≫ base = t) :
    X.bundle.pull s ⟶ Y.bundle.pull t
  iso {T} (s : T ⟶ X.base) t w : IsIso (map s t w)
  map_pull {T T'} (a : T' ⟶ T) s t w : (map s t w).pull a =
    map (a ≫ s) (a ≫ t) (by rw [Category.assoc, w])

attribute [instance] Hom.iso

variable {X Y Z : VR r}

theorem Hom.ext {f g : Hom X Y} (h : f.base = g.base)
    (m : ∀ {T} (s : T ⟶ X.base) t w w', f.map s t w = g.map s t w') : f = g := by
  cases f; cases g
  cases h
  congr
  funext _ s t w
  exact m s t w w

def id (X : VR r) : Hom X X where
  base := 𝟙 X.base
  map _ _ w := X.bundle.move w
  iso _ _ _ := by infer_instance
  map_pull a _ _ w := X.bundle.move_pull w a

def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  base := f.base ≫ g.base
  map s t w := f.map s _ rfl ≫ g.map _ t w
  iso _ _ _ := by infer_instance
  map_pull a s t w := congrArg₂ (· ≫ ·) (f.map_pull a s _ rfl) (g.map_pull a _ t w)

instance : Category (VR r) where
  Hom := Hom
  id := id
  comp := comp
  id_comp _ := rfl
  comp_id _ := Hom.ext rfl (by rintro _ _ _ _ rfl; rfl)
  assoc _ _ _ := rfl

@[simp] theorem id_base (X : VR r) : (𝟙 X : X ⟶ X).base = 𝟙 _ := rfl
@[simp] theorem comp_base (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).base = f.base ≫ g.base := rfl

theorem comp_map (f : X ⟶ Y) (g : Y ⟶ Z)
    {T} (r : T ⟶ X.base) s t w w' :
    (f ≫ g).map r t (by rw [comp_base, ← Category.assoc, w, w']) =
      f.map r s w ≫ g.map s t w' := by
  subst s; rfl

@[instance_reducible]
def U (r : ℕ) : VR r ⥤ QP ℚ where
  obj X := X.base
  map f := f.base

@[instance_reducible]
def taut (r : ℕ) : VRep (U r) where
  obj X := X.bundle
  map f := f.map
  iso_map f := f.iso
  map_id _ _ := rfl
  map_comp f g := comp_map f g
  map_pull f := f.map_pull

theorem rank_taut (r : ℕ) : (taut r).Rank r := fun X => X.rank

def ofMap (u : X.base ⟶ Y.base) (a : X.bundle ⟶ Y.bundle.pull u) [IsIso a] :
    X ⟶ Y :=
  ⟨u, fun s _ w => a.pull s ≫ Y.bundle.move w, fun _ _ _ => by infer_instance,
   fun _ _ _ w => by subst_vars; rfl⟩

abbrev Hom.arrow (f : X ⟶ Y) : X.bundle ⟶ Y.bundle.pull f.base :=
  f.map (𝟙 _) _ rfl

theorem hom_ext {f g : X ⟶ Y} (h : f.base = g.base)
    (k : f.arrow ≫ Y.bundle.move h = g.arrow) : f = g := by
  refine Hom.ext h ?_
  cases f; cases g; cases h
  rintro T s _ rfl w'
  rename_i b m i p m' i' p'
  exact (p s (𝟙 _) b rfl).symm.trans ((congrArg (VB.Hom.pull · s) k).trans (p' s (𝟙 _) b rfl))

theorem exists_leftInv (f : X ⟶ Y) [IsIso f.base] :
    ∃ g : Y ⟶ X, g.base = inv f.base ∧ g ≫ f = 𝟙 _ := by
    let v := inv f.base
    have r : v ≫ f.base = 𝟙 _ := IsIso.inv_hom_id _
    let b := f.map v (𝟙 _) r
    let g : Y ⟶ X := ofMap v (inv b)
    refine ⟨g, rfl, ?_⟩
    · refine Hom.ext r ?_
      intro T s t w w'
      have : s = t := w'
      cases this
      exact (congrArg ((inv b).pull s ≫ ·) (f.map_pull s v _ r).symm).trans
        (congrArg (VB.Hom.pull · s) (IsIso.inv_hom_id b))

instance : (U r).ReflectsIsomorphisms where
  reflects f h := by
    have : IsIso f.base := h
    obtain ⟨g,hg,q⟩ := exists_leftInv f
    have : IsIso g.base := by rw [hg]; infer_instance
    obtain ⟨k,-,e⟩ := exists_leftInv g
    have : k = f := by rw [← Category.comp_id k, ← q, ← Category.assoc, e, Category.id_comp]
    subst k
    exact ⟨g,e,q⟩

end VR

namespace VRep
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {X Y Z : C ⥤ QP ℚ} {E F G : VRep X} {r : ℕ}

@[instance_reducible]
def lift (E : VRep X) (h : E.Rank r) : C ⥤ VR r where
  obj i := ⟨X.obj i, E.obj i, h i⟩
  map f := ⟨X.map f, E.map f, E.iso_map f, E.map_pull f⟩
  map_id i := VR.Hom.ext (X.map_id i) fun s t _ w => by
    have : s = t := w
    cases this
    exact E.map_id i s
  map_comp f g := VR.Hom.ext (X.map_comp f g) fun s t _ w =>
    E.map_comp f g s _ t rfl w

theorem lift_U (h : E.Rank r) : E.lift h ⋙ VR.U r = X := rfl

theorem pre_lift (h : E.Rank r) : (VR.taut r).pre (E.lift h) = E := rfl

theorem lift_pre (h : E.Rank r) (K : D ⥤ C) :
    (E.pre K).lift (h.pre K) = K ⋙ E.lift h := rfl

theorem lift_taut (r) : (VR.taut r).lift (VR.rank_taut r) = 𝟭 _ := rfl

@[instance_reducible]
def liftMap {F : VRep Y} (h : E.Rank r) (k : F.Rank r)
    (u : X ⟶ Y) (e : E ≅ F.pull u) :
    E.lift h ⟶ F.lift k where
  app i := @VR.ofMap _ _ _ (u.app i) (e.hom.app i) (appIso e i).isIso_hom
  naturality {i j} f := by
    refine VR.Hom.ext (u.naturality f) ?_
    rintro T s _ rfl w
    exact e.hom.naturality f s _ rfl

open Functor

theorem liftMap_U {F : VRep Y} (h : E.Rank r) (k : F.Rank r)
    (u : X ⟶ Y) (e : E ≅ F.pull u) :
    whiskerRight (liftMap h k u e) (VR.U r) = u := rfl

theorem along_liftMap {F : VRep Y} (h : E.Rank r) (k : F.Rank r)
    (u : X ⟶ Y) (e : E ≅ F.pull u) :
    (VR.taut r).along (liftMap h k u e) = e.hom := rfl

instance {F : VRep Y} (h : E.Rank r) (k : F.Rank r)
    (u : X ⟶ Y) [IsIso u] (e : E ≅ F.pull u) :
    IsIso (liftMap h k u e) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro i
  have : IsIso ((VR.U r).map ((liftMap h k u e).app i)) := inferInstanceAs (IsIso (u.app i))
  exact isIso_of_reflects_iso _ (VR.U r)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep
