module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.CategoryTheory.Iso
public import Mathlib.RingTheory.LocalRing.Defs

/-!
# Spaces

A concrete basic category for doing algebraic geometry, using points valued
in local rings as the primary notion. Transport tests include homomorphisms
out of products; this makes natural functions on every affine exactly its
ring elements, and makes matrix cocycles on affines locally trivial without
any extra hypothesis.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- Local test algebra. -/
structure LR (A : Type) [CommRing A] where
  carrier : Type
  [ring : CommRing carrier]
  [loc : IsLocalRing carrier]
  [alg : Algebra A carrier]

namespace LR

instance : CoeSort (LR A) Type := ⟨carrier⟩
attribute [instance] ring loc alg

/-- Bundle a local algebra. -/
abbrev of (A R : Type) [CommRing A] [CommRing R] [IsLocalRing R] [Algebra A R] : LR A :=
  ⟨R⟩

/-- Restrict scalars, retaining scalar action for strict unitality. -/
def restrict (R : LR B) (f : A →+* B) : LR A where
  carrier := R
  alg := {
    smul := fun a => (f a • ·)
    algebraMap := (algebraMap B R).comp f
    commutes' := fun a x => Algebra.commutes (f a) x
    smul_def' := fun a x => Algebra.smul_def (f a) x
  }

@[simp] lemma restrict_id (R : LR A) : R.restrict (.id A) = R := rfl

lemma restrict_comp (R : LR C) (g : B →+* C) (f : A →+* B) :
    R.restrict (g.comp f) = (R.restrict g).restrict f := rfl

end LR

/-- A map from a grid of tests to one. -/
abbrev Grid {ι : Type} (R : ι → LR A) (S : LR A) := ((i : ι) → R i) →ₐ[A] S

namespace Grid

variable {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}

def proj (R : ι → LR A) (i : ι) : Grid R (R i) := Pi.evalAlgHom _ _ i

@[simp] lemma proj_apply (i : ι) (x : (i : ι) → R i) : proj R i x = x i := rfl

def thenMap (f : ∀ j, Grid R (S j)) (g : Grid S T) : Grid R T :=
  g.comp (AlgHom.pi f)

@[simp] lemma thenMap_apply (f : ∀ j, Grid R (S j)) (g : Grid S T) (x : ∀ i, R i) :
    thenMap f g x = g (fun j => f j x) := rfl

/-- Unary maps as grids. -/
def one {R : LR A} (f : R →ₐ[A] T) : Grid (fun _ : Unit => R) T :=
  f.comp (proj (fun _ : Unit => R) ())

@[simp] lemma one_apply {R : LR A} (f : R →ₐ[A] T) (x : Unit → R) :
    one f x = f (x ()) := rfl

def restrict {R : ι → LR B} {S : LR B} (f : Grid R S) (φ : A →+* B) :
    Grid (fun i => (R i).restrict φ) (S.restrict φ) :=
  ⟨f.toRingHom, fun a => f.commutes (φ a)⟩

end Grid

/-- A space specified by its local-ring points and actions on grids.

`map f x` combines a tuple of points into one via a ring homomorphism from
the product. `mapOne` is ordinary functoriality on points as a special case.
-/
structure Space (A : Type) [CommRing A] where
  pts (R : LR A) : Type
  map {ι : Type} {R : ι → LR A} {S : LR A} :
    Grid R S → (∀ i, pts (R i)) → pts S
  map_proj {ι : Type} (R : ι → LR A) (i : ι) (x : ∀ i, pts (R i)) :
    map (.proj R i) x = x i
  map_thenMap {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x : ∀ i, pts (R i)) :
    map (.thenMap f g) x = map g fun j => map (f j) x

namespace Space

instance : CoeFun (Space A) (fun _ => LR A → Type) := ⟨pts⟩

attribute [simp] map_proj map_thenMap

variable {X Y Z : Space A}

def mapOne (X : Space A) {R S : LR A} (f : R →ₐ[A] S) (x : X R) : X S :=
  X.map (.one f) fun _ => x

@[simp] lemma mapOne_id {R : LR A} (x : X R) : X.mapOne (.id A R) x = x :=
  X.map_proj (fun _ : Unit => R) () (fun _ => x)

/-- A morphism acts naturally on points. -/
structure Hom (X Y : Space A) where
  app {R : LR A} : X R → Y R
  natural {ι : Type} {R : ι → LR A} {S} (f : Grid R S) (x) : app (X.map f x) = Y.map f fun i => app (x i)

instance : Category (Space A) where
  Hom := Hom
  id _ := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨fun x => g.app (f.app x), fun _ _ => by rw [f.natural, g.natural]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : CoeFun (X ⟶ Y) (fun _ => ∀ {R}, X R → Y R) := ⟨Hom.app⟩

@[ext] lemma Hom.ext (f g : X ⟶ Y) (h : ∀ {R} (x : X R), f x = g x) : f = g := by
  cases f; cases g
  congr
  funext
  exact h _

@[simp] lemma Hom.natural_one (f : X ⟶ Y) {R S : LR A} (φ : R →ₐ[A] S) (x : X R) :
    f (X.mapOne φ x) = Y.mapOne φ (f x) := f.natural (.one φ) (fun _ => x)

@[simp] lemma id_apply {R} (x : X R) : (𝟙 X) x = x := rfl
@[simp] lemma comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) {R} (x : X R) :
    (f ≫ g) x = g (f x) := rfl

@[simp] lemma inv_hom_apply (e : X ≅ Y) {R} (x : X R) : e.inv (e.hom x) = x := by
  rw [← comp_apply, e.hom_inv_id, id_apply]
@[simp] lemma hom_inv_apply (e : X ≅ Y) {R} (x : Y R) : e.hom (e.inv x) = x := by
  rw [← comp_apply, e.inv_hom_id, id_apply]

section

variable (pts : LR B → Type)
  (map : ∀ {ι : Type} {R : ι → LR B} {S : LR B},
    Grid R S → (∀ i, pts (R i)) → pts S)

def ProjLaw : Prop := ∀ {ι : Type} (R : ι → LR B) (i : ι) (x : ∀ i, pts (R i)),
    map (.proj R i) x = x i

def CompLaw : Prop := ∀ {ι κ : Type} {R : ι → LR B} {S : κ → LR B} {T : LR B}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x : ∀ i, pts (R i)),
    map (.thenMap f g) x = map g fun j => map (f j) x

/-- Constructor with proof fields factored through predicates for
performance of definitional equality: comparing proofs may infer
their types to check proof irrelevance; ascribing these predicate
types (via `id`) keeps them short. -/
abbrev mkFast (h : ProjLaw pts map) (k : CompLaw pts map) : Space B :=
  @Space.mk _ _ pts @map (@id (ProjLaw pts map) @h) (@id (CompLaw pts map) @k)

end

/-- Base change. Commutes definitionally with composition, identities, products. -/
def base (X : Space A) (φ : A →+* B) : Space B :=
  mkFast (fun R => X (R.restrict φ)) (fun f => X.map (f.restrict φ))
    (fun {_} _ => X.map_proj _)
    (fun {_ _ _ _ _} f g => X.map_thenMap (fun j => (f j).restrict φ) (g.restrict φ))

@[simp] lemma base_id (X : Space A) : X.base (.id A) = X := rfl

lemma base_base (X : Space A) (φ : A →+* B) (ψ : B →+* C) :
    (X.base φ).base ψ = X.base (ψ.comp φ) := rfl

def Hom.base (f : X ⟶ Y) (φ : A →+* B) : X.base φ ⟶ Y.base φ :=
  ⟨fun {R} => @Hom.app _ _ X Y f (R.restrict φ), fun g => f.natural (g.restrict φ)⟩

lemma Hom.base_apply (f : X ⟶ Y) (φ : A →+* B) {R} (x : X.base φ R) :
    f.base φ x = f (R := R.restrict φ) x := rfl

def baseIso (e : X ≅ Y) (φ : A →+* B) : X.base φ ≅ Y.base φ where
  hom := e.hom.base φ
  inv := e.inv.base φ
  hom_inv_id := congrArg (Hom.base · φ) e.hom_inv_id
  inv_hom_id := congrArg (Hom.base · φ) e.inv_hom_id

/-- Terminal space. -/
def pt (A : Type) [CommRing A] : Space A where
  pts _ := Unit
  map _ _ := ()
  map_proj _ _ _ := rfl
  map_thenMap _ _ _ := rfl

instance (R : LR A) : Unique (pt A R) := inferInstanceAs (Unique Unit)

def toPt (X : Space A) : X ⟶ pt A :=
  ⟨fun _ => (), fun _ _ => rfl⟩

instance : Unique (X ⟶ pt A) := ⟨⟨X.toPt⟩, fun _ => Hom.ext _ _ (fun _ => rfl)⟩

/-- Product. -/
def prod (X Y : Space A) : Space A where
  pts R := X R × Y R
  map f x := (X.map f (fun i => (x i).1), Y.map f (fun i => (x i).2))
  map_proj _ _ _ := Prod.ext (by simp) (by simp)
  map_thenMap _ _ _ := Prod.ext (by simp) (by simp)

def fst (X Y : Space A) : X.prod Y ⟶ X :=
  ⟨fun x => x.1, fun _ _ => rfl⟩

def snd (X Y : Space A) : X.prod Y ⟶ Y :=
  ⟨fun x => x.2, fun _ _ => rfl⟩

def Hom.pair (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ X.prod Y :=
  ⟨fun z => (f z, g z), fun u z => Prod.ext (f.natural u z) (g.natural u z)⟩

def Hom.prod {W : Space A} (f : X ⟶ Y) (g : Z ⟶ W) : X.prod Z ⟶ Y.prod W :=
  Hom.pair (fst _ _ ≫ f) (snd _ _ ≫ g)

@[simp] lemma fst_apply {R} (x : X.prod Y R) : fst X Y x = x.1 := rfl
@[simp] lemma snd_apply {R} (x : X.prod Y R) : snd X Y x = x.2 := rfl

@[simp] lemma Hom.pair_apply (f : Z ⟶ X) (g : Z ⟶ Y) {R} (z : Z R) :
    f.pair g z = (f z, g z) := rfl

@[simp] lemma Hom.prod_apply {W : Space A} (f : X ⟶ Y) (g : Z ⟶ W) {R} (x : X.prod Z R) :
    f.prod g x = (f x.1, g x.2) := rfl

section
variable {ι : Type} {F : ι → Space A}

def pi (F : ι → Space A) : Space A where
  pts R := ∀ i, F i R
  map f x i := (F i).map f fun j => x j i
  map_proj _ _ _ := funext fun _ => by simp
  map_thenMap _ _ _ := funext fun _ => by simp

def proj (F : ι → Space A) (i : ι) : pi F ⟶ F i :=
  ⟨fun x => x i, fun _ _ => rfl⟩

@[simp] lemma proj_apply (i : ι) {R} (x : pi F R) : proj F i x = x i := rfl

def Hom.pi (f : ∀ i, X ⟶ F i) : X ⟶ pi F :=
  ⟨fun x i => f i x, fun g x => funext fun i => (f i).natural g x⟩

@[simp] lemma Hom.pi_apply (f : ∀ i, X ⟶ F i) {R} (x : X R) (i : ι) :
    Hom.pi f x i = f i x := rfl
end

/-- A subfunctor. -/
structure Sub (X : Space A) where
  mem {R} (x : X R) : Prop
  map_mem {ι : Type} {R : ι → LR A} {S : LR A} (f : Grid R S) {x} :
    (∀ i, mem (x i)) → mem (X.map f x)

namespace Sub

instance : CoeFun X.Sub (fun _ => ∀ {R}, X R → Prop) := ⟨mem⟩

@[ext] lemma ext {U V : X.Sub} (h : ∀ {R} (x : X R), U x ↔ V x) : U = V := by
  cases U; cases V
  congr
  funext
  exact propext (h _)

instance : PartialOrder X.Sub where
  le U V := ∀ ⦃R⦄ (x : X R), U x → V x
  le_refl _ _ _ := id
  le_trans _ _ _ h k _ x a := k x (h x a)
  le_antisymm _ _ h k := ext fun x => ⟨h x, k x⟩

instance : OrderTop X.Sub where
  top := ⟨fun _ => True, fun _ _ _ => trivial⟩
  le_top _ _ _ _ := trivial

instance : SemilatticeInf X.Sub where
  inf U V := ⟨fun x => U x ∧ V x, fun f _ h =>
    ⟨U.map_mem f (fun i => (h i).1), V.map_mem f (fun i => (h i).2)⟩⟩
  inf_le_left _ _ _ _ := And.left
  inf_le_right _ _ _ _ := And.right
  le_inf _ _ _ h k _ x a := ⟨h x a, k x a⟩

@[simp] lemma inf_apply (U V : X.Sub) {R} (x : X R) :
    (U ⊓ V : X.Sub) x ↔ U x ∧ V x := Iff.rfl
@[simp] lemma top_apply {R} (x : X R) : (⊤ : X.Sub) x := trivial

def space (U : X.Sub) : Space A where
  pts R := {x : X R // U x}
  map f x := ⟨X.map f fun i => (x i).1, U.map_mem f (fun i => (x i).2)⟩
  map_proj _ _ _ := Subtype.ext (by simp)
  map_thenMap _ _ _ := Subtype.ext (by simp)

/-- Inclusion. -/
def ι (U : X.Sub) : U.space ⟶ X := ⟨fun x => x.1, fun _ _ => rfl⟩

@[simp] lemma ι_apply (U : X.Sub) {R} (x : U.space R) : U.ι x = x.1 := rfl

def lift (U : X.Sub) (f : Y ⟶ X) (h : ∀ {R} (y : Y R), U (f y)) : Y ⟶ U.space :=
  ⟨fun y => ⟨f y, h y⟩, fun g x => Subtype.ext (f.natural g x)⟩

@[simp] lemma lift_apply (U : X.Sub) (f : Y ⟶ X) (h : ∀ {R} (y : Y R), U (f y))
    {R} (x : Y R) : U.lift f h x = ⟨f x, h x⟩ := rfl

def incl (U V : X.Sub) (h : U ≤ V) : U.space ⟶ V.space :=
  V.lift U.ι (fun y => h _ y.2)

@[simp] lemma incl_apply (U V : X.Sub) (h : U ≤ V) {R} (x : U.space R) :
    U.incl V h x = ⟨x.1, h _ x.2⟩ := rfl

def pull (U : X.Sub) (f : Y ⟶ X) : Y.Sub where
  mem y := U (f y)
  map_mem g := by
    intro x h
    rw [f.natural]
    exact U.map_mem g h

@[simp] lemma pull_apply (U : X.Sub) (f : Y ⟶ X) {R} (x : Y R) :
    U.pull f x ↔ U (f x) := Iff.rfl

def base (U : X.Sub) (φ : A →+* B) : (X.base φ).Sub where
  mem {R} := U.mem (R := R.restrict φ)
  map_mem f := U.map_mem (f.restrict φ)

end Sub

end Space

end OAI.NumberTheory.BSD.RADCOM.AG
