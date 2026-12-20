module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Around

/-!
# Group spaces

Pointwise commutative groups compatible with grids. All morphisms into a group
space form a commutative group; this is not limited to the additive morphisms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Space

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B]
variable {W X Y Z : Space A} {ι : Type}

/-- A commutative group structure on a space. -/
protected class Group (X : Space A) where
  [pts (R : LR A) : AddCommGroup (X R)]
  map_add {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S) (x y) :
    X.map g (x + y) = X.map g x + X.map g y

attribute [instance_reducible, instance] Group.pts
attribute [simp] Group.map_add

instance : Space.Group (pt A) where
  pts _ := inferInstanceAs (AddCommGroup Unit)
  map_add _ _ _ := rfl

instance [Space.Group X] (φ : A →+* B) : Space.Group (X.base φ) where
  pts R := inferInstanceAs (AddCommGroup (X (R.restrict φ)))
  map_add g x y := Group.map_add (g.restrict φ) x y

instance [Space.Group X] [Space.Group Y] : Space.Group (X.prod Y) where
  pts R := inferInstanceAs (AddCommGroup (X R × Y R))
  map_add g x y := Prod.ext
    (Group.map_add g (fun i => (x i).1) (fun i => (y i).1))
    (Group.map_add g (fun i => (x i).2) (fun i => (y i).2))

instance {F : ι → Space A} [∀ i, Space.Group (F i)] : Space.Group (pi F) where
  pts R := inferInstanceAs (AddCommGroup (∀ i, F i R))
  map_add g x y := funext fun j =>
    Group.map_add g (fun i => x i j) (fun i => y i j)

section Map

variable (X) [Space.Group X] {R : ι → LR A} {S T : LR A}

def mapAddHom (g : Grid R S) : (∀ i, X (R i)) →+ X S :=
  .mk' (X.map g) (Group.map_add g)

def mapOneAddHom (f : S →ₐ[A] T) : X S →+ X T :=
  .mk' (X.mapOne f) (fun x y => Group.map_add (.one f) (fun _ => x) (fun _ => y))

@[simp] theorem mapOne_zero (u : S →ₐ[A] T) :
    X.mapOne u (0) = 0 :=
  map_zero (X.mapOneAddHom u)

@[simp] theorem mapOne_add (u : S →ₐ[A] T) (f g : X S) :
    X.mapOne u (f + g) = X.mapOne u f + X.mapOne u g :=
  map_add (X.mapOneAddHom u) f g

@[simp] theorem mapOne_neg (u : S →ₐ[A] T) (f : X S) :
    X.mapOne u (-f) = -X.mapOne u f :=
  map_neg (X.mapOneAddHom u) f

@[simp] theorem mapOne_sub (u : S →ₐ[A] T) (f g : X S) :
    X.mapOne u (f - g) = X.mapOne u f - X.mapOne u g :=
  map_sub (X.mapOneAddHom u) f g

@[simp] theorem mapOne_nsmul (u : S →ₐ[A] T) (n : ℕ) (f : X S) :
    X.mapOne u (n • f) = n • X.mapOne u f :=
  map_nsmul (X.mapOneAddHom u) n f

@[simp] theorem mapOne_zsmul (u : S →ₐ[A] T) (n : ℤ) (f : X S) :
    X.mapOne u (n • f) = n • X.mapOne u f :=
  map_zsmul (X.mapOneAddHom u) n f

@[simp] theorem mapOne_sum (u : S →ₐ[A] T) {κ : Type*} (s : Finset κ) (f : κ → (X S)) :
    X.mapOne u (∑ i ∈ s, f i) = ∑ i ∈ s, X.mapOne u (f i) :=
  map_sum (X.mapOneAddHom u) f s

variable {X}

@[simp] theorem Group.map_zero (u : Grid R S) :
    X.map u (0) = 0 :=
  _root_.map_zero (X.mapAddHom u)

@[simp] theorem Group.map_neg (u : Grid R S) (f : ∀ i, X (R i)) :
    X.map u (-f) = -X.map u f :=
  _root_.map_neg (X.mapAddHom u) f

@[simp] theorem Group.map_sub (u : Grid R S) (f g : ∀ i, X (R i)) :
    X.map u (f - g) = X.map u f - X.map u g :=
  _root_.map_sub (X.mapAddHom u) f g

@[simp] theorem Group.map_nsmul (u : Grid R S) (n : ℕ) (f : ∀ i, X (R i)) :
    X.map u (n • f) = n • X.map u f :=
  _root_.map_nsmul (X.mapAddHom u) n f

@[simp] theorem Group.map_zsmul (u : Grid R S) (n : ℤ) (f : ∀ i, X (R i)) :
    X.map u (n • f) = n • X.map u f :=
  _root_.map_zsmul (X.mapAddHom u) n f

@[simp] theorem Group.map_sum (u : Grid R S) {κ : Type*} (s : Finset κ) (f : κ → (∀ i, X (R i))) :
    X.map u (∑ i ∈ s, f i) = ∑ i ∈ s, X.map u (f i) :=
  _root_.map_sum (X.mapAddHom u) f s

end Map

section Morphisms

variable [Space.Group Y]

instance : Zero (X ⟶ Y) :=
  ⟨⟨fun _ => 0, fun u _ => (Group.map_zero u).symm⟩⟩

instance : Add (X ⟶ Y) :=
  ⟨fun f g => ⟨fun x => f x + g x, fun u x => by
    rw [f.natural, g.natural]
    exact (Group.map_add u (fun i => f (x i)) (fun i => g (x i))).symm⟩⟩

instance : Neg (X ⟶ Y) :=
  ⟨fun f => ⟨fun x => -f x, fun u x => by
    rw [f.natural]
    exact (Group.map_neg u (fun i => f (x i))).symm⟩⟩

instance : _root_.Sub (X ⟶ Y) :=
  ⟨fun f g => ⟨fun x => f x - g x, fun u x => by
    rw [f.natural, g.natural]
    exact (Group.map_sub u (fun i => f (x i)) (fun i => g (x i))).symm⟩⟩

instance : SMul ℕ (X ⟶ Y) :=
  ⟨fun n f => ⟨fun x => n • f x, fun u x => by
    rw [f.natural]
    exact (Group.map_nsmul u n (fun i => f (x i))).symm⟩⟩

instance : SMul ℤ (X ⟶ Y) :=
  ⟨fun n f => ⟨fun x => n • f x, fun u x => by
    rw [f.natural]
    exact (Group.map_zsmul u n (fun i => f (x i))).symm⟩⟩

instance : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup
    (fun f (R : LR A) (x : X R) => f x)
    (fun _ _ h => Hom.ext _ _ fun {R} x => congrFun (congrFun h R) x)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def evalAddHom (Y : Space A) [Space.Group Y] {R : LR A} (x : X R) : (X ⟶ Y) →+ Y R :=
  .mk' (fun f => f x) (fun _ _ => rfl)

@[simp] theorem Hom.zero_apply {R : LR A} (x : X R) :
    (0 : X ⟶ Y) x = 0 := rfl

@[simp] theorem Hom.add_apply (f g : X ⟶ Y) {R : LR A} (x : X R) :
    (f + g) x = f x + g x := rfl

@[simp] theorem Hom.neg_apply (f : X ⟶ Y) {R : LR A} (x : X R) :
    (-f) x = -f x := rfl

@[simp] theorem Hom.sub_apply (f g : X ⟶ Y) {R : LR A} (x : X R) :
    (f - g) x = f x - g x := rfl

@[simp] theorem Hom.nsmul_apply (n : ℕ) (f : X ⟶ Y) {R : LR A} (x : X R) :
    (n • f) x = n • f x := rfl

@[simp] theorem Hom.zsmul_apply (n : ℤ) (f : X ⟶ Y) {R : LR A} (x : X R) :
    (n • f) x = n • f x := rfl

@[simp] theorem Hom.sum_apply {κ : Type*} (s : Finset κ) (f : κ → (X ⟶ Y)) {R : LR A} (x : X R) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, (f i) x :=
  _root_.map_sum (evalAddHom Y x) f s

def precompAddHom (Y : Space A) [Space.Group Y] (u : W ⟶ X) : (X ⟶ Y) →+ (W ⟶ Y) :=
  .mk' (u ≫ ·) (fun _ _ => rfl)

@[simp] theorem Hom.comp_zero (u : W ⟶ X) :
    u ≫ (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem Hom.comp_add (u : W ⟶ X) (f g : X ⟶ Y) :
    u ≫ (f + g) = (u ≫ f) + (u ≫ g) := rfl

@[simp] theorem Hom.comp_neg (u : W ⟶ X) (f : X ⟶ Y) :
    u ≫ (-f) = -(u ≫ f) := rfl

@[simp] theorem Hom.comp_sub (u : W ⟶ X) (f g : X ⟶ Y) :
    u ≫ (f - g) = (u ≫ f) - (u ≫ g) := rfl

@[simp] theorem Hom.comp_nsmul (u : W ⟶ X) (n : ℕ) (f : X ⟶ Y) :
    u ≫ (n • f) = n • (u ≫ f) := rfl

@[simp] theorem Hom.comp_zsmul (u : W ⟶ X) (n : ℤ) (f : X ⟶ Y) :
    u ≫ (n • f) = n • (u ≫ f) := rfl

@[simp] theorem Hom.comp_sum (u : W ⟶ X) {κ : Type*} (s : Finset κ) (f : κ → (X ⟶ Y)) :
    u ≫ (∑ i ∈ s, f i) = ∑ i ∈ s, (u ≫ (f i)) :=
  _root_.map_sum (precompAddHom Y u) f s

def baseAddHom (X Y : Space A) [Space.Group Y] (φ : A →+* B) :
    (X ⟶ Y) →+ (X.base φ ⟶ Y.base φ) :=
  .mk' (fun f => f.base φ) (fun _ _ => rfl)

@[simp] theorem Hom.base_zero (φ : A →+* B) :
    (0 : X ⟶ Y).base φ = 0 := rfl

@[simp] theorem Hom.base_add (f g : X ⟶ Y) (φ : A →+* B) :
    (f + g).base φ = f.base φ + g.base φ := rfl

@[simp] theorem Hom.base_neg (f : X ⟶ Y) (φ : A →+* B) :
    (-f).base φ = -f.base φ := rfl

@[simp] theorem Hom.base_sub (f g : X ⟶ Y) (φ : A →+* B) :
    (f - g).base φ = f.base φ - g.base φ := rfl

@[simp] theorem Hom.base_nsmul (n : ℕ) (f : X ⟶ Y) (φ : A →+* B) :
    (n • f).base φ = n • f.base φ := rfl

@[simp] theorem Hom.base_zsmul (n : ℤ) (f : X ⟶ Y) (φ : A →+* B) :
    (n • f).base φ = n • f.base φ := rfl

@[simp] theorem Hom.base_sum {κ : Type*} (s : Finset κ) (f : κ → (X ⟶ Y)) (φ : A →+* B) :
    (∑ i ∈ s, f i).base φ = ∑ i ∈ s, (f i).base φ :=
  _root_.map_sum (baseAddHom X Y φ) f s

end Morphisms

section Value

variable [IsLocalRing A] [Space.Group X]

def valueEquiv (X : Space A) [Space.Group X] : (pt A ⟶ X) ≃+ X (LR.self A) where
  toFun := value
  invFun := ofValue
  left_inv := ofValue_value
  right_inv := value_ofValue
  map_add' _ _ := rfl

@[simp] theorem valueEquiv_apply (f : pt A ⟶ X) : X.valueEquiv f = value f := rfl

@[simp] theorem valueEquiv_symm_apply (x : X (LR.self A)) :
    X.valueEquiv.symm x = ofValue x := rfl

@[simp] theorem value_zero :
    value (0 : pt A ⟶ X) = 0 := rfl

@[simp] theorem value_add (f g : pt A ⟶ X) :
    value (f + g) = value f + value g := rfl

@[simp] theorem value_neg (f : pt A ⟶ X) :
    value (-f) = -value f := rfl

@[simp] theorem value_sub (f g : pt A ⟶ X) :
    value (f - g) = value f - value g := rfl

@[simp] theorem value_nsmul (n : ℕ) (f : pt A ⟶ X) :
    value (n • f) = n • value f := rfl

@[simp] theorem value_zsmul (n : ℤ) (f : pt A ⟶ X) :
    value (n • f) = n • value f := rfl

@[simp] theorem value_sum {κ : Type*} (s : Finset κ) (f : κ → (pt A ⟶ X)) :
    value (∑ i ∈ s, f i) = ∑ i ∈ s, value (f i) :=
  _root_.map_sum (X.valueEquiv) f s

@[simp] theorem ofValue_zero :
    ofValue (0 : X (LR.self A)) = 0 :=
  _root_.map_zero (X.valueEquiv.symm)

@[simp] theorem ofValue_add (f g : X (LR.self A)) :
    ofValue (f + g) = ofValue f + ofValue g :=
  _root_.map_add (X.valueEquiv.symm) f g

@[simp] theorem ofValue_neg (f : X (LR.self A)) :
    ofValue (-f) = -ofValue f :=
  _root_.map_neg (X.valueEquiv.symm) f

@[simp] theorem ofValue_sub (f g : X (LR.self A)) :
    ofValue (f - g) = ofValue f - ofValue g :=
  _root_.map_sub (X.valueEquiv.symm) f g

@[simp] theorem ofValue_nsmul (n : ℕ) (f : X (LR.self A)) :
    ofValue (n • f) = n • ofValue f :=
  _root_.map_nsmul (X.valueEquiv.symm) n f

@[simp] theorem ofValue_zsmul (n : ℤ) (f : X (LR.self A)) :
    ofValue (n • f) = n • ofValue f :=
  _root_.map_zsmul (X.valueEquiv.symm) n f

@[simp] theorem ofValue_sum {κ : Type*} (s : Finset κ) (f : κ → (X (LR.self A))) :
    ofValue (∑ i ∈ s, f i) = ∑ i ∈ s, ofValue (f i) :=
  _root_.map_sum (X.valueEquiv.symm) f s

end Value

section Translation

variable [Space.Group X]

/-- Translation by a global point. -/
def translate (p : pt A ⟶ X) : X ⟶ X := 𝟙 X + (toPt X ≫ p)

@[simp] theorem translate_apply (p : pt A ⟶ X) {R : LR A} (x : X R) :
    translate p x = x + p (R := R) () := rfl

@[simp] theorem translate_zero : translate (0 : pt A ⟶ X) = 𝟙 X := by
  simp [translate]

theorem translate_add (p q : pt A ⟶ X) :
    translate (p + q) = translate p ≫ translate q :=
  Hom.ext _ _ fun _ => (add_assoc ..).symm

def translateIso (p : pt A ⟶ X) : X ≅ X where
  hom := translate p
  inv := translate (-p)
  hom_inv_id := by rw [← translate_add]; simp
  inv_hom_id := by rw [← translate_add]; simp

instance (p : pt A ⟶ X) : IsIso (translate p) :=
  inferInstanceAs (IsIso (translateIso p).hom)

theorem comp_translate (f : Y ⟶ X) (p : pt A ⟶ X) :
    f ≫ translate p = f + (toPt Y ≫ p) := rfl

@[simp] theorem point_translate (p q : pt A ⟶ X) :
    p ≫ translate q = p + q := rfl

theorem base_translate (p : pt A ⟶ X) (φ : A →+* B) :
    (translate p).base φ = translate (p.base φ) := rfl

end Translation

section Additive

variable [Space.Group X] [Space.Group Y] [Space.Group Z]

/-- A morphism respecting addition. -/
def Hom.Additive (u : X ⟶ Y) : Prop :=
  ∀ ⦃R : LR A⦄ (x x' : X R), u (x + x') = u x + u x'

namespace Hom.Additive

section Map
variable {u : X ⟶ Y} (h : u.Additive)

def addHom (h : u.Additive) (R : LR A) : X R →+ Y R := .mk' (fun x => u x) (@h R)

def postcompAddHom (h : u.Additive) (W : Space A) : (W ⟶ X) →+ (W ⟶ Y) :=
  .mk' (· ≫ u) (fun _ _ => Hom.ext _ _ fun _ => h _ _)

include h
variable {R : LR A}

theorem map_zero :
    u (0 : X R) = 0 :=
  _root_.map_zero (h.addHom R)

theorem map_add (f g : X R) :
    u (f + g) = u f + u g :=
  _root_.map_add (h.addHom R) f g

theorem map_neg (f : X R) :
    u (-f) = -u f :=
  _root_.map_neg (h.addHom R) f

theorem map_sub (f g : X R) :
    u (f - g) = u f - u g :=
  _root_.map_sub (h.addHom R) f g

theorem map_nsmul (n : ℕ) (f : X R) :
    u (n • f) = n • u f :=
  _root_.map_nsmul (h.addHom R) n f

theorem map_zsmul (n : ℤ) (f : X R) :
    u (n • f) = n • u f :=
  _root_.map_zsmul (h.addHom R) n f

theorem map_sum {κ : Type*} (s : Finset κ) (f : κ → (X R)) :
    u (∑ i ∈ s, f i) = ∑ i ∈ s, u (f i) :=
  _root_.map_sum (h.addHom R) f s

theorem zero_comp :
    (0 : W ⟶ X) ≫ u = 0 :=
  _root_.map_zero (h.postcompAddHom W)

theorem add_comp (f g : W ⟶ X) :
    (f + g) ≫ u = (f ≫ u) + (g ≫ u) :=
  _root_.map_add (h.postcompAddHom W) f g

theorem neg_comp (f : W ⟶ X) :
    (-f) ≫ u = -(f ≫ u) :=
  _root_.map_neg (h.postcompAddHom W) f

theorem sub_comp (f g : W ⟶ X) :
    (f - g) ≫ u = (f ≫ u) - (g ≫ u) :=
  _root_.map_sub (h.postcompAddHom W) f g

theorem nsmul_comp (n : ℕ) (f : W ⟶ X) :
    (n • f) ≫ u = n • (f ≫ u) :=
  _root_.map_nsmul (h.postcompAddHom W) n f

theorem zsmul_comp (n : ℤ) (f : W ⟶ X) :
    (n • f) ≫ u = n • (f ≫ u) :=
  _root_.map_zsmul (h.postcompAddHom W) n f

theorem sum_comp {κ : Type*} (s : Finset κ) (f : κ → (W ⟶ X)) :
    (∑ i ∈ s, f i) ≫ u = ∑ i ∈ s, ((f i) ≫ u) :=
  _root_.map_sum (h.postcompAddHom W) f s

theorem translate_comp (p : pt A ⟶ X) :
    translate p ≫ u = u ≫ translate (p ≫ u) :=
  Hom.ext _ _ fun _ => h _ _

end Map

theorem zero : (0 : X ⟶ Y).Additive :=
  fun _ _ _ => (add_zero _).symm

theorem add {u v : X ⟶ Y} (hu : u.Additive) (hv : v.Additive) :
    (u + v).Additive := by
  intro R x y
  simp only [Hom.add_apply, hu.map_add, hv.map_add]
  exact add_add_add_comm ..

theorem neg {u : X ⟶ Y} (hu : u.Additive) : (-u).Additive := by
  intro R x y
  rw [Hom.neg_apply, hu, neg_add]
  rfl

end Hom.Additive

/-- Additive morphisms as a subgroup. -/
def additives (X Y : Space A) [Space.Group X] [Space.Group Y] : AddSubgroup (X ⟶ Y) where
  carrier := {u | u.Additive}
  add_mem' := Hom.Additive.add
  zero_mem' := Hom.Additive.zero
  neg_mem' := Hom.Additive.neg

@[simp] theorem mem_additives (u : X ⟶ Y) : u ∈ additives X Y ↔ u.Additive := Iff.rfl

namespace Hom.Additive

theorem sub {u v : X ⟶ Y} (hu : u.Additive) (hv : v.Additive) :
    (u - v).Additive :=
  (additives X Y).sub_mem hu hv

theorem nsmul {u : X ⟶ Y} (hu : u.Additive) (n : ℕ) : (n • u).Additive :=
  (additives X Y).nsmul_mem hu n

theorem zsmul {u : X ⟶ Y} (hu : u.Additive) (n : ℤ) : (n • u).Additive :=
  (additives X Y).zsmul_mem hu n

theorem sum {κ : Type*} {s : Finset κ} {u : κ → (X ⟶ Y)}
    (hu : ∀ i ∈ s, (u i).Additive) :
    (∑ i ∈ s, u i).Additive :=
  (additives X Y).sum_mem hu

theorem id : Hom.Additive (𝟙 X) := fun _ _ _ => rfl

theorem comp {u : X ⟶ Y} {v : Y ⟶ Z} (hu : u.Additive) (hv : v.Additive) :
    (u ≫ v).Additive := by
  intro R x y
  simp only [comp_apply, hu.map_add, hv.map_add]

theorem base {u : X ⟶ Y} (hu : u.Additive) (φ : A →+* B) :
    (u.base φ).Additive :=
  fun {R} => @hu (R.restrict φ)

theorem inv {e : X ≅ Y} (he : e.hom.Additive) : e.inv.Additive := by
  intro R x y
  calc
    e.inv (x + y) = e.inv (e.hom (e.inv x + e.inv y)) := by
      rw [he, hom_inv_apply, hom_inv_apply]
    _ = _ := inv_hom_apply ..

theorem toPt : X.toPt.Additive := fun _ _ _ => rfl

theorem fst : (Space.fst X Y).Additive := fun _ _ _ => rfl

theorem snd : (Space.snd X Y).Additive := fun _ _ _ => rfl

theorem pair {u : X ⟶ Y} {v : X ⟶ Z} (hu : u.Additive) (hv : v.Additive) :
    (u.pair v).Additive :=
  fun _ x y => Prod.ext (hu x y) (hv x y)

theorem prod [Space.Group W] {u : W ⟶ X} {v : Y ⟶ Z} (hu : u.Additive) (hv : v.Additive) :
    (u.prod v).Additive :=
  (fst.comp hu).pair (snd.comp hv)

variable {F : ι → Space A} [∀ i, Space.Group (F i)]

theorem proj {i : ι} : (Space.proj F i).Additive := fun _ _ _ => rfl

theorem pi {u : ∀ i, X ⟶ F i} (hu : ∀ i, (u i).Additive) : (Hom.pi u).Additive :=
  fun _ x y => funext fun i => hu i x y

end Hom.Additive

end Additive

section Projections

variable {R : LR A} [Space.Group X] [Space.Group Y]

@[simp] theorem prod_fst_zero :
    (0 : X.prod Y R).1 = 0 := rfl

@[simp] theorem prod_fst_add (f g : X.prod Y R) :
    (f + g).1 = f.1 + g.1 := rfl

@[simp] theorem prod_fst_neg (f : X.prod Y R) :
    (-f).1 = -f.1 := rfl

@[simp] theorem prod_fst_sub (f g : X.prod Y R) :
    (f - g).1 = f.1 - g.1 := rfl

@[simp] theorem prod_fst_nsmul (n : ℕ) (f : X.prod Y R) :
    (n • f).1 = n • f.1 := rfl

@[simp] theorem prod_fst_zsmul (n : ℤ) (f : X.prod Y R) :
    (n • f).1 = n • f.1 := rfl

@[simp] theorem prod_fst_sum {κ : Type*} (s : Finset κ) (f : κ → (X.prod Y R)) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  (Hom.Additive.fst (X := X) (Y := Y)).map_sum s f

@[simp] theorem prod_snd_zero :
    (0 : X.prod Y R).2 = 0 := rfl

@[simp] theorem prod_snd_add (f g : X.prod Y R) :
    (f + g).2 = f.2 + g.2 := rfl

@[simp] theorem prod_snd_neg (f : X.prod Y R) :
    (-f).2 = -f.2 := rfl

@[simp] theorem prod_snd_sub (f g : X.prod Y R) :
    (f - g).2 = f.2 - g.2 := rfl

@[simp] theorem prod_snd_nsmul (n : ℕ) (f : X.prod Y R) :
    (n • f).2 = n • f.2 := rfl

@[simp] theorem prod_snd_zsmul (n : ℤ) (f : X.prod Y R) :
    (n • f).2 = n • f.2 := rfl

@[simp] theorem prod_snd_sum {κ : Type*} (s : Finset κ) (f : κ → (X.prod Y R)) :
    (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 :=
  (Hom.Additive.snd (X := X) (Y := Y)).map_sum s f

variable {F : ι → Space A} [∀ i, Space.Group (F i)]

@[simp] theorem pi_zero_apply (j : ι) :
    (0 : pi F R) j = 0 := rfl

@[simp] theorem pi_add_apply (f g : pi F R) (j : ι) :
    (f + g) j = f j + g j := rfl

@[simp] theorem pi_neg_apply (f : pi F R) (j : ι) :
    (-f) j = -f j := rfl

@[simp] theorem pi_sub_apply (f g : pi F R) (j : ι) :
    (f - g) j = f j - g j := rfl

@[simp] theorem pi_nsmul_apply (n : ℕ) (f : pi F R) (j : ι) :
    (n • f) j = n • f j := rfl

@[simp] theorem pi_zsmul_apply (n : ℤ) (f : pi F R) (j : ι) :
    (n • f) j = n • f j := rfl

@[simp] theorem pi_sum_apply {κ : Type*} (s : Finset κ) (f : κ → (pi F R)) (j : ι) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, (f i) j :=
  (Hom.Additive.proj (i := j) (F := F)).map_sum s f

end Projections

end OAI.NumberTheory.BSD.RADCOM.AG.Space
