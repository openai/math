module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Objects with an action of a ring
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w w'

/-- An object of a preadditive category with left action of a ring R. -/
structure RObj (R : Type w) [Ring R] (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- Underlying object. -/
  X : C
  /-- Action by endomorphisms. -/
  ρ : R →+* End X

namespace RObj

variable {R : Type w} [Ring R] {C : Type u} [Category.{v} C] [Preadditive C]

/-- A scalar's action as an ordinary morphism (rather than the type synonym End).
Prefer this in lemmas for ease of rewriting. -/
def act (A : RObj R C) (r : R) : A.X ⟶ A.X := (A.ρ r).asHom

section
variable (A : RObj R C)

@[simp] theorem act_zero : A.act 0 = 0 := map_zero A.ρ

@[simp] theorem act_one : A.act 1 = 𝟙 A.X := map_one A.ρ

@[simp] theorem act_add (r s : R) : A.act (r + s) = A.act r + A.act s := map_add A.ρ _ _

@[simp] theorem act_mul (r s : R) : A.act (r * s) = A.act s ≫ A.act r := map_mul A.ρ _ _

@[simp] theorem act_neg (r : R) : A.act (-r) = -A.act r := map_neg A.ρ _

@[simp] theorem act_sub (r s : R) : A.act (r - s) = A.act r - A.act s := map_sub A.ρ _ _

@[simp] theorem act_sum {I : Type*} (s : Finset I) (f : I → R) :
    A.act (∑ i ∈ s, f i) = ∑ i ∈ s, A.act (f i) :=
  map_sum A.ρ _ _

end

/-- Constructor using ordinary morphism notation instead of End. -/
@[instance_reducible]
def of (X : C) (act : R → (X ⟶ X)) (add : ∀ r s, act (r + s) = act r + act s)
    (one : act 1 = 𝟙 X) (mul : ∀ r s, act (r * s) = act s ≫ act r) :
    RObj R C where
  X := X
  ρ := {
    toFun r := End.of (act r)
    map_one' := one
    map_mul' := mul
    map_zero' := show act 0 = 0 by simpa using (add 0 0).symm
    map_add' := add
  }

/-- An equivariant morphism. -/
structure Hom (A B : RObj R C) where
  /-- Underlying morphism. -/
  hom : A.X ⟶ B.X
  /-- Equivariance. -/
  comm (r : R) : A.act r ≫ hom = hom ≫ B.act r

variable {A B D : RObj R C}

instance : Category.{v} (RObj R C) where
  Hom := Hom
  id A := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun r => by
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]⟩
  id_comp := by rintro _ _ ⟨f, h⟩; simp
  comp_id := by rintro _ _ ⟨f, h⟩; simp
  assoc := by simp

@[ext] theorem hom_ext {f g : A ⟶ B} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

attribute [reassoc] Hom.comm

@[simp] theorem id_hom (A : RObj R C) : (𝟙 A : A ⟶ A).hom = 𝟙 _ := rfl
@[simp] theorem comp_hom (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Forget action. -/
@[simps, instance_reducible]
def forget (R : Type w) [Ring R] (C : Type u) [Category.{v} C] [Preadditive C] :
    RObj R C ⥤ C where
  obj A := A.X
  map f := f.hom

instance : (forget R C).Faithful where
  map_injective h := hom_ext h

instance : Preadditive (RObj R C) where
  homGroup A B :=
    letI : Zero (A ⟶ B) := ⟨⟨0, by simp⟩⟩
    letI : Add (A ⟶ B) := ⟨fun f g => ⟨f.hom + g.hom, by simp [Hom.comm]⟩⟩
    letI : Neg (A ⟶ B) := ⟨fun f => ⟨-f.hom, by simp [Hom.comm]⟩⟩
    letI : Sub (A ⟶ B) := ⟨fun f g => ⟨f.hom - g.hom, by simp [Hom.comm]⟩⟩
    letI : SMul ℕ (A ⟶ B) := ⟨fun n f => ⟨n • f.hom, by
      simp [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Hom.comm]⟩⟩
    letI : SMul ℤ (A ⟶ B) := ⟨fun n f => ⟨n • f.hom, by
      simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Hom.comm]⟩⟩
    Function.Injective.addCommGroup (fun f : A ⟶ B => f.hom) (fun _ _ => hom_ext)
      rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ f f' g := hom_ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

instance : (forget R C).Additive where
  map_add := by intros; rfl

@[simp] theorem zero_hom : (0 : A ⟶ B).hom = 0 := rfl
@[simp] theorem add_hom (f g : A ⟶ B) : (f + g).hom = f.hom + g.hom := rfl
@[simp] theorem neg_hom (f : A ⟶ B) : (-f).hom = -f.hom := rfl
@[simp] theorem sub_hom (f g : A ⟶ B) : (f - g).hom = f.hom - g.hom := rfl

@[simp] theorem sum_hom {I : Type*} (s : Finset I) (f : I → (A ⟶ B)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  (forget R C).map_sum _ _

/-- Isomorphism from an equivariant isomorphism. -/
@[simps]
def isoMk (i : A.X ≅ B.X) (h : ∀ r, A.act r ≫ i.hom = i.hom ≫ B.act r) : A ≅ B where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun r => by
    rw [← cancel_mono i.hom, Category.assoc, i.inv_hom_id, Category.comp_id,
       Category.assoc, h, i.inv_hom_id_assoc]⟩
  hom_inv_id := hom_ext i.hom_inv_id
  inv_hom_id := hom_ext i.inv_hom_id

instance : (forget R C).ReflectsIsomorphisms where
  reflects {A B} f h := by
    let : IsIso f.hom := h
    exact (isoMk (A := A) (B := B) (asIso f.hom) f.comm).isIso_hom

section Restrict
variable {S : Type w'} [Ring S]

/-- Restriction of scalars. -/
@[instance_reducible]
def restrict (φ : R →+* S) : RObj S C ⥤ RObj R C where
  obj A := ⟨A.X, A.ρ.comp φ⟩
  map f := ⟨f.hom, fun _ => f.comm _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (φ : R →+* S) : (restrict φ (C := C)).Additive where
  map_add := by intros; rfl

/-- Objectwise restriction of scalars. -/
abbrev res (A : RObj S C) (φ : R →+* S) : RObj R C := (restrict φ).obj A

-- Note that ((restrict φ).obj A).X is definitionally A.X.
@[simp] theorem restrict_act (A : RObj S C) (φ : R →+* S) (r : R) :
    ((restrict φ).obj A).act r = A.act (φ r) := rfl

@[simp] theorem res_act (A : RObj S C) (φ : R →+* S) (r : R) :
    (A.res φ).act r = A.act (φ r) := rfl

@[simp] theorem restrict_map_hom {A B : RObj S C} (f : A ⟶ B) (φ : R →+* S) :
    ((restrict φ).map f).hom = f.hom := rfl

theorem restrict_comp {T : Type*} [Ring T] (φ : R →+* S) (ψ : S →+* T) :
    restrict (ψ.comp φ) (C := C) = restrict ψ ⋙ restrict φ := rfl

theorem restrict_id : restrict (.id R) (C := C) = 𝟭 _ := rfl

end Restrict

section Map
variable {D' : Type u'} [Category.{v'} D'] [Preadditive D']

/-- Transport along an additive functor. -/
@[instance_reducible]
def map (F : C ⥤ D') [F.Additive] : RObj R C ⥤ RObj R D' where
  obj A := of (F.obj A.X) (fun r => F.map (A.act r)) (by simp) (by simp) (by simp)
  map {A B} f := ⟨F.map f.hom, fun r => by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, f.comm]⟩
  map_id X := hom_ext (F.map_id X.X)
  map_comp f g := hom_ext (F.map_comp f.hom g.hom)

variable (F : C ⥤ D') [F.Additive]

@[simp] theorem map_act (A : RObj R C) (r : R) :
    ((map F).obj A).act r = F.map (A.act r) := rfl

@[simp] theorem map_map_hom (f : A ⟶ B) :
    ((map F).map f).hom = F.map f.hom := rfl

instance : (map F (R := R)).Additive where
  map_add := by intros; ext; simp

variable {F} {G : C ⥤ D'} [G.Additive]

/-- Transport natural transformations. -/
@[simps] def mapNat (η : F ⟶ G) : map F (R := R) ⟶ map G where
  app A := ⟨η.app A.X, fun r => η.naturality (A.act r)⟩
  naturality _ _ f := hom_ext (η.naturality f.hom)

end Map

end RObj
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
