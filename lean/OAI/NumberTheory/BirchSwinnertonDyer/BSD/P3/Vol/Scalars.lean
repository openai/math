module

public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Scalar actions in preadditive categories

Small utility file. The unbundled Hom types here (as opposed to using
`End X`) simplify public APIs throughout our files.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Vol

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  {X Y Z : C}

/-- Scalar multiplication on an object `X`. Equivalent to `R →+* End X`. -/
structure Scalars (R : Type*) [Ring R] (X : C) where
  toFun : R → (X ⟶ X)
  zero' : toFun 0 = 0
  one' : toFun 1 = 𝟙 X
  add' (a b) : toFun (a + b) = toFun a + toFun b
  mul' (a b) : toFun (a * b) = toFun b ≫ toFun a

namespace Scalars

section

variable {R : Type*} [Ring R]

instance : CoeFun (Scalars R X) (fun _ ↦ R → (X ⟶ X)) := ⟨toFun⟩

@[ext] theorem ext {s t : Scalars R X} (h : ∀ a, s a = t a) : s = t := by
  cases s; cases t
  congr; exact funext h

variable (s : Scalars R X)

@[simp] theorem zero : s 0 = 0 := s.zero'
@[simp] theorem one : s 1 = 𝟙 X := s.one'
theorem add (a b : R) : s (a + b) = s a + s b := s.add' ..
theorem mul (a b : R) : s (a * b) = s b ≫ s a := s.mul' ..

def ringHom : R →+* End X where
  toFun a := s a
  map_zero' := s.zero
  map_one' := s.one
  map_add' := s.add
  map_mul' := s.mul

def ofRingHom (f : R →+* End X) : Scalars R X where
  toFun a := f a
  zero' := f.map_zero
  one' := f.map_one
  add' := f.map_add
  mul' := f.map_mul

@[simp] theorem ofRingHom_ringHom : ofRingHom s.ringHom = s := rfl
@[simp] theorem ringHom_ofRingHom (f : R →+* End X) : (ofRingHom f).ringHom = f := rfl

def additive : R →+ (X ⟶ X) where
  toFun := s
  map_zero' := s.zero
  map_add' := s.add

@[simp] theorem neg (a : R) : s (-a) = -s a := map_neg s.additive _
theorem sub (a b : R) : s (a - b) = s a - s b := map_sub s.additive _ _

theorem natCast (n : ℕ) : s (n:R) = n • 𝟙 X := by
  rw [← s.one, ← nsmul_one]
  exact map_nsmul s.additive ..

theorem intCast (n : ℤ) : s (n:R) = n • 𝟙 X := by
  rw [← s.one, ← zsmul_one]
  exact map_zsmul s.additive ..

theorem isIso {r : R} (h : IsUnit r) : IsIso (s r) :=
  (isUnit_iff_isIso _).mp (h.map s.ringHom)

variable {S : Type*} [Ring S]

def restrict (ρ : S →+* R) : Scalars S X := ofRingHom (s.ringHom.comp ρ)

@[simp] theorem restrict_apply (ρ : S →+* R) (x : S) : s.restrict ρ x = s (ρ x) := rfl

def map (F : C ⥤ D) [F.Additive] : Scalars R (F.obj X) where
  toFun x := F.map (s x)
  zero' := by simp
  one' := by simp
  add' x y := by simp [s.add]
  mul' x y := by simp [s.mul]

@[simp] theorem map_apply (F : C ⥤ D) [F.Additive] (x : R) : s.map F x = F.map (s x) := rfl

/-- Intertwining property for a morphism between objects with scalar actions. -/
def Inter (t : Scalars R Y) (f : X ⟶ Y) : Prop := ∀ a, s a ≫ f = f ≫ t a

theorem inter_id : s.Inter s (𝟙 X) := fun _ ↦ by simp
theorem inter_zero (t : Scalars R Y) : s.Inter t 0 := fun _ ↦ by simp

namespace Inter

variable {s} {t : Scalars R Y} {u : Scalars R Z} {f f' : X ⟶ Y} {g : Y ⟶ Z}

@[reassoc]
theorem comm (h : s.Inter t f) (a : R) : s a ≫ f = f ≫ t a := h a

theorem comp (hf : s.Inter t f) (hg : t.Inter u g) : s.Inter u (f ≫ g) := fun _ ↦ by
  rw [hf.comm_assoc, hg.comm, Category.assoc]

theorem add (hf : s.Inter t f) (hf' : s.Inter t f') : s.Inter t (f + f') := fun _ ↦ by
  simp [hf.comm, hf'.comm]

theorem neg (hf : s.Inter t f) : s.Inter t (-f) := fun _ ↦ by simp [hf.comm]

theorem cancel_mono [Mono g] (hg : t.Inter u g) (hfg : s.Inter u (f ≫ g)) :
    s.Inter t f := fun _ ↦ by
  rw [← CategoryTheory.cancel_mono g, Category.assoc, Category.assoc, hg.comm, hfg.comm,
    Category.assoc]

theorem cancel_epi [Epi f] (hf : s.Inter t f) (hfg : s.Inter u (f ≫ g)) :
    t.Inter u g := fun _ ↦ by
  rw [← CategoryTheory.cancel_epi f, ← hf.comm_assoc, hfg.comm, Category.assoc]

theorem inv [IsIso f] (hf : s.Inter t f) : t.Inter s (inv f) :=
  hf.cancel_mono (by simpa using t.inter_id)

theorem map (hf : s.Inter t f) (F : C ⥤ D) [F.Additive] :
    (s.map F).Inter (t.map F) (F.map f) := fun a ↦ by
  rw [map_apply, map_apply, ← F.map_comp, ← F.map_comp, hf.comm]

theorem restrict (hf : s.Inter t f) (ρ : S →+* R) :
    (s.restrict ρ).Inter (t.restrict ρ) f := fun a ↦ hf (ρ a)

end Inter

/-- Construct scalar action checked on jointly monic maps. -/
def ofJointlyMono {ι : Sort*} {Y : ι → C} (t : ∀ i, Scalars R (Y i))
    (p : ∀ i, X ⟶ Y i)
    (hp : ∀ {f g : X ⟶ X}, (∀ i, f ≫ p i = g ≫ p i) → f = g)
    (σ : R → (X ⟶ X)) (hσ : ∀ a i, σ a ≫ p i = p i ≫ t i a) : Scalars R X where
  toFun := σ
  zero' := hp fun i ↦ by simp [hσ]
  one' := hp fun i ↦ by simp [hσ]
  add' a b := hp fun i ↦ by simp [hσ, add]
  mul' a b := hp fun i ↦ by
    rw [Category.assoc, hσ, hσ, ← Category.assoc, hσ, Category.assoc, mul]

def ofMono (p : Y ⟶ X) [Mono p] (σ : R → (Y ⟶ Y)) (hσ : ∀ a, σ a ≫ p = p ≫ s a) :
    Scalars R Y :=
  ofJointlyMono (fun _ : Unit ↦ s) (fun _ ↦ p)
    (fun h ↦ (cancel_mono p).mp (h ())) σ (fun a _ ↦ hσ a)

def ofEpi (p : X ⟶ Y) [Epi p] (σ : R → (Y ⟶ Y)) (hσ : ∀ a, s a ≫ p = p ≫ σ a) :
    Scalars R Y where
  toFun := σ
  zero' := by rw [← cancel_epi p]; simp [← hσ]
  one' := by rw [← cancel_epi p]; simp [← hσ]
  add' a b := by rw [← cancel_epi p]; simp [← hσ, add]
  mul' a b := by
    rw [← cancel_epi p, ← hσ, mul, Category.assoc, hσ, ← Category.assoc, hσ, Category.assoc]

def transport (e : X ≅ Y) : Scalars R Y :=
  s.ofEpi e.hom (fun a ↦ e.inv ≫ s a ≫ e.hom) (fun a ↦ by simp)

theorem inter_transport (e : X ≅ Y) : s.Inter (s.transport e) e.hom := fun a ↦
  (e.hom_inv_id_assoc (s a ≫ e.hom)).symm

@[instance_reducible]
def rightModule (Y : C) : Module R (Y ⟶ X) where
  smul a f := f ≫ s a
  smul_zero _ := zero_comp
  smul_add _ _ _ := Preadditive.add_comp ..
  one_smul f := show f ≫ s 1 = f by simp
  mul_smul a b f := show f ≫ s (a * b) = (f ≫ s b) ≫ s a by simp [mul]
  add_smul a b f := show f ≫ s (a + b) = _ by rw [add, Preadditive.comp_add]; rfl
  zero_smul f := show f ≫ s 0 = 0 by simp

@[instance_reducible]
def linear (s : ∀ X : C, Scalars R X) (h : ∀ {X Y} (f : X ⟶ Y), (s X).Inter (s Y) f) :
    Linear R C where
  homModule X Y := (s Y).rightModule X
  comp_smul _ _ _ _ _ _ := (Category.assoc ..).symm
  smul_comp X Y Z a f g := show (f ≫ s Y a) ≫ g = (f ≫ g) ≫ s Z a by simp [h g a]

end

theorem inter_self {R : Type*} [CommRing R] (s : Scalars R X) (a : R) : s.Inter s (s a) :=
  fun b ↦ by rw [← mul, ← mul, mul_comm]

end Scalars

section

variable (C) {R S : Type*} [Ring R] [Ring S] [Linear R C]

/-- Restriction of scalars on a linear category. -/
@[instance_reducible]
def restrictLinear (ρ : S →+* R) : Linear S C where
  homModule _ _ := Module.compHom _ ρ
  smul_comp X Y Z a := Linear.smul_comp X Y Z (ρ a)
  comp_smul X Y Z f a := Linear.comp_smul X Y Z f (ρ a)

end
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
