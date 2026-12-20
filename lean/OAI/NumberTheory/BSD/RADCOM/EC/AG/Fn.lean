module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Space
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Raw and regular functions -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace Space

/-- Common ambient ring of raw functions. -/
def Fn (X : Space A) := ∀ ⦃R : LR A⦄, X R → R

variable {X Y Z : Space A} {R : LR A}

instance : CommRing X.Fn := inferInstanceAs (CommRing (∀ R : LR A, X R → R))
instance : Algebra A X.Fn := inferInstanceAs (Algebra A (∀ R : LR A, X R → R))

namespace Fn

variable (f g : X.Fn) (x : X R)

@[ext] lemma ext (h : ∀ {R} (x : X R), f x = g x) : f = g := by funext; exact h _

@[simp] lemma zero_apply : (0 : X.Fn) x = 0 := rfl
@[simp] lemma one_apply : (1 : X.Fn) x = 1 := rfl
@[simp] lemma add_apply : (f + g : X.Fn) x = f x + g x := rfl
@[simp] lemma neg_apply : (-f : X.Fn) x = -f x := rfl
@[simp] lemma sub_apply : (f - g : X.Fn) x = f x - g x := rfl
@[simp] lemma mul_apply : (f * g : X.Fn) x = f x * g x := rfl

def eval (x : X R) : X.Fn →ₐ[A] R where
  toFun g := g x
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma eval_apply : eval x f = f x := rfl

@[simp] lemma smul_apply (a : A) : (a • f : X.Fn) x = a • f x := rfl

@[simp] lemma algebraMap_apply (a : A) :
    (algebraMap A X.Fn a) x = algebraMap A R a := rfl

@[simp] lemma natCast_apply (n : ℕ) : (n : X.Fn) x = n := map_natCast (eval x) n

@[simp] lemma intCast_apply (n : ℤ) : (n : X.Fn) x = n := map_intCast (eval x) n

@[simp] lemma ofNat_apply (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : X.Fn) x = ofNat(n) := natCast_apply x n

@[simp] lemma pow_apply (n : ℕ) :
    (f ^ n : X.Fn) x = f x ^ n := map_pow (eval x) f n

@[simp] lemma sum_apply {ι : Type*} (t : Finset ι) (s : ι → X.Fn) :
    (∑ i ∈ t, s i) x = ∑ i ∈ t, s i x := map_sum (eval x) s t

@[simp] lemma prod_apply {ι : Type*} (t : Finset ι) (s : ι → X.Fn) :
    (∏ i ∈ t, s i) x = ∏ i ∈ t, s i x := map_prod (eval x) s t

lemma isUnit_iff : IsUnit f ↔ ∀ {R} (x : X R), IsUnit (f x) := by
  constructor
  · intro h R x; exact h.map (eval x)
  · intro h
    let g : X.Fn := fun _ x => ↑((h x).unit⁻¹)
    have : f*g=1 := by ext R x; exact (h x).unit.val_inv
    exact ⟨⟨f,g,this,(mul_comm _ _).trans this⟩,rfl⟩

end Fn

def Hom.comap (f : X ⟶ Y) : Y.Fn →ₐ[A] X.Fn where
  toFun s _ x := s (f x)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma Hom.comap_apply (f : X ⟶ Y) (s : Y.Fn) (x : X R) :
    f.comap s x = s (f x) := rfl

def extend (X : Space A) (φ : A →+* B) : X.Fn →+* (X.base φ).Fn where
  toFun s R := @s (R.restrict φ)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma extend_apply (φ : A →+* B) (s : X.Fn) {R} (x : X.base φ R) :
    X.extend φ s x = @s (R.restrict φ) x := rfl

lemma extend_smul (φ : A →+* B) (s : X.Fn) (a : A) :
    X.extend φ (a • s) = φ a • X.extend φ s := rfl

/-- A naturality test for sections on `X`. -/
structure Test (X : Space A) (S : LR A) where
  {ι : Type}
  {R : ι → LR A}
  grid : Grid R S
  x : ∀ i, X (R i)

namespace Test
variable {S : LR A}

def src (t : Test X S) : X.Fn →ₐ[A] S :=
  t.grid.comp (AlgHom.pi fun i => Fn.eval (t.x i))

def tgt (t : Test X S) : X.Fn →ₐ[A] S :=
  Fn.eval (X.map t.grid t.x)

abbrev post (t : Test X S) (f : X ⟶ Y) : Test Y S :=
  ⟨t.grid, fun i => f (t.x i)⟩

lemma src_post (t : Test X S) (f : X ⟶ Y) (s : Y.Fn) :
    (t.post f).src s = t.src (f.comap s) := rfl

lemma tgt_post (t : Test X S) (f : X ⟶ Y) (s : Y.Fn) :
    (t.post f).tgt s = t.tgt (f.comap s) := by
  change s (Y.map t.grid _) = s (f (X.map t.grid _))
  rw [f.natural]

def restrict {φ : A →+* B} {T} (t : Test (X.base φ) T) : Test X (T.restrict φ) :=
  ⟨t.grid.restrict φ, t.x⟩

end Test

/-- Regular functions: pass all tests. -/
def Reg (X : Space A) : Subalgebra A X.Fn where
  carrier := {s | ∀ ⦃S⦄ (t : X.Test S), t.tgt s = t.src s}
  add_mem' h k _ t := by rw [map_add, map_add, h t, k t]
  mul_mem' h k _ t := by rw [map_mul, map_mul, h t, k t]
  algebraMap_mem' a _ t := by rw [AlgHom.commutes, AlgHom.commutes]

lemma mem_Reg_test {s : X.Fn} : s ∈ X.Reg ↔ ∀ ⦃S⦄ (t : X.Test S), t.tgt s = t.src s := Iff.rfl

lemma mem_Reg {s : X.Fn} : s ∈ X.Reg ↔
    ∀ {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S) (x),
      s (X.map g x) = g (fun i => s (x i)) :=
  ⟨fun h _ _ _ g x => h ⟨g,x⟩, fun h _ t => h t.grid t.x⟩

lemma Hom.comap_reg (f : X ⟶ Y) {s : Y.Fn} (h : s ∈ Y.Reg) :
    f.comap s ∈ X.Reg := by
  intro S t
  exact (t.tgt_post f s).symm.trans ((h (t.post f)).trans (t.src_post f s))

lemma extend_reg (φ : A →+* B) {s : X.Fn} (h : s ∈ X.Reg) :
    X.extend φ s ∈ (X.base φ).Reg :=
  fun _ t => h t.restrict

def Hom.reg (f : X ⟶ Y) : Y.Reg →ₐ[A] X.Reg :=
  (f.comap.comp Y.Reg.val).codRestrict _ fun s => f.comap_reg s.2

def extendReg (X : Space A) (φ : A →+* B) : X.Reg →+* (X.base φ).Reg where
  toFun s := ⟨X.extend φ s, extend_reg φ s.2⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma Hom.reg_val (f : X ⟶ Y) (s : Y.Reg) :
    (f.reg s).val = f.comap s := rfl

@[simp] lemma extendReg_val (φ : A →+* B) (s : X.Reg) :
    (X.extendReg φ s).val = X.extend φ s := rfl

end Space

end OAI.NumberTheory.BSD.RADCOM.AG
