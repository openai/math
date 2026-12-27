module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.CoreRaw

/-! # Powers and tests

Test syntax for the maximal height theorem and interpolation constructions (cf. H2).
A test is built up from scalar shifts of the zero state by direct sum, tensor,
and the rig symmetries. It has an interpretation in every raw geometry.
No charge for tests.

We also package literal tensor powers of objects, states, and tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
namespace BSD.H2

variable {G H : Rig} {A B C : G} {X : Raw G}

abbrev tPow (A : G) (n : ℕ) : G := Nat.rec (𝟙_ G) (fun _ Q => Q ⊗ A) n

def tenPow (x : X.pt A) : (n : ℕ) → X.pt (tPow A n)
  | 0 => 0
  | n+1 => tenPow x n ⊗ₛ x

theorem tPow_zero (A : G) : tPow A 0 = 𝟙_ G := rfl
theorem tPow_succ (A : G) (n : ℕ) : tPow A (n+1) = tPow A n ⊗ A := rfl

theorem tenPow_zero (x : X.pt A) : tenPow x 0 = (0 : X.pt (𝟙_ G)) := rfl
theorem tenPow_succ (x : X.pt A) (n : ℕ) : tenPow x (n+1) = tenPow x n ⊗ₛ x := rfl

theorem tenPow_zero_state (X : Raw G) (A : G) (n : ℕ) :
    tenPow (0 : X.pt A) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tenPow_succ, ih, Raw.ten_zero_zero]

@[simp] theorem vol_tenPow (x : X.pt A) (n : ℕ) :
    vol (tenPow x n) = n * vol x := by
  induction n with
  | zero => rw [tenPow_zero, vol_zero, Nat.cast_zero, zero_mul]
  | succ n ih => rw [tenPow_succ, Raw.vol_ten, ih, Nat.cast_succ, add_mul, one_mul]

theorem dist_tenPow_le (x y : X.pt A) (n : ℕ) :
    dist (tenPow x n) (tenPow y n) ≤ n * dist x y := by
  induction n with
  | zero => rw [tenPow_zero, tenPow_zero, dist_self, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [tenPow_succ, tenPow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (Device.dist_ten_le ..).trans (add_le_add_left ih _)

theorem tenPow_shift (t : ℝ) (x : X.pt A) (n : ℕ) :
    tenPow (shift t x) n = shift (n * t) (tenPow x n) := by
  induction n with
  | zero => simp only [tenPow_zero, Nat.cast_zero, zero_mul, shift_zero]
  | succ n ih =>
    rw [tenPow_succ, tenPow_succ, Nat.cast_succ, ih, Raw.shift_ten,
      Raw.ten_shift, add_mul, one_mul, shift_shift]

def tPowMap (e : A ≅ B) : (n : ℕ) → (tPow A n ≅ tPow B n)
  | 0 => .refl _
  | n+1 => tPowMap e n ⊗ᵢ e

theorem act_tPowMap (e : A ≅ B) (x : X.pt A) (n : ℕ) :
    tPowMap e n ◃ tenPow x n = tenPow (e ◃ x) n := by
  induction n with
  | zero => exact X.act_zero _
  | succ n ih => rw [tenPow_succ, tPowMap, Device.act_tensor, ih, tenPow_succ]

def tPowMul (A B : G) : (n : ℕ) → (tPow (A ⊗ B) n ≅ tPow A n ⊗ tPow B n)
  | 0 => (λ_ (𝟙_ G)).symm
  | n+1 => (tPowMul A B n ▷ᵢ (A ⊗ B)) ≪≫ shuffle4 ..

theorem act_tPowMul (x : X.pt A) (y : X.pt B) (n : ℕ) :
    tPowMul A B n ◃ tenPow (x ⊗ₛ y) n = tenPow x n ⊗ₛ tenPow y n := by
  induction n with
  | zero => rw [tenPow_zero, tenPow_zero, tenPow_zero, Raw.ten_zero_zero, Raw.act_zero]
  | succ n ih =>
    rw [tenPow_succ, tenPow_succ, tenPow_succ, tPowMul, Device.act_trans,
      Device.act_whiskerRight, ih, Device.act_shuffle4]

def tPowAdd (A : G) (m : ℕ) : (n : ℕ) → (tPow A (m+n) ≅ tPow A m ⊗ tPow A n)
  | 0 => (ρ_ _).symm
  | n+1 => (tPowAdd A m n ▷ᵢ A) ≪≫ α_ _ _ _

theorem act_tPowAdd (x : X.pt A) (m n : ℕ) :
    tPowAdd A m n ◃ tenPow x (m+n) = tenPow x m ⊗ₛ tenPow x n := by
  induction n with
  | zero => exact Raw.act_rightUnitor_symm ..
  | succ n ih =>
    rw [show tenPow x (m+n.succ) = _ from tenPow_succ x (m+n),
      tenPow_succ, tPowAdd, Device.act_trans, Device.act_whiskerRight, ih, Device.act_assoc]

open Functor.Monoidal

def tPowPres (F : G ⥤ H) [F.Monoidal] (A : G) :
    (n : ℕ) → (tPow (F.obj A) n ≅ F.obj (tPow A n))
  | 0 => εIso F
  | n+1 => (tPowPres F A n ▷ᵢ F.obj A) ≪≫ μIso F _ _

theorem act_tPowPres {Y : Raw H} (F : G ⥤ H) [F.Monoidal]
    (f : ∀ {A}, X.pt A → Y.pt (F.obj A))
    (zero : f (0 : X.pt (𝟙_ G)) = 0)
    (ten : ∀ {A B} (x : X.pt A) (y : X.pt B),
      f (x ⊗ₛ y) = μIso F _ _ ◃ (f x ⊗ₛ f y))
    (x : X.pt A) (n : ℕ) :
    tPowPres F A n ◃ tenPow (f x) n = f (tenPow x n) := by
  induction n with
  | zero => rw [tenPow_zero, tenPow_zero, zero, Raw.act_zero]
  | succ n ih =>
    rw [tenPow_succ, tenPow_succ, tPowPres, ten, Device.act_trans, Device.act_whiskerRight, ih]

theorem map_tenPow {Y : Raw G} (f : ∀ {A}, X.pt A → Y.pt A)
    (zero : f (0 : X.pt (𝟙_ G)) = 0)
    (ten : ∀ {A B} (x : X.pt A) (y : X.pt B), f (x ⊗ₛ y) = f x ⊗ₛ f y)
    (x : X.pt A) (n : ℕ) :
    f (tenPow x n) = tenPow (f x) n := by
  induction n with
  | zero => exact zero
  | succ n ih => rw [tenPow_succ, tenPow_succ, ten, ih]

/-- Test on the array A. -/
inductive Test {G : Rig} : G → Type
  | zero (A : G) : Test A
  | shift {A : G} (r : ℝ) (x : Test A) : Test A
  | act {A B : G} (e : A ≅ B) (x : Test A) : Test B
  | blk {A B C : G} (s : SumFrame A B C) (x : Test A) (y : Test B) : Test C
  | ten {A B : G} (x : Test A) (y : Test B) : Test (A ⊗ B)

namespace Test

def eval (X : Raw G) : {A : G} → Test A → X.pt A
  | _, .zero .. => 0
  | _, .shift r x => H2.shift r (x.eval X)
  | _, .act e x => e ◃ x.eval X
  | _, .blk s x y => s⟬x.eval X, y.eval X⟭
  | _, .ten x y => x.eval X ⊗ₛ y.eval X

@[simp] theorem eval_zero (X : Raw G) (A : G) : eval X (.zero A) = 0 := rfl
@[simp] theorem eval_shift (X : Raw G) (r : ℝ) (x : Test A) :
    eval X (.shift r x) = H2.shift r (x.eval X) := rfl
@[simp] theorem eval_act (X : Raw G) (e : A ≅ B) (x : Test A) :
    eval X (.act e x) = e ◃ x.eval X := rfl
@[simp] theorem eval_blk (X : Raw G) (s : SumFrame A B C) (x y) :
    eval X (.blk s x y) = s⟬x.eval X, y.eval X⟭ := rfl
@[simp] theorem eval_ten (X : Raw G) (x : Test A) (y : Test B) :
    eval X (.ten x y) = x.eval X ⊗ₛ y.eval X := rfl

def pow (x : Test A) : (n : ℕ) → Test (tPow A n)
  | 0 => .zero _
  | n+1 => .ten (pow x n) x

@[simp] theorem eval_pow (X : Raw G) (x : Test A) (n : ℕ) :
    eval X (x.pow n) = tenPow (x.eval X) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow, eval_ten, ih, tenPow_succ]

def rescale (t : ℝ) : {A : G} → Test A → Test A
  | _, .zero .. => .zero _
  | _, .shift r x => .shift (t * r) (x.rescale t)
  | _, .act e x => .act e (x.rescale t)
  | _, .blk s x y => .blk s (x.rescale t) (y.rescale t)
  | _, .ten x y => .ten (x.rescale t) (y.rescale t)

@[simp] theorem rescale_one (x : Test A) : x.rescale 1 = x := by
  induction x <;> simp [rescale, *]

@[simp] theorem rescale_rescale (s t : ℝ) (x : Test A) :
    (x.rescale t).rescale s = x.rescale (s*t) := by
  induction x <;> simp only [rescale, *, mul_assoc]

def map (F : G ⥤ H) [F.Monoidal] [F.Additive] :
    {A : G} → Test A → Test (F.obj A)
  | _, .zero .. => .zero _
  | _, .shift r x => .shift r (x.map F)
  | _, .act e x => .act (F.mapIso e) (x.map F)
  | _, .blk s x y => .blk (s.image F) (x.map F) (y.map F)
  | _, .ten x y => .act (μIso F _ _) (.ten (x.map F) (y.map F))

theorem naturality {Y : Raw H} (F : G ⥤ H) [F.Monoidal] [F.Additive] (t : ℝ)
    (f : ∀ {A}, X.pt A → Y.pt (F.obj A))
    (z : ∀ A, f (0 : X.pt A) = 0)
    (sh : ∀ {A} (r : ℝ) (x : X.pt A), f (H2.shift r x) = H2.shift (t*r) (f x))
    (ac : ∀ {A B} (e : A ≅ B) x, f (e ◃ x) = F.mapIso e ◃ f x)
    (bl : ∀ {A B C} (s : SumFrame A B C) x y, f s⟬x,y⟭ = (s.image F)⟬f x, f y⟭)
    (te : ∀ {A B} (x : X.pt A) (y : X.pt B),
      f (x ⊗ₛ y) = μIso F _ _ ◃ (f x ⊗ₛ f y))
    (x : Test A) :
    f (x.eval X) = ((x.rescale t).map F).eval Y := by
  induction x <;> simp [*, rescale, map]

theorem naturality_id {Y : Raw G} (t : ℝ)
    (f : ∀ {A}, X.pt A → Y.pt A)
    (z : ∀ A, f (0 : X.pt A) = 0)
    (sh : ∀ {A} (r : ℝ) (x : X.pt A), f (H2.shift r x) = H2.shift (t*r) (f x))
    (ac : ∀ {A B} (e : A ≅ B) x, f (e ◃ x) = e ◃ f x)
    (bl : ∀ {A B C} (s : SumFrame A B C) x y, f s⟬x,y⟭ = s⟬f x, f y⟭)
    (te : ∀ {A B} (x : X.pt A) (y : X.pt B), f (x ⊗ₛ y) = f x ⊗ₛ f y)
    (x : Test A) :
    f (x.eval X) = (x.rescale t).eval Y := by
  induction x <;> simp [*, rescale]

end Test

/-! ## Orbits

Quotient states by rig symmetries. This gives the commutative monoid
needed in the maximal height construction and its analysis.
-/
namespace Raw

def isoSetoid (X : Raw G) : Setoid (Σ A, X.pt A) where
  r x y := ∃ e : x.1 ≅ y.1, e ◃ x.2 = y.2
  iseqv := {
    refl _ := ⟨.refl _, Device.act_refl ..⟩
    symm := fun ⟨e,h⟩ => ⟨e.symm, by rw [← h, Device.symm_act_act]⟩
    trans := fun ⟨e,h⟩ ⟨f,k⟩ => ⟨e ≪≫ f, by rw [Device.act_trans, h, k]⟩ }

def Orbit (X : Raw G) := Quotient X.isoSetoid

def orb (X : Raw G) (x : X.pt A) : X.Orbit := Quotient.mk _ ⟨A, x⟩

theorem orb_eq {x : X.pt A} {y : X.pt B} :
    X.orb x = X.orb y ↔ ∃ e : A ≅ B, e ◃ x = y :=
  Quotient.eq

@[simp] theorem orb_act (e : A ≅ B) (x : X.pt A) :
    X.orb (e ◃ x) = X.orb x := (orb_eq.mpr ⟨e, rfl⟩).symm

@[elab_as_elim] theorem Orbit.induction {motive : X.Orbit → Prop}
    (h : ∀ A (x : X.pt A), motive (X.orb x)) (t : X.Orbit) : motive t :=
  Quotient.inductionOn t (fun _ => h ..)

universe u

def Orbit.lift {α : Sort u} (f : ∀ {A}, X.pt A → α)
    (h : ∀ {A B} (e : A ≅ B) (x : X.pt A), f (e ◃ x) = f x) : X.Orbit → α :=
  Quotient.lift (fun x => f x.2) (fun _ _ ⟨e,k⟩ => by rw [← k, h])

@[simp] theorem Orbit.lift_orb {α : Sort u} (f : ∀ {A}, X.pt A → α) (h)
    (x : X.pt A) : lift f h (X.orb x) = f x := rfl

instance : Mul X.Orbit where
  mul := Quotient.lift₂ (fun a b => X.orb (a.2 ⊗ₛ b.2))
    (fun _ _ _ _ ⟨e,h⟩ ⟨f,k⟩ => orb_eq.mpr ⟨e ⊗ᵢ f, by rw [Device.act_tensor, h, k]⟩)

instance : One X.Orbit := ⟨X.orb (0 : X.pt (𝟙_ G))⟩

@[simp] theorem orb_ten (x : X.pt A) (y : X.pt B) :
    X.orb (x ⊗ₛ y) = X.orb x * X.orb y := rfl

@[simp] theorem orb_unit (X : Raw G) : X.orb (0 : X.pt (𝟙_ G)) = 1 := rfl

instance : CommMonoid X.Orbit where
  one_mul := by
    refine Orbit.induction fun A x => ?_
    exact orb_eq.mpr ⟨λ_ A, act_leftUnitor x⟩
  mul_one := by
    refine Orbit.induction fun A x => ?_
    exact orb_eq.mpr ⟨ρ_ A, act_rightUnitor x⟩
  mul_comm := by
    refine Orbit.induction fun A x => Orbit.induction fun B y => ?_
    exact orb_eq.mpr ⟨β_ A B, X.act_braid x y⟩
  mul_assoc := by
    refine Orbit.induction fun A x => Orbit.induction fun B y => Orbit.induction fun C z => ?_
    exact orb_eq.mpr ⟨α_ A B C, X.act_assoc x y z⟩

@[simp] theorem orb_tenPow (x : X.pt A) (n : ℕ) :
    X.orb (tenPow x n) = X.orb x ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, tenPow_succ, orb_ten, ih]

theorem orb_blk_congr {A' B' C' : G} {x : X.pt A} {y : X.pt B}
    {x' : X.pt A'} {y' : X.pt B'}
    (s : SumFrame A B C) (s' : SumFrame A' B' C')
    (hx : X.orb x = X.orb x') (hy : X.orb y = X.orb y') :
    X.orb s⟬x,y⟭ = X.orb s'⟬x',y'⟭ := by
  obtain ⟨e, he⟩ := orb_eq.mp hx
  obtain ⟨f, hf⟩ := orb_eq.mp hy
  exact orb_eq.mpr ⟨s.mapIso s' e f, by rw [act_mapIso_blk, he, hf]⟩

end Raw
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
