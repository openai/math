module
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RingTheory.Finiteness.Cardinality


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

@[expose] section

open Function

variable (n : ℕ) (A : Type*) [AddCommGroup A]

/-- Quotient by multiples of `n`. -/
def Modn :=
  A ⧸ (nsmulAddMonoidHom (α := A) n).range
deriving AddCommGroup

namespace Modn

variable {A}

/-- Quotient map. -/
def mk : A →+ Modn n A := QuotientAddGroup.mk' _

theorem mk_surjective : Surjective (mk (A := A) n) :=
  QuotientAddGroup.mk'_surjective _

theorem mk_eq_zero (x : A) :
    mk n x = 0 ↔ ∃ y, n • y = x := QuotientAddGroup.eq_zero_iff _

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]

/-- Additive lift. -/
def lift (f : A →+ B) (h : ∀ x : A, n • f x = 0) : Modn n A →+ B :=
  QuotientAddGroup.lift _ f <| by
    rintro _ ⟨x, rfl⟩
    change f (n • x) = 0
    rw [map_nsmul]
    exact h _

@[simp] theorem lift_mk (f : A →+ B) (h) (x : A) : lift n f h (mk n x) = f x := rfl

attribute [irreducible] Modn

theorem mk_eq_mk (x y : A) :
    mk n x = mk n y ↔ ∃ z, n • z = x - y := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]

variable {n}

theorem nsmul_eq_zero (x : Modn n A) : n • x = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective n x
  rw [← map_nsmul]
  exact (mk_eq_zero ..).mpr ⟨_, rfl⟩

@[elab_as_elim, induction_eliminator]
theorem induction_on {P : Modn n A → Prop}
    (x) (h : ∀ a, P (mk n a)) : P x :=
  (mk_surjective n).forall.mpr h x

instance : Module (ZMod n) (Modn n A) :=
  AddCommGroup.zmodModule nsmul_eq_zero

variable (n)

/-- Linear lift. -/
def liftₗ [Module (ZMod n) B] (f : A →+ B) : Modn n A →ₗ[ZMod n] B :=
  (lift n f fun x => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]).toZModLinearMap n

@[simp] theorem liftₗ_mk [Module (ZMod n) B] (f : A →+ B) (x : A) :
    liftₗ n f (mk n x) = f x := rfl

/-- Functoriality. -/
def map (f : A →+ B) : Modn n A →ₗ[ZMod n] Modn n B :=
  liftₗ n ((mk n).comp f)

@[simp] theorem map_mk (f : A →+ B) (x : A) :
    map n f (mk n x) = mk n (f x) := rfl

instance [Module.Finite ℤ A] [NeZero n] : Finite (Modn n A) := by
  let f : ℤ →+* ZMod n := Int.castRingHom _
  let F : A →ₛₗ[f] Modn n A :=
    { mk n with
      map_smul' := fun z x => by simp [f, Int.cast_smul_eq_zsmul] }
  have : RingHomSurjective f := ⟨ZMod.ringHom_surjective f⟩
  have := Module.Finite.of_surjective F (mk_surjective n)
  exact Module.finite_of_finite (ZMod n)

end Modn

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
