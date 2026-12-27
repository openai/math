module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpaqueTransfer.OpaqueTransfer


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

attribute [-simp] End.one_def End.mul_def

namespace Lat

variable {P : Probe.{u}} [P.Saturated] (X : Lat P)

def lambda : Subalgebra ℚ (End X) where
  carrier := { a | a.coeHom.IsTame }
  add_mem' := fun ha hb ↦ Hom.IsTame.add ha hb
  mul_mem' := fun ha hb ↦ Hom.IsTame.comp hb ha
  algebraMap_mem' q := Hom.IsTame.id.smul q

/-- Ring of tame rational endomorphisms. -/
structure Λ where
  val : End X
  property : val.coeHom.IsTame

def equivΛ : X.Λ ≃ X.lambda where
  toFun a := ⟨a.val, a.property⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Ring X.Λ := OpaqueTransfer.ring X.equivΛ
instance : Algebra ℚ X.Λ := OpaqueTransfer.algebra _ X.equivΛ

def lambdaEquiv : X.Λ ≃ₐ[ℚ] X.lambda := OpaqueTransfer.algEquiv _ X.equivΛ

def actAlg : X.Λ →ₐ[ℚ] End X := X.lambda.val.comp X.lambdaEquiv.toAlgHom
def act : X.Λ →+* End X := X.actAlg.toRingHom

@[simp] theorem act_mk (a : End X) (ha) : X.act ⟨a, ha⟩ = a := rfl

theorem mem_lambda (a : End X) : a ∈ X.lambda ↔ a.coeHom.IsTame := Iff.rfl
theorem act_injective : Function.Injective X.act :=
  Subtype.val_injective.comp X.equivΛ.injective

theorem isTame_act (a : X.Λ) : (X.act a).coeHom.IsTame := a.property

@[simp] theorem act_inj {a b : X.Λ} : X.act a = X.act b ↔ a = b :=
  X.act_injective.eq_iff

theorem act_smul (q : ℚ) (a : X.Λ) : X.act (q • a) = q • X.act a := map_smul X.actAlg _ _
theorem act_algebraMap (q : ℚ) : X.act (algebraMap ℚ _ q) = algebraMap ℚ _ q :=
  X.actAlg.commutes _

/-- Constructor from a tame singleton. -/
def mkΛ (f : X ⟶ X) (hf : f.IsTame) : X.Λ := ⟨End.coeEnd f, hf⟩

@[simp] theorem act_mkΛ (f : X ⟶ X) (hf) : X.act (X.mkΛ f hf) = End.coeEnd f := rfl

def integral : Subring X.Λ where
  carrier := { a | (X.act a).coeHom.Integral }
  add_mem' := fun ha hb ↦ by simpa using Hom.Integral.add ha hb
  neg_mem' := fun ha ↦ by simpa using Hom.Integral.neg ha
  mul_mem' := fun ha hb ↦ by simpa using Hom.Integral.comp hb ha
  one_mem' := by simp
  zero_mem' := by simp

/-- Ring of tame integral endomorphisms. -/
structure A where
  val : X.Λ
  property : val ∈ X.integral

def equivA : X.A ≃ X.integral where
  toFun a := ⟨a.val, a.property⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Ring X.A := OpaqueTransfer.ring X.equivA

def integralEquiv : X.A ≃+* X.integral := OpaqueTransfer.ringEquiv X.equivA

theorem mem_integral (a : X.Λ) : a ∈ X.integral ↔ (X.act a).coeHom.Integral := Iff.rfl

def toΛ : X.A →+* X.Λ := X.integral.subtype.comp X.integralEquiv.toRingHom

@[simp] theorem toΛ_mk (a : X.Λ) (ha) : X.toΛ ⟨a, ha⟩ = a := rfl

def actA : X.A →+* End X := X.act.comp X.toΛ

theorem toΛ_injective : Function.Injective X.toΛ :=
  Subtype.val_injective.comp X.equivA.injective

@[simp] theorem toΛ_inj {a b : X.A} : X.toΛ a = X.toΛ b ↔ a = b :=
  X.toΛ_injective.eq_iff

theorem toΛ_range : X.toΛ.range = X.integral := by
  ext a
  exact ⟨by rintro ⟨b, rfl⟩; exact b.property, fun ha ↦ ⟨⟨a, ha⟩, rfl⟩⟩

theorem actA_injective : Function.Injective X.actA :=
  X.act_injective.comp X.toΛ_injective

theorem isTame_actA (a : X.A) : (X.actA a).coeHom.IsTame := X.isTame_act _

theorem integral_actA (a : X.A) : (X.actA a).coeHom.Integral := a.property

@[simp] theorem actA_mk (a : X.Λ) (ha) : X.actA ⟨a, ha⟩ = X.act a := rfl

@[simp] theorem act_toΛ (a : X.A) : X.act (X.toΛ a) = X.actA a := rfl

@[simp] theorem actA_inj {a b : X.A} : X.actA a = X.actA b ↔ a = b :=
  X.actA_injective.eq_iff

def mkA (f : X ⟶ X) (ht : f.IsTame) (hi : f.Integral) : X.A := ⟨X.mkΛ f ht, hi⟩

@[simp] theorem toΛ_mkA (f : X ⟶ X) (ht hi) : X.toΛ (X.mkA f ht hi) = X.mkΛ f ht := rfl
@[simp] theorem actA_mkA (f : X ⟶ X) (ht hi) : X.actA (X.mkA f ht hi) = End.coeEnd f := rfl

/-- Construct an element of A from an integral element of Λ. -/
def ofIntegral (a : X.Λ) (ha : a ∈ X.integral) : X.A := ⟨a, ha⟩

@[simp] theorem toΛ_ofIntegral (a : X.Λ) (ha) : X.toΛ (X.ofIntegral a ha) = a := rfl

@[simp] theorem actA_ofIntegral (a : X.Λ) (ha) : X.actA (X.ofIntegral a ha) = X.act a := rfl

@[simp] theorem toΛ_mem_integral (a : X.A) : X.toΛ a ∈ X.integral := X.integral_actA _

/-- Lift a ring hom into Λ to one into A, given integrality. -/
def liftIntegral {R : Type*} [Ring R] (ρ : R →+* X.Λ) (hi : ∀ r, ρ r ∈ X.integral) :
    R →+* X.A :=
  X.integralEquiv.symm.toRingHom.comp (ρ.codRestrict X.integral hi)

@[simp] theorem toΛ_liftIntegral {R : Type*} [Ring R] (ρ : R →+* X.Λ) (hi) (r : R) :
    X.toΛ (X.liftIntegral ρ hi r) = ρ r := rfl

@[simp] theorem actA_liftIntegral {R : Type*} [Ring R] (ρ : R →+* X.Λ) (hi) (r : R) :
    X.actA (X.liftIntegral ρ hi r) = X.act (ρ r) := rfl

/-! ### Actions at archimedean and discrete components -/

section
omit [P.Saturated]

variable {X} {R : Type*} [Ring R] (ρ : R →+* End X)

/-- Archimedean component of an action on X. -/
def archAct : R →+* End X.arch := ((archFunctor P).mapEndRingHom X).comp ρ

@[simp] theorem archAct_coeHom (r : R) :
    (archAct ρ r).coeHom = (ρ r).coeHom.arch := rfl

theorem archAct_injective (hρ : Function.Injective ρ) : Function.Injective (archAct ρ) :=
  fun _ _ h ↦ hρ (End.coeHom_injective (hom_ext (congrArg End.coeHom h)))

variable (h : ∀ r, (ρ r).coeHom.Integral)

/-- Discrete component of an integral action on X. -/
def discAct (h : ∀ r, (ρ r).coeHom.Integral) : R →+* End X.disc where
  toFun r := End.coeEnd ((ρ r).coeHom.disc (h r))
  map_one' := End.coeHom_injective (Hom.disc_eq _ (by simp))
  map_mul' r s := End.coeHom_injective (Hom.disc_eq _ (by simp))
  map_zero' := End.coeHom_injective (Hom.disc_eq _ (by simp))
  map_add' r s := End.coeHom_injective (Hom.disc_eq _ (by simp))

theorem discAct_coeHom (r : R) : (discAct ρ h r).coeHom = (ρ r).coeHom.disc (h r) := rfl

@[reassoc (attr := simp)]
theorem discAct_incl (r : R) :
    (discAct ρ h r).coeHom ≫ X.incl = X.incl ≫ (ρ r).coeHom.arch.hom :=
  Hom.disc_incl _

end

abbrev actArch : X.Λ →+* End X.arch := archAct X.act
abbrev actArchA : X.A →+* End X.arch := archAct X.actA
abbrev actDisc : X.A →+* End X.disc := discAct X.actA X.integral_actA

theorem actArch_injective : Function.Injective X.actArch :=
  archAct_injective _ X.act_injective

theorem actArchA_injective : Function.Injective X.actArchA :=
  archAct_injective _ X.actA_injective

/-! ### Factoring through the tame rings -/

variable {X} {R : Type*} [Ring R] (ρ : R →+* End X)
variable (ht : ∀ r, (ρ r).coeHom.IsTame) (hi : ∀ r, (ρ r).coeHom.Integral)

def liftΛ (ρ : R →+* End X) (ht : ∀ r, (ρ r).coeHom.IsTame) : R →+* X.Λ :=
  X.lambdaEquiv.symm.toAlgHom.toRingHom.comp (ρ.codRestrict X.lambda ht)

@[simp] theorem act_liftΛ (r : R) : X.act (liftΛ ρ ht r) = ρ r := rfl

def liftA (ρ : R →+* End X) (ht : ∀ r, (ρ r).coeHom.IsTame)
    (hi : ∀ r, (ρ r).coeHom.Integral) : R →+* X.A :=
  X.liftIntegral (liftΛ ρ ht) hi

@[simp] theorem toΛ_liftA (r : R) : X.toΛ (liftA ρ ht hi r) = liftΛ ρ ht r := rfl
@[simp] theorem actA_liftA (r : R) : X.actA (liftA ρ ht hi r) = ρ r := rfl

section

omit [P.Saturated]
variable (σ : R →+* End X.arch) (hr : ∀ r, Rational X X (σ r).coeHom)

/-- Lattice action from archimedean action. -/
def liftArch (hr : ∀ r, Rational X X (σ r).coeHom) : R →+* End X where
  toFun r := End.coeEnd ⟨_, hr r⟩
  map_zero' := End.coeHom_injective (hom_ext (by simp))
  map_add' _ _ := End.coeHom_injective (hom_ext (by simp))
  map_one' := End.coeHom_injective (hom_ext (by simp))
  map_mul' _ _ := End.coeHom_injective (hom_ext (by simp))

@[simp] theorem archAct_liftArch : archAct (liftArch σ hr) = σ := rfl

@[simp] theorem liftArch_arch (r : R) :
    (liftArch σ hr r).coeHom.arch = (σ r).coeHom := rfl

end

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
