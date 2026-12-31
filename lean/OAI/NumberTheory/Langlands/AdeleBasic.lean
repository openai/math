module

public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.RestrictedProduct.Single
public import OAI.NumberTheory.Langlands.UnitsTopology
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Adeles, ideles and idele classes

We take a restricted product indexed by **all** places. The idele group is the
unit group with its usual units topology.
-/

@[expose] public section

open Filter Set Topology
open scoped RestrictedProduct

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Field K] [NumberField K]

/-- Adele ring of a number field. -/
abbrev Adele := Πʳ v : Place K, [v.Comp, v.ring]

/-- Idele group of a number field. -/
abbrev Idele := (Adele K)ˣ

instance : Fact (∀ v : Place K, IsOpen (v.ring : Set v.Comp)) := ⟨Place.isOpen_ring⟩

instance : WeaklyLocallyCompactSpace (Adele K) :=
  RestrictedProduct.weaklyLocallyCompactSpace_of_cofinite
    Place.isOpen_ring Place.eventually_isCompact_ring

namespace Adele

/-- Diagonal. -/
def diag : K →+* Adele K where
  toFun x := ⟨fun v => algebraMap K v.Comp x, Place.eventually_algebraMap_mem_ring x⟩
  map_zero' := DFunLike.ext _ _ fun v => map_zero (algebraMap K v.Comp)
  map_one' := DFunLike.ext _ _ fun v => map_one (algebraMap K v.Comp)
  map_add' x y := DFunLike.ext _ _ fun v => map_add (algebraMap K v.Comp) x y
  map_mul' x y := DFunLike.ext _ _ fun v => map_mul (algebraMap K v.Comp) x y

instance instAlgebra : Algebra K (Adele K) := (diag K).toAlgebra

@[simp] theorem algebraMap_apply (x : K) (v : Place K) :
    algebraMap K (Adele K) x v = algebraMap K v.Comp x := rfl

instance : Nontrivial (Adele K) :=
  ⟨⟨0, 1, fun h => zero_ne_one (α := (Classical.ofNonempty : Place K).Comp)
    (DFunLike.congr_fun h Classical.ofNonempty)⟩⟩

variable {K}

/-- Projection. -/
def eval (v : Place K) : Adele K →ₐ[K] v.Comp where
  __ := RestrictedProduct.evalRingHom _ v
  commutes' _ := rfl

@[simp] theorem eval_apply (x : Adele K) (v : Place K) : eval v x = x v := rfl

@[fun_prop] theorem continuous_eval (v : Place K) : Continuous (eval v) :=
  RestrictedProduct.continuous_eval v

@[simp] theorem smul_apply (a : K) (x : Adele K) (v : Place K) :
    (a • x) v = a • x v :=
  map_smul (eval v) _ _

open Classical

/-- Put `v.Comp` in a single place (additively). -/
def single (v : Place K) : v.Comp →ₜ+ Adele K where
  toFun := RestrictedProduct.single _ v
  map_zero' := RestrictedProduct.single_zero _ _
  map_add' := RestrictedProduct.single_add _ _
  continuous_toFun := RestrictedProduct.continuous_single _ _

@[simp] theorem single_same (v : Place K) (x : v.Comp) : single v x v = x :=
  RestrictedProduct.single_eq_same _ _ _

@[simp] theorem single_of_ne {v w : Place K} (h : w ≠ v) (x : v.Comp) :
    single v x w = 0 :=
  RestrictedProduct.single_eq_of_ne _ _ h

end Adele

/-- Local integral unit subgroup; whole unit group at infinity. -/
abbrev Place.ringUnits {K : Type} [Field K] [NumberField K] (v : Place K) :
    Subgroup v.Compˣ :=
  (Submonoid.ofClass v.ring).units

variable {K} in
theorem Place.isOpen_ringUnits (v : Place K) : IsOpen (v.ringUnits : Set v.Compˣ) :=
  Submonoid.units_isOpen v.isOpen_ring

namespace Idele

/-- Diagonal on units. -/
def principal : Kˣ →* Idele K :=
  Units.map (algebraMap K (Adele K)).toMonoidHom

@[simp] theorem principal_val (x : Kˣ) : (principal K x).val = algebraMap K _ x := rfl

theorem principal_apply (x : Kˣ) (v : Place K) :
    principal K x v = Units.map (algebraMap K v.Comp).toMonoidHom x := rfl

@[simp] theorem principal_apply_val (x : Kˣ) (v : Place K) :
    (principal K x v).val = algebraMap K _ x := rfl

theorem principal_injective : Function.Injective (principal K) :=
  fun _ _ h => Units.ext ((algebraMap K (Adele K)).injective (congrArg Units.val h))

/-- Idele group as restricted product. -/
def equiv : Idele K ≃ₜ* Πʳ v : Place K, [v.Compˣ, v.ringUnits] :=
  RestrictedProduct.unitsHomeo Place.isOpen_ring

variable {K}

@[simp] theorem equiv_apply (x : Idele K) (v : Place K) : equiv K x v = x v := rfl
@[simp] theorem equiv_symm_apply (x : Πʳ v : Place K, [v.Compˣ, v.ringUnits]) (v : Place K) :
    (equiv K).symm x v = x v := rfl

theorem eventually (x : Idele K) : ∀ᶠ v in cofinite, x v ∈ v.ringUnits :=
  (equiv K x).eventually

/-- Projection. -/
def eval (v : Place K) : Idele K →ₜ* v.Compˣ where
  toFun x := x v
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := RestrictedProduct.continuous_units_eval v

@[simp] theorem eval_apply (x : Idele K) (v : Place K) : eval v x = x v := rfl

open Classical

/-- Put local units in a single place. -/
def single (v : Place K) : v.Compˣ →ₜ* Idele K where
  toFun := (equiv K).symm ∘
    RestrictedProduct.mulSingle (G := fun w : Place K => w.Compˣ) Place.ringUnits v
  map_one' := by simp
  map_mul' _ _ := by simp [RestrictedProduct.mulSingle_mul]
  continuous_toFun := (equiv K).symm.continuous.comp
    (RestrictedProduct.continuous_mulSingle (R := fun w : Place K => w.Compˣ) Place.ringUnits v)

@[simp] theorem single_same (v : Place K) (x : v.Compˣ) : single v x v = x :=
  RestrictedProduct.mulSingle_eq_same (G := fun w : Place K => w.Compˣ) Place.ringUnits v x

@[simp] theorem single_of_ne {v w : Place K} (h : w ≠ v) (x : v.Compˣ) :
    single v x w = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne (G := fun w : Place K => w.Compˣ) Place.ringUnits x h

end Idele

/-- Idele class group. -/
def IdeleClass := Idele K ⧸ (Idele.principal K).range
deriving CommGroup, TopologicalSpace, IsTopologicalGroup

namespace IdeleClass

/-- Quotient map. -/
def mk : Idele K →ₜ* IdeleClass K where
  __ := QuotientGroup.mk' _
  continuous_toFun := QuotientGroup.continuous_mk

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk K) :=
  QuotientGroup.isOpenQuotientMap_mk

theorem mk_surjective : Function.Surjective (mk K) :=
  (isOpenQuotientMap_mk K).surjective

variable {K}

theorem mk_eq_one (x : Idele K) : mk K x = 1 ↔ x ∈ (Idele.principal K).range :=
  QuotientGroup.eq_one_iff _

@[simp] theorem mk_principal (x : Kˣ) : mk K (Idele.principal K x) = 1 :=
  (mk_eq_one _).mpr ⟨_, rfl⟩

@[elab_as_elim]
theorem induction_on {p : IdeleClass K → Prop} (x : IdeleClass K) (h : ∀ y, p (mk K y)) :
    p x := (mk_surjective K).forall.mpr h x

variable {M : Type*} [Monoid M] [TopologicalSpace M]

/-- Descend a continuous homomorphism out of the idele group. -/
def lift (f : Idele K →ₜ* M) (h : ∀ x, f (Idele.principal K x) = 1) :
    IdeleClass K →ₜ* M where
  __ := QuotientGroup.lift _ f.toMonoidHom (by rintro _ ⟨x, rfl⟩; exact h x)
  continuous_toFun := (isOpenQuotientMap_mk K).isQuotientMap.continuous_iff.mpr f.continuous

@[simp] theorem lift_mk (f : Idele K →ₜ* M) (h : ∀ x, f (Idele.principal K x) = 1)
    (x : Idele K) : lift f h (mk K x) = f x := rfl

/-- Put local units in a single place. -/
def single (v : Place K) : v.Compˣ →ₜ* IdeleClass K :=
  (mk K).comp (Idele.single v)

@[simp] theorem mk_single (v : Place K) (x : v.Compˣ) :
    mk K (Idele.single v x) = single v x := rfl

@[simp] theorem lift_single (f : Idele K →ₜ* M) (h : ∀ x, f (Idele.principal K x) = 1)
    (v : Place K) (x : v.Compˣ) : lift f h (single v x) = f (Idele.single v x) := rfl

end IdeleClass

end OAI.NumberTheory.Langlands
