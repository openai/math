module

public import OAI.NumberTheory.Langlands.FRep.RestrictBasic
public import OAI.NumberTheory.Langlands.FRep.ScalarBasic
public import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# Restriction of scalars: adjunction and duality

Base change is left adjoint to restriction. For finite field extensions we
also have compatibility with duality (with choice of nonzero functional),
and thus obtain Hom dimension formulas in both directions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {k l : Type} {G : Type*} [Field k] [Field l] [Algebra k l]
  [FiniteDimensional k l] [Group G] (X : FRep l G) (Y : FRep k G)

variable (l) in
/-- Unit of base change / restriction adjunction. -/
def baseChangeUnit : Y.Hom ((Y.baseChange l).restrictScalars k) :=
  .mk' _ _ {
    toFun := Y.toBaseChange l
    map_add' := map_add _
    map_smul' := (Y.toBaseChange l).map_smulₛₗ
  } fun g y => (Y.ρ_toBaseChange l g y).symm

variable (l) in
theorem baseChangeUnit_injective :
    Function.Injective (Y.baseChangeUnit l) := Y.injective_toBaseChange l

variable (l) in
theorem embeds_restrictScalars_baseChange : Y.Embeds ((Y.baseChange l).restrictScalars k) :=
  ⟨_, Y.baseChangeUnit_injective l⟩

/-- Fundamental base change / restriction adjunction. -/
def baseChangeAdj :
    ResScalar k l ((Y.baseChange l).Hom X) ≃ₗ[k] Y.Hom (X.restrictScalars k) := by
  let u : ResScalar k l ((Y.baseChange l).Hom X) →ₗ[k] Y.Hom (X.restrictScalars k) := {
    toFun f := (Hom.restrictScalars k f).comp (Y.baseChangeUnit l)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  refine LinearEquiv.ofBijective u ⟨fun f g h => ?_, fun f => ?_⟩
  · exact Hom.ext_baseChange (fun y => DFunLike.congr_fun h y)
  let v : Y →ₛₗ[algebraMap k l] X := {
    toFun := f
    map_add' := map_add f
    map_smul' := map_smul f
  }
  refine ⟨Hom.mk' _ _ ((Y.isBC_toBaseChange l).lift v) (fun g => ?_),
    DFunLike.ext _ _ ((Y.isBC_toBaseChange l).lift_apply v)⟩
  apply DFunLike.congr_fun (show _ ∘ₗ _ = _ ∘ₗ _ from (Y.isBC_toBaseChange l).ext (fun y => ?_))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ρ_toBaseChange,
    IsBC.lift_apply, IsBC.lift_apply]
  exact f.comm g y

theorem baseChangeAdj_apply (f : (Y.baseChange l).Hom X) :
    baseChangeAdj X Y f = (f.restrictScalars k).comp (Y.baseChangeUnit l) := rfl

variable {X Y} in
/-- Inverse adjunction. -/
def Hom.baseChangeLift (f : Y.Hom (X.restrictScalars k)) :
    (Y.baseChange l).Hom X := (baseChangeAdj X Y).symm f

variable {X Y} in
theorem Hom.baseChangeLift_toBaseChange (f : Y.Hom (X.restrictScalars k)) (y : Y) :
    f.baseChangeLift (Y.toBaseChange l y) = X.restrictScalarsEquiv k (f y) :=
  DFunLike.congr_fun ((baseChangeAdj X Y).apply_symm_apply f) y

section

variable (k)

/-- Counit of base change / restriction adjunction. -/
def baseChangeCounit : ((X.restrictScalars k).baseChange l).Hom X :=
  Hom.baseChangeLift (.id _)

theorem baseChangeCounit_toBaseChange (x : X.restrictScalars k) :
    X.baseChangeCounit k ((X.restrictScalars k).toBaseChange l x) = X.restrictScalarsEquiv k x :=
  Hom.baseChangeLift_toBaseChange _ x

theorem baseChangeCounit_surjective : Function.Surjective (X.baseChangeCounit k) :=
  fun x => ⟨_, X.baseChangeCounit_toBaseChange k x⟩

end

theorem homDim_restrictScalars_right :
    Y.homDim (X.restrictScalars k) = Module.finrank k l * (Y.baseChange l).homDim X :=
  letI := ResScalar.moduleOrig k l ((Y.baseChange l).Hom X)
  (baseChangeAdj X Y).finrank_eq.symm.trans (Module.finrank_mul_finrank k l
    (ResScalar k l ((Y.baseChange l).Hom X))).symm

section Dual

variable (t : l →ₗ[k] k)

/-- Map restricted dual to dual restricted, via a functional on the extension. -/
def restrictScalarsDualHom : (X.dual.restrictScalars k).Hom (X.restrictScalars k).dual := by
  let g (f : Module.Dual l X) : Module.Dual k (X.restrictScalars k) := {
    toFun x := t (f x)
    map_add' x y := (congrArg t (map_add f x y)).trans (map_add t ..)
    map_smul' a x := (congrArg t (map_smul f (algebraMap k l a) (show X from x))).trans
      (by rw [algebraMap_smul, map_smul]; rfl)
  }
  exact .mk' _ _ {
    toFun := g
    map_add' f h := LinearMap.ext (fun x => map_add t _ _)
    map_smul' a f := LinearMap.ext fun x => show t (algebraMap k l a • _) = a • t _ from by
      rw [algebraMap_smul, map_smul]
  } fun _ _ => rfl

theorem pair_restrictScalarsDualHom (f : Module.Dual l X) (x : X) :
    (X.restrictScalars k).pair (X.restrictScalarsDualHom t f) x = t (f x) := rfl

variable {t}

theorem restrictScalarsDualHom_bijective (ht : t ≠ 0) :
    Function.Bijective (X.restrictScalarsDualHom t) := by
  refine Hom.bijective_of_injective_of_dim _ ?_ (by simp)
  rw [injective_iff_map_eq_zero]
  intro (f : Module.Dual l X) hf
  by_contra h
  apply ht
  ext a
  obtain ⟨x, rfl⟩ := LinearMap.surjective (show f ≠ 0 from h) a
  rw [← pair_restrictScalarsDualHom, hf]
  rfl

/-- Restricted dual is dual of restricted (via any nonzero functional). -/
def restrictScalarsDualEquiv (ht : t ≠ 0) :
    (X.dual.restrictScalars k).Equiv (X.restrictScalars k).dual :=
  (X.restrictScalarsDualHom t).ofBijective (X.restrictScalarsDualHom_bijective ht)

theorem pair_restrictScalarsDualEquiv (ht : t ≠ 0) (f : Module.Dual l X) (x : X) :
    (X.restrictScalars k).pair (X.restrictScalarsDualEquiv ht f) x = t (f x) := rfl

end Dual

variable (k) in
theorem restrictScalars_dual :
    (X.dual.restrictScalars k).Iso (X.restrictScalars k).dual := by
  obtain ⟨t, ht⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero (α := l))
  exact ⟨X.restrictScalarsDualEquiv (show t ≠ 0 from fun h => zero_ne_one (h ▸ ht))⟩

theorem homDim_restrictScalars_left :
    (X.restrictScalars k).homDim Y = Module.finrank k l * X.homDim (Y.baseChange l) := by
  rw [← homDim_dual, ← (Iso.refl _).homDim (X.restrictScalars_dual k),
    homDim_restrictScalars_right, (Y.baseChange_dual l).homDim (.refl _), homDim_dual]

end OAI.NumberTheory.Langlands.FRep
