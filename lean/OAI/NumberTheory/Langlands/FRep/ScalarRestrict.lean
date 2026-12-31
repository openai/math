module

public import OAI.NumberTheory.Langlands.ScalarRestrict
public import OAI.NumberTheory.Langlands.FRep.Cocycles
public import Mathlib.Analysis.Normed.Module.Basic
import OAI.NumberTheory.Langlands.FRep.Z1.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Restricting scalars in first cohomology
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable (k : Type) {E G : Type} [NontriviallyNormedField k] [CompleteSpace k]
    [NormedField E] [NormedAlgebra k E] [FiniteDimensional k E]
    [Group G] [TopologicalSpace G]
    (X : FRep E G)

/-- Cocycles are unchanged on restricting scalars. -/
def scalarRestrictZ1 : (X.restrictScalars k).Z1 ≃ₗ[k] ResScalar k E X.Z1 where
  toFun c := Z1.mk (X := X) (fun g => c g) c.map_mul fun f => by
    refine c.continuous_additive f.toAddMonoidHom fun (x : X) => ?_
    change Continuous (fun a => f (algebraMap k E a • x))
    simp_rw [map_smul]
    exact (continuous_algebraMap k E).smul (continuous_const (y := f x))
  invFun (c : X.Z1) := .mk (fun g => c g) c.map_mul fun f => by
    refine c.continuous_additive f.toAddMonoidHom fun x => ?_
    let l : E →ₗ[k] X.restrictScalars k := {
      toFun a := a • x
      map_add' a b := add_smul a b x
      map_smul' r a := by rw [Algebra.smul_def, mul_smul]; rfl
    }
    exact (f ∘ₗ l).continuous_of_finiteDimensional
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The same cocycle, on forgetting scalars (unbundled). -/
def restoreZ1 (c : (X.restrictScalars k).Z1) : X.Z1 := X.scalarRestrictZ1 k c

lemma restoreZ1_apply (c : (X.restrictScalars k).Z1) (g) :
    X.restoreZ1 k c g = c g := rfl

/-- First cohomology is unchanged on restricting scalars. -/
def scalarRestrictH1 :
    (X.restrictScalars k).H1 ≃ₗ[k] ResScalar k E X.H1 := by
  let f : ResScalar k E X.Z1 →ₗ[k] ResScalar k E X.H1 := {
    toFun := X.mkH1
    map_add' := map_add X.mkH1
    map_smul' a := map_smul X.mkH1 (algebraMap k E a)
  }
  let e := H1.lift (f ∘ₗ (X.scalarRestrictZ1 k).toLinearMap)
    (fun c x hx => (mkH1_eq_zero (X.restoreZ1 k c)).mpr ⟨x,hx⟩)
  refine LinearEquiv.ofBijective e ⟨?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro c
    induction c using H1.inductionOn with
    | mk z =>
      change X.mkH1 (X.restoreZ1 k z) = 0 → _
      rw [mkH1_eq_zero, mkH1_eq_zero]
      exact id
  · intro (c : X.H1)
    induction c using H1.inductionOn with
    | mk z => exact ⟨(X.restrictScalars k).mkH1 ((X.scalarRestrictZ1 k).symm z), rfl⟩

/-- `scalarRestrictH1`, with unwrapped codomain. -/
def restoreH1 (c : (X.restrictScalars k).H1) : X.H1 := X.scalarRestrictH1 k c

@[simp] lemma restoreH1_mkH1 (c : (X.restrictScalars k).Z1) :
    X.restoreH1 k ((X.restrictScalars k).mkH1 c) = X.mkH1 (X.restoreZ1 k c) := rfl

end OAI.NumberTheory.Langlands.FRep
