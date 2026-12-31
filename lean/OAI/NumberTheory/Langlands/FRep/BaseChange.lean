module

public import OAI.NumberTheory.Langlands.FRep.Cocycles
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Algebra
import OAI.NumberTheory.Langlands.FRep.Z1.Continuous

/-!
# Coefficient extension in degree one
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

section
variable {E L V W : Type} [Field E] [Field L] [Algebra E L]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module L W]

/-- Extend a semilinear map. -/
def extendLinear (f : V →ₛₗ[algebraMap E L] W) : L ⊗[E] V →ₗ[L] W :=
  letI := Module.compHom W (algebraMap E L)
  haveI : IsScalarTower E L W := ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let g : V →ₗ[E] W := ⟨f.toAddMonoidHom, f.map_smul'⟩
  g.liftBaseChange L

@[simp] lemma extendLinear_tmul (f : V →ₛₗ[algebraMap E L] W) (a : L) (v : V) :
    extendLinear f (a ⊗ₜ[E] v) = a • f v := rfl
end

variable {E : Type} [NontriviallyNormedField E]
    (L : Type) [NormedField L] [NormedAlgebra E L]
    {G : Type} [Group G] [TopologicalSpace G]
    (X : FRep E G)

def extendZ1 : X.Z1 →ₛₗ[algebraMap E L] (X.baseChange L).Z1 where
  toFun c := .mk (fun g => (1 : L) ⊗ₜ[E] c g)
    (fun g h => by rw [c.map_mul, TensorProduct.tmul_add]; rfl)
    (fun f => by
      let i := TensorProduct.mk E L X 1
      refine c.continuous_additive (f.toAddMonoidHom.comp i.toAddMonoidHom) fun x => ?_
      change Continuous (fun a => f (i (a • x)))
      refine ((continuous_algebraMap E L).smul (continuous_const (y := f (i x)))).congr fun a => ?_
      change algebraMap E L a • f (i x) = f (i (a • x))
      rw [map_smul i, ← map_smul f]
      exact congrArg f (IsScalarTower.algebraMap_smul L a (i x)))
  map_add' c d := Z1.ext _ _ fun g => TensorProduct.tmul_add _ _ _
  map_smul' a c := Z1.ext _ _ fun g => by
    change (1 : L) ⊗ₜ[E] (a • c g) = algebraMap E L a • ((1 : L) ⊗ₜ[E] c g)
    rw [TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul]

@[simp] lemma extendZ1_apply (c : X.Z1) (g) :
    X.extendZ1 L c g = (1 : L) ⊗ₜ[E] c g := rfl

def extendH1 : X.H1 →ₛₗ[algebraMap E L] (X.baseChange L).H1 :=
  X.boundaries.liftQ ((X.baseChange L).mkH1.comp (X.extendZ1 L)) (by
    rintro c ⟨x,hx⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mkH1_eq_zero]
    exact ⟨(1 : L) ⊗ₜ[E] x, fun g => by rw [extendZ1_apply, hx, TensorProduct.tmul_sub]; rfl⟩)

@[simp] lemma extendH1_mkH1 (c : X.Z1) :
    X.extendH1 L (X.mkH1 c) = (X.baseChange L).mkH1 (X.extendZ1 L c) := rfl

def baseChangeH1 : L ⊗[E] X.H1 →ₗ[L] (X.baseChange L).H1 :=
  extendLinear (X.extendH1 L)

@[simp] lemma baseChangeH1_tmul (a : L) (c : X.H1) :
    X.baseChangeH1 L (a ⊗ₜ[E] c) = a • X.extendH1 L c := rfl

end OAI.NumberTheory.Langlands.FRep
