module

public import OAI.NumberTheory.Langlands.FRep.ScalarBasic
public import OAI.RepresentationTheory.Langlands.LinearBC.Linear
import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# Operations on representations and scalar extension
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open RepresentationTheory.Langlands

open scoped TensorProduct

variable {k l m : Type} {G : Type*} [Field k] [Field l] [Field m] [Group G]
  (X Y : FRep k G)

section Algebra

variable (l) [Algebra k l]

/-- Distribute scalar extension over binary sum. -/
def baseChangeProdEquiv : ((X.prod Y).baseChange l).Equiv
    ((X.baseChange l).prod (Y.baseChange l)) :=
  .mk (TensorProduct.prodRight k l l X Y)
    (fun g => LinearBC.prod_natural l (X.ρ g) (Y.ρ g))

/-- Distribute scalar extension over finite sum. -/
def baseChangePiEquiv {ι : Type} [Finite ι] (X : ι → FRep k G) :
    ((pi X).baseChange l).Equiv (pi fun i => (X i).baseChange l) :=
  .mk (LinearBC.piEquiv k l (fun i => (X i).V))
    (fun g => LinearBC.pi_natural l (fun i => (X i).ρ g))

/-- Distribute scalar extension over tensor product. -/
def baseChangeTensorEquiv : ((X.tensor Y).baseChange l).Equiv
    ((X.baseChange l).tensor (Y.baseChange l)) :=
  .mk (TensorProduct.AlgebraTensorModule.distribBaseChange k l X Y)
    (fun g => LinearBC.tensor_natural l (X.ρ g) (Y.ρ g))

/-- Distribute scalar extension over duality. -/
def baseChangeDualEquiv :
    (X.dual.baseChange l).Equiv (X.baseChange l).dual :=
  .mk (LinearBC.dualEquiv k l X)
    (fun g => LinearBC.dual_natural l (X.ρ g⁻¹))

/-- Distribute scalar extension over internal Hom. -/
def baseChangeLinHomEquiv : ((X.linHom Y).baseChange l).Equiv
    ((X.baseChange l).linHom (Y.baseChange l)) :=
  .mk (LinearBC.homEquiv k l X Y) fun g => by
    apply (TensorProduct.isBaseChange ..).algHom_ext
    intro x
    change X →ₗ[k] Y at x
    change LinearBC.homEquiv k l X Y
      (1 ⊗ₜ[k] (Y.ρ g ∘ₗ x ∘ₗ X.ρ g⁻¹)) =
        (Y.ρ g).baseChange l ∘ₗ LinearBC.homEquiv k l X Y (1 ⊗ₜ[k] x) ∘ₗ
          (X.ρ g⁻¹).baseChange l
    rw [LinearBC.homEquiv_tmul, LinearBC.homEquiv_tmul, one_smul, one_smul,
      LinearMap.baseChange_comp, LinearMap.baseChange_comp]

theorem baseChange_comp {H : Type*} [Group H] (f : H →* G) :
    (X.comp f).baseChange l = (X.baseChange l).comp f := rfl

/-- Distribute scalar extension over twisting. -/
def baseChangeTwistEquiv (χ : G →* k) :
    ((X.twist χ).baseChange l).Equiv
    ((X.baseChange l).twist ((algebraMap k l).toMonoidHom.comp χ)) :=
  .mk (LinearEquiv.refl _ _) fun g => by
    change (χ g • X.ρ g).baseChange l = algebraMap k l (χ g) • (X.ρ g).baseChange l
    rw [LinearMap.baseChange_smul, algebraMap_smul]

/-- Line character base change. -/
def baseChangeLineEquiv (χ : G →* k) :
    ((line χ).baseChange l).Equiv (line ((algebraMap k l).toMonoidHom.comp χ)) :=
  .mk (TensorProduct.AlgebraTensorModule.rid k l l) fun g => by
    apply (TensorProduct.isBaseChange ..).algHom_ext
    intro x
    change (χ g * (x : k)) • (1 : l) = algebraMap k l (χ g) * ((x : k) • (1 : l))
    rw [mul_smul, Algebra.smul_def]

theorem baseChange_zero :
    ((0 : FRep k G).baseChange l).Iso 0 :=
  by simp

theorem baseChange_one :
    ((1 : FRep k G).baseChange l).Iso 1 :=
  ⟨.mk (TensorProduct.AlgebraTensorModule.rid k l l) fun g => by
    rw [ρ_baseChange, ρ_one, ρ_one, LinearMap.baseChange_one]
    rfl⟩

theorem baseChange_prod :
    ((X.prod Y).baseChange l).Iso ((X.baseChange l).prod (Y.baseChange l)) :=
  ⟨baseChangeProdEquiv l X Y⟩

theorem baseChange_tensor :
    ((X.tensor Y).baseChange l).Iso ((X.baseChange l).tensor (Y.baseChange l)) :=
  ⟨baseChangeTensorEquiv l X Y⟩

theorem baseChange_dual :
    (X.dual.baseChange l).Iso (X.baseChange l).dual :=
  ⟨baseChangeDualEquiv l X⟩

theorem baseChange_pi {ι : Type} [Finite ι] (X : ι → FRep k G) :
    ((pi X).baseChange l).Iso (pi fun i => (X i).baseChange l) :=
  ⟨baseChangePiEquiv l X⟩

theorem baseChange_copies (n : ℕ) :
    ((X.copies n).baseChange l).Iso ((X.baseChange l).copies n) :=
  baseChange_pi l _

theorem baseChange_linHom :
    ((X.linHom Y).baseChange l).Iso ((X.baseChange l).linHom (Y.baseChange l)) :=
  ⟨baseChangeLinHomEquiv l X Y⟩

theorem baseChange_twist (χ : G →* k) :
    ((X.twist χ).baseChange l).Iso ((X.baseChange l).twist ((algebraMap k l).toMonoidHom.comp χ)) :=
  ⟨baseChangeTwistEquiv l X χ⟩

theorem baseChange_line (χ : G →* k) :
    ((line χ).baseChange l).Iso (line ((algebraMap k l).toMonoidHom.comp χ)) :=
  ⟨baseChangeLineEquiv l χ⟩

end Algebra

variable (σ : k →+* l)

theorem map_comp {H : Type*} [Group H] (f : H →* G) :
    (X.comp f).map σ = (X.map σ).comp f := rfl

theorem map_zero_iso :
    ((0 : FRep k G).map σ).Iso 0 :=
  letI := σ.toAlgebra
  baseChange_zero l

theorem map_one_iso :
    ((1 : FRep k G).map σ).Iso 1 :=
  letI := σ.toAlgebra
  baseChange_one l

theorem map_prod_iso :
    ((X.prod Y).map σ).Iso ((X.map σ).prod (Y.map σ)) :=
  letI := σ.toAlgebra
  baseChange_prod l X Y

theorem map_tensor_iso :
    ((X.tensor Y).map σ).Iso ((X.map σ).tensor (Y.map σ)) :=
  letI := σ.toAlgebra
  baseChange_tensor l X Y

theorem map_dual_iso :
    (X.dual.map σ).Iso (X.map σ).dual :=
  letI := σ.toAlgebra
  baseChange_dual l X

theorem map_pi_iso {ι : Type} [Finite ι] (X : ι → FRep k G) :
    ((pi X).map σ).Iso (pi fun i => (X i).map σ) :=
  letI := σ.toAlgebra
  baseChange_pi l X

theorem map_copies_iso (n : ℕ) :
    ((X.copies n).map σ).Iso ((X.map σ).copies n) :=
  letI := σ.toAlgebra
  baseChange_copies l X n

theorem map_linHom_iso :
    ((X.linHom Y).map σ).Iso ((X.map σ).linHom (Y.map σ)) :=
  letI := σ.toAlgebra
  baseChange_linHom l X Y

theorem map_twist_iso (χ : G →* k) :
    ((X.twist χ).map σ).Iso ((X.map σ).twist (σ.toMonoidHom.comp χ)) :=
  letI := σ.toAlgebra
  baseChange_twist l X χ

theorem map_line_iso (χ : G →* k) :
    ((line χ).map σ).Iso (line (σ.toMonoidHom.comp χ)) :=
  letI := σ.toAlgebra
  baseChange_line l χ

end OAI.NumberTheory.Langlands.FRep
