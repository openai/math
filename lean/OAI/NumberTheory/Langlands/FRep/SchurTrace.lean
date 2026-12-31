module

public import OAI.NumberTheory.Langlands.FRep.Schur
import Mathlib.RepresentationTheory.Maschke

/-!
## Character of a Schur operation : reduction to tensor permutations

Work in characteristic zero. Appeal to semisimplicity of the symmetric-group algebra
over ℚ to choose a rational idempotent generating the same right ideal as the Schur
operator. On tensor space it is a projector onto the Schur image, reducing the
character computation to the traces of tensor permutations composed with tensor powers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open scoped MonoidAlgebra
open _root_.Equiv (Perm)

namespace SchurTrace

open Submodule in
private theorem reg {R : Type*} [Ring R] [IsSemisimpleModule R R] (a : R) :
    ∃ b, a * b * a = a := by
  obtain ⟨U, hU⟩ := exists_isCompl (R ∙ a)
  let p := projection _ _ hU
  have hp : p 1 ∈ R ∙ a := projection_apply_mem ..
  obtain ⟨b, hb⟩ := mem_span_singleton.mp hp
  refine ⟨b, ?_⟩
  rw [mul_assoc]
  change a • b • a = a
  rw [hb, ← map_smul, smul_eq_mul, mul_one]
  exact projection_apply_left hU ⟨a, mem_span_singleton_self a⟩

variable {n : ℕ} (s : Perm (Fin n) → ℤ)

def element : ℚ[Perm (Fin n)] := ∑ σ, s σ • MonoidAlgebra.of _ _ σ

theorem exists_reg : ∃ b, element s * b * element s = element s := reg _

def projector := element s * (exists_reg s).choose

variable {k : Type} [Field k] [CharZero k] {G : Type*} [Group G] (X : FRep k G)

theorem char_schur (g : G) :
    (X.schur s).char g =
      ∑ σ, ((projector s).coeff σ : k) *
        LinearMap.trace k _ ((X.tensorPowerPerm n σ).toLinearMap ∘ₗ (X.tensorPower n).ρ g) := by
  let T := X.tensorPower n
  let W := X.schur s
  let τ : Perm (Fin n) →* Module.End k T :=
    { toFun := fun σ => (X.tensorPowerPerm n σ).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun σ σ' => by rw [map_mul]; rfl }
  let := Algebra.compHom (Module.End k T) (Rat.castHom k)
  let e := MonoidAlgebra.lift ℚ _ _ τ
  have hop : e (element s) = (X.schurOp s).toLinearMap := by
    rw [element, map_sum]
    simp only [map_zsmul, e, MonoidAlgebra.lift_of]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    exact (schurOp_apply X s x).symm
  have hid (x : W) : e (projector s) x.val = x.val := by
    rcases x with ⟨_, y, rfl⟩
    change e (projector s) ((X.schurOp s).toLinearMap y) = (X.schurOp s).toLinearMap y
    rw [← hop, ← Module.End.mul_apply, ← map_mul]
    rw [projector, (exists_reg s).choose_spec]
  let i : W →ₗ[k] T := (X.schurOp s).range.toSubmodule.subtype
  let p : T →ₗ[k] W :=
    (e (projector s)).codRestrict _ fun x => by
      rw [projector, map_mul, Module.End.mul_apply, hop]
      exact ⟨_, rfl⟩
  have hρ : W.ρ g = (p ∘ₗ T.ρ g) ∘ₗ i :=
    LinearMap.ext fun x => Subtype.ext (hid (W.ρ g x)).symm
  change LinearMap.trace k W (W.ρ g) = _
  rw [hρ, LinearMap.trace_comp_comm']
  change LinearMap.trace k T (e (projector s) * T.ρ g) = _
  dsimp only [e]
  rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype,
    Finset.sum_mul, map_sum]
  swap
  · exact fun _ => zero_smul ..
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Algebra.compHom_smul_def, smul_mul_assoc, map_smul]
  rfl

end SchurTrace

end OAI.NumberTheory.Langlands.FRep
