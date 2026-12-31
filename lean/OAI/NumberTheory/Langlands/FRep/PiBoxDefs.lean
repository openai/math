module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-! External tensor products of finite families. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open TensorProduct PiTensorProduct

variable {k ι : Type} [Field k] [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
  (X : ∀ i, FRep k (G i))

/-- External tensor product. -/
@[instance_reducible]
def piBox : FRep k (∀ i, G i) :=
  of (W := (⨂[k] i, X i)) {
    toFun g := PiTensorProduct.map (fun i ↦ (X i).ρ (g i))
    map_one' := by
      simp only [Pi.one_apply, map_one]
      exact PiTensorProduct.map_one
    map_mul' g h := by
      simp only [Pi.mul_apply, map_mul]
      exact PiTensorProduct.map_mul _ _
  }

theorem ρ_piBox (g) : (piBox X).ρ g = PiTensorProduct.map (fun i ↦ (X i).ρ (g i)) := rfl

variable {H : Type*} [Group H]

/-- External tensor power. -/
abbrev boxPower (X : FRep k H) (n : ℕ) : FRep k (Fin n → H) :=
  piBox (fun _ ↦ X)

end OAI.NumberTheory.Langlands.FRep
