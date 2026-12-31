module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Exterior powers of representations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

noncomputable section

variable {k : Type} [Field k] {G : Type*} [Group G]

/-- Exterior power. -/
@[instance_reducible]
def exterior (X : FRep k G) (n : ℕ) : FRep k G :=
  of (W := ⋀[k]^n X) {
    toFun g := exteriorPower.map n (X.ρ g)
    map_one' := by rw [map_one]; exact exteriorPower.map_id
    map_mul' := fun g h ↦ by rw [map_mul]; exact exteriorPower.map_comp (X.ρ h) (X.ρ g)
  }

lemma exterior_ρ (X : FRep k G) (n : ℕ) (g : G) :
    (X.exterior n).ρ g = exteriorPower.map n (X.ρ g) := rfl

lemma dim_exterior (X : FRep k G) (n : ℕ) :
    (X.exterior n).dim = X.dim.choose n :=
  exteriorPower.finrank_eq k X n
