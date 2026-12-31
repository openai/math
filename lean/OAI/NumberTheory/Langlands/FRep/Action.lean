module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import OAI.NumberTheory.Langlands.PeriodTensor

/-!
# Period tensors and admissibility
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {k E G A : Type} [Field k] [Field E] [Algebra k E] [Group G] (X : FRep E G)

section

variable [AddCommGroup A] [Module k A] (σ : Representation k G A)

/-- Diagonal action on the period tensor. -/
def diag : Representation E G (PT k E X A) where
  toFun g := PT.map (X.ρ g) (σ g)
  map_one' := by
    rw [map_one, map_one]
    refine LinearMap.ext fun x => ?_
    change _ = x
    induction x using PT.induction_on with
    | zero => exact map_zero _
    | add _ _ ih ih' => rw [map_add, ih, ih']
    | tmul _ _ => rw [PT.map_tmul]; rfl
  map_mul' g h := by
    rw [map_mul, map_mul]
    refine LinearMap.ext fun x => ?_
    induction x using PT.induction_on with
    | zero => rw [map_zero, map_zero]
    | add _ _ ih ih' => rw [map_add, map_add, ih, ih']
    | tmul _ _ => rw [Module.End.mul_apply, PT.map_tmul, PT.map_tmul, PT.map_tmul]; rfl

theorem diag_apply (g : G) :
    X.diag σ g = PT.map (X.ρ g) (σ g) := rfl

@[simp] theorem diag_tmul (g : G) (x : X) (a : A) :
    X.diag σ g (PT.tmul k E x a) = PT.tmul k E (X.ρ g x) (σ g a) :=
  PT.map_tmul _ _ _ _

/-- Invariants in the period tensor. Defeq `(X.diag σ).invariants`. -/
def periods : Submodule E (PT k E X A) where
  carrier := {x | ∀ g, X.diag σ g x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' e _ hx g := by rw [map_smul, hx g]

@[simp] theorem mem_periods {x : PT k E X A} :
    x ∈ X.periods σ ↔ ∀ g, X.diag σ g x = x := Iff.rfl

end

/-- The period tensor has full period rank: it is spanned by its invariants. -/
def Admissible [CommRing A] [Algebra k A] (σ : Representation k G A) : Prop :=
  Submodule.span (E ⊗[k] A) (X.periods σ : Set (PT k E X A)) = ⊤

/-- A basis for `(E ⊗ A) ⊗ X` consisting of invariant periods. -/
abbrev Frame [CommRing A] [Algebra k A] (σ : Representation k G A) (ι : Type) : Type :=
  {b : Module.Basis ι (E ⊗[k] A) (PT k E X A) // ∀ i, b i ∈ X.periods σ}

end OAI.NumberTheory.Langlands.FRep
