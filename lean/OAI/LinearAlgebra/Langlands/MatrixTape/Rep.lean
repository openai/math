module

public import OAI.LinearAlgebra.Langlands.MatrixTape.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Block representations
-/

@[expose] public section

namespace OAI.LinearAlgebra.Langlands.MatrixTape

variable {ι G R S : Type*} {d : ι → ℕ} [Monoid G]

section

variable [Semiring R] [Semiring S]

/-- Extract a block representation. -/
def block (ρ : G →* Blocks d R) (i : ι) :
    G →* Matrix (Fin (d i)) (Fin (d i)) R where
  toFun g := ρ g i
  map_one' := by simp
  map_mul' _ _ := by simp

@[simp] theorem block_apply (ρ : G →* Blocks d R) (i : ι) (g : G) :
    block ρ i g = ρ g i := rfl

/-- Map all blocks. -/
def blocksMap (f : R →+* S) : Blocks d R →+* Blocks d S where
  toFun M i := f.mapMatrix (M i)
  map_one' := funext fun _ => map_one _
  map_zero' := funext fun _ => map_zero _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem blocksMap_apply (f : R →+* S) (M : Blocks d R) (i) :
    blocksMap f M i = f.mapMatrix (M i) := rfl

@[simp] theorem blocksMap_apply_entry (f : R →+* S) (M : Blocks d R) (i j k) :
    blocksMap f M i j k = f (M i j k) := rfl

@[simp] theorem flat_blocksMap (f : R →+* S) (M : Blocks d R) :
    flat (blocksMap f M) = fun i => f (flat M i) := rfl

/-- Map a block representation. -/
def map (f : R →+* S) (ρ : G →* Blocks d R) : G →* Blocks d S :=
  (blocksMap f).toMonoidHom.comp ρ

@[simp] theorem map_apply (f : R →+* S) (ρ : G →* Blocks d R) (g) :
    map f ρ g = blocksMap f (ρ g) := rfl

end

/-- Integral block representation. -/
def Integral [Fintype ι] [NormedField R] (ρ : G →* Blocks d R) : Prop :=
  ∀ g, ‖flat (ρ g)‖ ≤ 1

end OAI.LinearAlgebra.Langlands.MatrixTape
