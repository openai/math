module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs

/-!
# The local triangular wave operator

Part IV local propagation deals with physical fields (and also model wave
amplitudes, not treated here). We carry two copies to allow for a coupling.
In particular we use this for the dual S-test (ETests.1).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

open Wave

/-- Local wave operator:

    u ↦ ( ∂tt u₀ - A u₀,
          ∂tt u₁ - A u₁ - C u₀ ).

Data of `A` and `C` are acceleration coefficients on RHS as in `Wave.LinearEq`.
This is the form arising from variation of the operator. -/
abbrev Twin (ι : Type) := X 4 → Coeff ι × Coeff ι

namespace Twin

/-- Field index type. `false` is the first copy. -/
abbrev Idx (ι : Type) := Bool × ι

abbrev Field (ι E : Type) := X 4 → Idx ι → E

variable {ι E : Type}

/-- Form an operator from two coefficient fields. -/
def of (A C : LinearEq ι) : Twin ι := fun x => (A x, C x)

/-- Common diagonal operator. -/
def diag (P : Twin ι) : LinearEq ι := fun x => (P x).1

/-- Off-diagonal coupling. -/
def off (P : Twin ι) : LinearEq ι := fun x => (P x).2

/-- Select a copy. -/
def row (b : Bool) (u : Field ι E) : X 4 → ι → E :=
  fun x i => u x (b, i)

/-- Combine two fields. -/
def join (u v : X 4 → ι → E) : Field ι E :=
  fun x i => cond i.1 (v x) (u x) i.2

@[simp] theorem row_false_join (u v : X 4 → ι → E) :
    row false (join u v) = u := rfl

@[simp] theorem row_true_join (u v : X 4 → ι → E) :
    row true (join u v) = v := rfl

@[simp] theorem join_row (u : Field ι E) : join (row false u) (row true u) = u := by
  funext x ⟨b, i⟩
  cases b <;> rfl

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single diagonal operator. -/
def single (A : LinearEq ι) (u : X 4 → ι → E) : X 4 → ι → E :=
  fun x => pds [0, 0] u x - (A x).acc u x

/-- Operator on a field, real or complex. -/
def act (P : Twin ι) (u : Field ι E) : Field ι E :=
  join (single P.diag (row false u))
    (single P.diag (row true u) - fun x => (P.off x).acc (row false u) x)

/-- Commutator with multiplication by a cutoff. -/
def comm (P : Twin ι) (χ : X 4 → ℝ) (u : Field ι E) : Field ι E :=
  fun x => P.act (fun y => χ y • u y) x - χ x • P.act u x

theorem row_false_act (P : Twin ι) (u : Field ι E) :
    row false (P.act u) = single P.diag (row false u) := rfl

theorem row_true_act (P : Twin ι) (u : Field ι E) :
    row true (P.act u) =
      single P.diag (row true u) - fun x => (P.off x).acc (row false u) x := rfl

end Twin

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
