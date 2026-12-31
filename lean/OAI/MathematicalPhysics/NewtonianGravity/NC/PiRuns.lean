module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Encode
public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonCore
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith

/-!
# Computation with finite function types

`Runs.pi`, `Runs.eval` (evaluation at fixed index), `Runs.app` (at varying index).
The first two have no effectivity requirement on the index type; the third
assumes it encoded. Registered rules for `nc`: the pi rule matches on lambda,
evaluation rules are wildcard fallbacks.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter

variable {α ι β : Type*} [Finite ι] [Encode β]

namespace IsPoly

variable {l : Filter α} {n : α → ℕ}

theorem weavePi {x : α → ι → ℕ}
    (h : ∀ i, IsPoly l n (fun a => (x a i).size)) :
    IsPoly l n (fun a => (NC.weavePi (x a)).size) := by
  classical
  let := Fintype.ofFinite ι
  have hw (s : Finset ι) : IsPoly l n (fun a => s.sup fun i => (x a i).size) := by
    induction s using Finset.induction_on with
    | empty => exact .const 0
    | @insert i s _ ih =>
      simp_rw [Finset.sup_insert]
      exact (h i).max ih
  refine ((IsPoly.const (Nat.card ι)).mul (hw Finset.univ)).mono (.of_forall fun a => ?_)
  exact size_weavePi_le (x a) fun i => Finset.le_sup (f := fun i => (x a i).size) (Finset.mem_univ i)

theorem pi {x : α → ι → β}
    (h : ∀ i, IsPoly l n (fun a => (code (x a i)).size)) :
    IsPoly l n (fun a => (code (x a)).size) :=
  IsPoly.weavePi h

theorem eval {x : α → ι → β}
    (h : IsPoly l n (fun a => (code (x a)).size)) (i : α → ι) :
    IsPoly l n (fun a => (code (x a (i a))).size) :=
  h.mono (.of_forall fun a => size_lane_weavePi (fun j => code (x a j)) (i a))

end IsPoly

namespace Runs
variable {m : Mode} {C : Ctx α} {x : α → ι → β}

@[nc] theorem pi (h : ∀ i, Runs m C (fun a => x a i)) :
    Runs m C (fun a i => x a i) := by
  refine of_testBit (IsPoly.pi fun i => (h i).small) ?_
  intro γ D p e j hj _
  simp_rw [code_pi, testBit_weavePi]
  by_cases pos : 0 < Nat.card ι
  · simp_rw [dite_eq_left (Nat.mod_lt _ pos)]
    exact finite_bind (finMk ((hj.mod (.const _)).up)) fun i =>
      (((h ((Finite.equivFin ι).symm i)).lift e).encode.testBit (hj.div (.const _)).up)
  · simp_rw [dite_eq_right (mt Nat.zero_lt_of_lt pos)]
    exact .const _

@[nc 20] theorem eval (h : Runs m C x) (i : ι) :
    Runs m C (fun a => x a i) := by
  refine of_testBit (IsPoly.eval h.small _) ?_
  intro γ D p e j hj _
  refine ((h.encode.lift e).testBit
    ((const (Finite.equivFin ι i).val).add ((const (Nat.card ι)).mul hj.up))).congr ?_
  exact .of_forall fun _ => lane_weavePi _ i _

@[nc 10] theorem app [Encode ι] (h : Runs m C x) {i : α → ι} (hi : Runs m C i) :
    Runs m C (fun a => x a (i a)) :=
  hi.finite_bind h.eval

end Runs
end OAI.MathematicalPhysics.NewtonianGravity.NC
