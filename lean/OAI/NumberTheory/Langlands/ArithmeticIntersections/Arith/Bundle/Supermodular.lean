module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.AFBasic
public import Mathlib.Data.EReal.Operations

/-!
# Supermodularity

Direct from modularity, to keep the dependencies small.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A : R.Bundle)

@[simp] theorem fiber_bot : A.fiber ⊥ = ⊥ := by simp [fiber]
@[simp] theorem fiber_top : A.fiber ⊤ = ⊤ := by simp [fiber, A.iso.hom_epic.range]

@[simp] theorem fiber_sup (U V : Sb A.obj) : A.fiber (U ⊔ V) = A.fiber U ⊔ A.fiber V := by
  rw [fiber, R.exact.sub_sup, Mor.push_sup]; rfl

@[simp] theorem fiber_inf (U V : Sb A.obj) : A.fiber (U ⊓ V) = A.fiber U ⊓ A.fiber V := by
  rw [fiber, R.exact.sub_inf, A.iso.hom_monic.push_inf]; rfl

theorem d_le {X : A.Cut} {z : EReal}
    (h : ∀ U : Sb A.obj, A.fiber U = X → R.deg U.obj ≤ z) :
    A.d X ≤ z :=
  iSup₂_le h

theorem d_add_le {X : A.Cut} {y z : EReal}
    (h : ∀ U : Sb A.obj, A.fiber U = X → (R.deg U.obj : EReal) + y ≤ z) :
    A.d X + y ≤ z := by
  by_cases hz : z = ⊤
  · simp [hz]
  by_cases hy : y = ⊥
  · simp [hy]
  exact EReal.add_le_of_le_sub (A.d_le fun U e =>
    (EReal.le_sub_iff_add_le (Or.inl hy) (Or.inr hz)).mpr (h U e))

theorem d_add_d_le (X Y : A.Cut) : A.d X + A.d Y ≤ A.d (X ⊔ Y) + A.d (X ⊓ Y) := by
  refine A.d_add_le fun U h => ?_
  rw [add_comm]
  refine A.d_add_le fun V k => ?_
  rw [add_comm, ← EReal.coe_add, ← R.deg_sup_add_deg_inf, EReal.coe_add, ← h, ← k,
    ← fiber_sup, ← fiber_inf]
  exact add_le_add (A.deg_le_d_fiber _) (A.deg_le_d_fiber _)

theorem fiber_eq_bot {U : Sb A.obj} : A.fiber U = ⊥ ↔ U = ⊥ := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have h' : R.η.sub U = ⊥ := A.iso.hom_monic.push_injective (by rw [Mor.push_bot]; exact h)
  have hz : U.incl = 0 := by
    apply IsBundle.detect
    have e : (R.η.map U.incl).range = ⊥ := h'
    apply Mor.ext
    intro x
    have : R.η.map U.incl x ∈ (R.η.map U.incl).range := ⟨x, rfl⟩
    rw [Mor.zero_apply]
    rwa [e, Sb.mem_bot] at this
  simpa [hz] using U.range_incl.symm

@[simp] theorem d_bot : A.d ⊥ = 0 := by
  refine le_antisymm (A.d_le fun U h => ?_) ?_
  · simp [A.fiber_eq_bot.mp h]
  · simpa using A.deg_le_d_fiber ⊥

theorem deg_le_d_top : (A.deg : EReal) ≤ A.d ⊤ := by
  simpa [deg] using A.deg_le_d_fiber ⊤

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
