module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Curried fields

Basic conversions for fields in chambers (I,E). Using unbundled functions here,
cursoring time first as is natural for the evolution estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

/-- Curried field on 1 + 3 dimensions. -/
abbrev Ground (E : Type*) := ℝ → V 3 → E

namespace Ground

variable {E : Type*}

def uncurry (f : Ground E) (z : V 4) : E := f (z 0) (sp z)

def curry (g : V 4 → E) : Ground E := fun t x => g (tx t x)

theorem uncurry_apply (f : Ground E) (z : V 4) : f.uncurry z = f (z 0) (sp z) := rfl

@[simp] theorem uncurry_tx (f : Ground E) (t : ℝ) (x : V 3) :
    f.uncurry (tx t x) = f t x := by
  rw [uncurry_apply, tx_zero, sp_tx]

theorem curry_apply (g : V 4 → E) (t : ℝ) (x : V 3) : curry g t x = g (tx t x) := rfl

@[simp] theorem curry_uncurry (f : Ground E) : curry f.uncurry = f :=
  funext fun _ => funext fun _ => uncurry_tx ..

@[simp] theorem uncurry_curry (g : V 4 → E) : (curry g).uncurry = g := by
  funext z
  rw [uncurry_apply, curry_apply, tx_sp]

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Time derivative at fixed spatial point (two-sided; field on a slab should be
appropriately extended around endpoints). -/
def dt (f : Ground E) : Ground E := fun t x => deriv (fun t => f t x) t

def pair (f : Ground E) (t : ℝ) : (V 3 → E) × (V 3 → E) := (f t, f.dt t)

theorem dt_apply (f : Ground E) (t : ℝ) (x : V 3) :
    f.dt t x = deriv (fun t => f t x) t := rfl

@[simp] theorem fst_pair (f : Ground E) (t : ℝ) : (f.pair t).1 = f t := rfl

@[simp] theorem snd_pair (f : Ground E) (t : ℝ) : (f.pair t).2 = f.dt t := rfl

end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
