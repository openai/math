module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Relates
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayWires
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Extend
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WireUnique

/-!
# Universal property of a simulation
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet
namespace Seed.Display
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
variable {F}

/-- Every display factors through the simulation by a total PP map. -/
theorem Simulation.universal (h : F.Simulation) (G : Display s D) :
    ∃ (H : C.Map D) (_ : H.PP), H.Total ∧ F.Relates G H := by
  let A := h.action G
  refine ⟨A.extend, inferInstance, inferInstance, ⟨?_, ?_, ?_⟩⟩
  · intro X
    exact congrArg G.obj (h.label_obj X)
  · intro X Y f
    exact (A.extends_extend.arr (F.wire f)).trans (h.push_arr G f)
  · intro X u
    exact (A.extends_extend.cut (F.cut_full u)).trans (h.carry_cut G u)

/-- On objects and cell cuts the factorization is manifestly unique.
It also is on arrows. -/
theorem Relates.unique_arr {G : Display s D} {H K : C.Map D}
    [H.PP] [K.PP] [H.Total] [K.Total]
    (i : F.Relates G H) (j : F.Relates G K) (h : F.Simulation)
    (a : C.Arr) : H.arr a = K.arr a := by
  refine h.wires.arr_eq H K ?_ ?_ a
  · rintro _ ⟨A,B,f,rfl⟩
    rw [i.arr, j.arr]
  · intro X U hu
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    rw [i.cut, j.cut]

end Seed.Display

end OAI.NumberTheory.BSD.RADCOM.Builder
