module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Word

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Tests

open Sheet Eul

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Tag]

def Tagged (Y : Tests T C) : Prop :=
  ∀ ⦃S⦄, Batch S → (Y S).Colors (⋃ e ∈ S, {(e.a : ℝ)})

variable {Y : Tests T C}

theorem Tagged.singleton (h : Y.Tagged) (e : Edge) :
    (Y {e}).Colors {(e.a : ℝ)} := by
  simpa using h (Batch.singleton e)

theorem Tagged.footprint (h : Y.Tagged) {S} (hs : Batch S) :
    (Y S).Colors ((fun n : ℕ => (n : ℝ)) '' (footprint S : Set ℕ)) := by
  intro u hu
  refine (h hs hu).mono (Set.iUnion_subset fun e => Set.iUnion_subset fun he => ?_)
  exact Set.singleton_subset_iff.mpr ⟨e.a, supp_subset he e.a_mem, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Tests
