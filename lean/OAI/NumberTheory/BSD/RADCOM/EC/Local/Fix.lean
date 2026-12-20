module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.NF
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.NF

variable (F : NF)

/-- Automorphisms of KB fixing F. -/
abbrev fix : Subgroup Gal(KB/ℚ) := F.field.fixingSubgroup

theorem mem_fix {g} : g ∈ F.fix ↔ ∀ x ∈ F, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff ..

theorem mem_iff_fix {x : KB} : x ∈ F ↔ ∀ g ∈ F.fix, g x = x := by
  rw [← mem_field, ← InfiniteGalois.fixedField_fixingSubgroup F.field]
  exact IntermediateField.mem_fixedField_iff ..

theorem fix_antitone : Antitone fix :=
  fun F G h _ hg => F.mem_fix.mpr (fun x hx => G.mem_fix.mp hg x (h hx))

end OAI.NumberTheory.BSD.RADCOM.NF
