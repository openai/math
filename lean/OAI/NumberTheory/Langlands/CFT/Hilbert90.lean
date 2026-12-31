module

public import OAI.NumberTheory.Langlands.CFT.Brauer
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! Hilbert's theorem 90 in explicit-extension notation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Langlands

open Function

variable {K L : Type} [Field K] [Field L] {f : K →+* L}

theorem unit_invariants (hf : f.IsGalois) (fin : f.Finite) (x : Lˣ) :
    x ∈ (Units.map f.toMonoidHom).range ↔ ∀ g, unitAct f g x = x := by
  constructor
  · rintro ⟨a, rfl⟩ g
    exact unitAct_map ..
  intro hx
  let := f.toAlgebra
  have : FiniteDimensional K L := fin
  have : IsGalois K L := hf
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x.val).mpr
    (fun g => congrArg Units.val (hx g))
  have h : a ≠ 0 := (map_ne_zero _).mp (ha.symm ▸ x.ne_zero)
  exact ⟨Units.mk0 a h, Units.ext ha⟩

theorem hilbert90 (fin : f.Finite) : VanH1 (unitAct f) := by
  let := f.toAlgebra
  have : FiniteDimensional K L := fin
  intro x hx
  obtain ⟨a, ha⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
    (K := K) (L := L) x (fun g h => (hx g h).trans (mul_comm _ _))
  exact ⟨a, fun g => (ha g).symm⟩

end OAI.NumberTheory.Langlands.CFT
