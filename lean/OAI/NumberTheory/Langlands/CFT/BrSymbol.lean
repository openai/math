module

public import OAI.NumberTheory.Langlands.CFT.Hilbert90
import OAI.NumberTheory.Langlands.CFT.Surjective

/-! Cyclic algebras exhaust a cyclic relative Brauer group. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Langlands

open Function

variable {K L : Type} [Field K] [Field L] {f : K →+* L}

theorem brSymbol_surjective (hf : f.IsGalois) (fin : f.Finite)
    {χ : f.Gal →* Multiplicative QZ} (hχ : Injective χ) :
    Surjective (brSymbol f χ) := by
  have := fin.gal
  exact symHom_surjective _ hχ _ (unitAct_map f)
    (fun x => (unit_invariants hf fin x).mpr)

end OAI.NumberTheory.Langlands.CFT
