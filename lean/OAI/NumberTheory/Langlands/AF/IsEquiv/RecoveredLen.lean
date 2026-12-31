module

public import OAI.NumberTheory.Langlands.AF.Recovered
public import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-! Pull back abelian coordinates and measure along an equivalence. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

universe u

variable {C : Ac.{u}} {D : Ac.{u}} [Abel D] {F : AF C D}

theorem IsEquiv.exact_recovered (h : F.IsEquiv) :
    letI := h.recovered
    F.Exact := by
  let := h.recovered
  intro _ _ _ _ _ e
  exact ⟨e.1,e.2,e.3⟩

variable [Measured D]

abbrev IsEquiv.recoveredMeasured (h : F.IsEquiv) :
    letI := h.recovered
    Measured C :=
  letI := h.recovered
  { len := (len D).precomp h.exact_recovered
    faithful := fun X e => h.faithful (by
      rw [F.map_aid, F.map_zero]
      exact len_faithful D _ e) }

end OAI.NumberTheory.Langlands.AF
