module

public import OAI.NumberTheory.Langlands.AF.BiproFrame
public import OAI.NumberTheory.Langlands.AF.SubVia
public import OAI.NumberTheory.Langlands.CopyArrays

/-!
# Column pushforward
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

open bipro

variable {C D E : Ac} (F : AF C D) {I J : Type*} [Finite I] [Finite J]

variable [Abel C] [Abel D] {X : C} {X' : D}

/-- Push forward a column predicate. -/
abbrev columns (p : Sb (copies I X)) : Sb (copies I (F X)) :=
  F.subVia (F.biproIso (fun _ : I => X)) p

/-- Push forward a column predicate, using a given frame. -/
abbrev colVia (a : IsoA (F X) X') (p : Sb (copies I X)) : Sb (copies I X') :=
  F.subVia (F.biproFrame (fun _ : I => a)) p

theorem colVia_refl (p : Sb (copies I X)) : F.colVia (.refl _) p = F.columns p := by
  rw [colVia, biproFrame_refl]

end OAI.NumberTheory.Langlands.AF
