module

public import OAI.NumberTheory.Langlands.PlacesDefs

/-!
# Degree-one filter on finite places
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open _root_.Filter

variable (F : Type) [Field F] [NumberField F]

/-- "For all but finitely many places of absolute degree one." -/
def degreeOne : Filter (FinPlace F) :=
  cofinite ⊓ 𝓟 {v | v.q = v.p.val}

variable {F}

theorem degreeOne_le_cofinite : degreeOne F ≤ cofinite :=
  inf_le_left

theorem eventually_degreeOne_iff {P : FinPlace F → Prop} :
    (∀ᶠ v in degreeOne F, P v) ↔ ∀ᶠ v in cofinite, v.q = v.p.val → P v :=
  eventually_inf_principal

theorem eventually_degreeOne : ∀ᶠ v in degreeOne F, v.q = v.p.val :=
  eventually_degreeOne_iff.mpr <| Eventually.of_forall fun _ => id

theorem _root_.OAI.NumberTheory.Langlands.Filter.Eventually.degreeOne {P : FinPlace F → Prop}
    (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ v in degreeOne F, P v :=
  h.filter_mono degreeOne_le_cofinite

theorem FinPlace.tendsto_q_cofinite :
    Tendsto (FinPlace.q (K := F)) cofinite atTop :=
  tendsto_atTop.2 fun b => (FinPlace.finite_q_le b).subset fun v (hv : ¬ b ≤ v.q) => le_of_not_ge hv

end OAI.NumberTheory.Langlands
