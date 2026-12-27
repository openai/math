module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.StatementsSonarPostcardTheorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.RouteFinal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.StampFinal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.LetterFinal

/-! # Local factors from a short interval -/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace Filter BSD BSD.Common

private theorem assemble {K : Type} [Field K] [NumberField K] {F : Frame K}
    (tc : TownResult F ∧ (∀ {A : Points K}, A.IsAV → A.Counted))
    (rt : RouteResult F) (st : StampResult F) (lt : LetterResult F) :
    Recovery F := by
  refine ⟨tc.1, rt, st, lt, ?_⟩
  intro g θ hθ A ha hd
  have hf : {v : F.V | ¬ A.Good (F.index v)}.Finite :=
    ((tc.2 ha).good :).preimage F.index.injective.injOn
  obtain ⟨b, hb⟩ := (hf.image (fun v => ((F.p v).val : ℝ))).bddAbove
  filter_upwards [rt.unknown g θ hθ, Real.tendsto_log_atTop.eventually (eventually_ge_atTop b)]
    with X ce big
  intro S hs T ht
  have safe : Safe F S A := by
    intro v hv
    by_contra hn
    have hp : ((F.p v).val : ℝ) ≤ b := hb ⟨v, hn, rfl⟩
    exact hv ((hs v).mpr (le_max_of_le_right (hp.trans big)))
  have two : Above F S 2 := by
    intro v hv
    exact (hs v).mpr (by rw [hv]; push_cast; exact le_max_left ..)
  exact ⟨safe, two, ce S hs T ht, fun y err =>
    lt g S T θ y A hθ two (ce S hs T ht) ha hd safe err⟩

public theorem recovery (K : Type) [Field K] [NumberField K] [Places K] :
    Recovery (standard K) := by
  exact assemble ⟨(town K).toTownResult, (town K).counted⟩ (routeResult K)
    (stampResult K) (letterResult K (stampResult K) (routeResult K).hits)

public theorem goal : Goal canonical := by
  intro K _ _
  let := choices K
  exact recovery K

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
