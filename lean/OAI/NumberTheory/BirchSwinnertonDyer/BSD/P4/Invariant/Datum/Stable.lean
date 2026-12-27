module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Datum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Invariant

/-!
# Stability for invariant subquotients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Invariant

open Log P3 P3.Vol

namespace Datum

variable {B : Basin} {H : B.R.W.arch.Space}

/-- It suffices to test invariance on countably supported arithmetic operators. -/
theorem realStable_iff :
    RealStable B H ↔
      ∀ U ⊆ footprint B, U.Countable → ∀ a ∈ B.R.Λsupport U, H.push (B.R.W.actArch a) ≤ H := by
  refine ⟨fun h _ hu _ a ha => h (B.R.W.actArch a)
    (B.R.arch_of_mem_Λsupport (B.R.Λsupport_mono hu ha)), fun h => ?_⟩
  apply (B.R.invariant_Λ_iff ..).mpr
  intro a ha
  obtain ⟨U, hu, hc, ha⟩ := B.R.Λsupport_countable ha
  exact h U hu hc a ha

/-- Any notion of real support extending the arithmetic one, tested on tame operators.
`realSupport` is an example. -/
theorem realStable_of (J : Set ℝ → Set (End B.R.W.arch))
    (he : ∀ U ⊆ footprint B, U.Countable → ∀ a ∈ B.R.Λsupport U, B.R.W.actArch a ∈ J U)
    (hi : ∀ U ⊆ footprint B, U.Countable → ∀ f ∈ J U, Tame f.asHom → H.push f ≤ H) :
    RealStable B H := by
  refine realStable_iff.mpr fun U hu hc a ha => ?_
  exact hi U hu hc _ (he U hu hc a ha) (B.R.W.isTame_act a).arch

end Datum

end BSD.P4.Invariant

end OAI.NumberTheory.BirchSwinnertonDyer
