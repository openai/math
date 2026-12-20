module
public import OAI.NumberTheory.BSD.RADCOM.C02.Builder
public import OAI.NumberTheory.BSD.RADCOM.C02.Stable

/-!
# Main Gaussian-lift API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR Ent G

open OAI.NumberTheory.Transcendence.Schanuel.CAT.UL Filter

variable {P : Type} {ν : P → ℝ}
variable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}]

/-- Closure hypothesis for cycle, allowing acceptance conditions varying
with a growing index. -/
def Loopable (ok : ℕ → Stage ν → Prop) (lim_ok : Stage ν → Prop) : Prop :=
  ∀ ⦃ι : Type 1⦄ (u : Ultrafilter ι) [Free u] (n : ι → ℕ), Tendsto n u atTop →
    ∀ T : ι → Stage ν, (∀ i, ok (n i) (T i)) → lim_ok (Ultra.stage u T)

class LiftAPI : Prop where
  builder {P : Type} {ν : P → ℝ} (s : Scale) {ok final : Stage ν → Prop} :
    Stable ok → Finishable ok final → Builder s ok final
  cycle {P : Type} {ν : P → ℝ} (s : Scale) {ok : ℕ → Stage ν → Prop}
      {lim_ok : Stage ν → Prop} :
    Loopable ok lim_ok → Cycle s ok lim_ok

end OAI.NumberTheory.BSD.RADCOM.C02
