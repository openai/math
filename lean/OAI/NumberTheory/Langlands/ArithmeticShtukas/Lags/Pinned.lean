module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags.FreshLag

/-!
# The constant schedule
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Filter

namespace Lags

variable {α I J : Type} [Finite α]

noncomputable abbrev pin (α : Type) [Finite α] : Lags α :=
  Classical.ofNonempty

abbrev pinned (α : Type) [Finite α] (U : UFrame I) :=
  schedule U (fun _ => pin α)

lemma pinned_fresh (α : Type) [Finite α] (U : UFrame I) :
    Fresh (pinned α U) Sigma.snd := schedule_fresh _ _

lemma pinned_bridge (α : Type) [Finite α] (U : UFrame I) (V : UFrame J) (f : J → I) :
    (pinned α U).Bridges (pinned α V) f (fun x => ⟨f x.1, x.2⟩) :=
  .left (fun _ => (pin α).u) (fun _ => (pin α).u) f
    (g := fun _ => id) (fun _ => tendsto_id)

end Lags
end OAI.NumberTheory.Langlands.ArithmeticShtukas
