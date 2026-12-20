module
public import OAI.NumberTheory.HeckeWeil.G.UStage
public import OAI.NumberTheory.HeckeWeil.G.Pin
public import OAI.NumberTheory.HeckeWeil.G.TraStage
public import OAI.NumberTheory.HeckeWeil.G.ScaleStage
public import OAI.NumberTheory.HeckeWeil.G.DupStage

/-!
# Closure interface for auxiliary conditions preserved by stage constructions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.Transcendence.Schanuel.CAT.UL

variable {P : Type} {ν : P → ℝ}
variable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}]

structure Stable (ok : Stage ν → Prop) : Prop where
  trim {T} : ok T → ok T.trim
  focus {T} (h : ok T) (ht : T.Trimmed) :
    ok (T.universal.stage ht.pinned)
  scaled {T} (h : ok T) (c : ℝ) (hc : 0 < c) : ok (T.scaled c)
  ultra {ι : Type 1} (u : Ultrafilter ι) [Free u]
      (T : ι → Stage ν) (h : ∀ i, ok (T i)) :
    ok (Ultra.stage u T)
  dup {T} (h : ok T) [Dup.Rich T.F] : ok (Dup.stage T)
  reset {T} (h : ok T) : ok T.reset

/-- Condition for upgrading the terminal stage to a final property. -/
def Finishable (ok final : Stage ν → Prop) : Prop :=
  ∀ ⦃T⦄, ok T → ∀ [Dup.Rich T.F], final (Dup.stage T).reset.trim

end OAI.NumberTheory.BSD.RADCOM.C02
