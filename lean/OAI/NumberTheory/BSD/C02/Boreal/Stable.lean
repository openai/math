module
public import OAI.NumberTheory.HeckeWeil.G.TraStage
public import OAI.NumberTheory.HeckeWeil.G.Pin
public import OAI.NumberTheory.HeckeWeil.G.ScaleStage
public import OAI.NumberTheory.HeckeWeil.G.UStage
public import OAI.NumberTheory.HeckeWeil.G.DupStage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil G AR
open Transcendence.Schanuel.CAT UL

variable {P : Type} {ν : P → ℝ}

/-- Stability through the Gaussian construction. -/
structure BorealStable (p : Stage ν → Prop) : Prop where
  trim {S} : p S → p S.trim
  scale [RescaleAPI.{1}] {S} {c : ℝ} : p S → 0 < c → p (S.scaled c)
  ultra [ResetAPI] {ι : Type 1} (U : Ultrafilter ι) [Free U] {S} :
    (∀ i, p (S i)) → p (Ultra.stage U S)
  dup {S : Stage ν} [Dup.Rich S.F] : p S → p (Dup.stage S)
  rebase [TransverseAPI.{1}] [ResetAPI] {S} :
    p S → (ht : S.Trimmed) → p (S.universal.stage ht.pinned)

lemma BorealStable.and {p q : Stage ν → Prop} (a : BorealStable p) (b : BorealStable q) :
    BorealStable (fun S => p S ∧ q S) where
  trim h := ⟨a.trim h.1, b.trim h.2⟩
  scale h hc := ⟨a.scale h.1 hc, b.scale h.2 hc⟩
  ultra U _ _ h := ⟨a.ultra U (fun i => (h i).1), b.ultra U (fun i => (h i).2)⟩
  dup h := ⟨a.dup h.1, b.dup h.2⟩
  rebase h ht := ⟨a.rebase h.1 ht, b.rebase h.2 ht⟩

end OAI.NumberTheory.BSD.C02
