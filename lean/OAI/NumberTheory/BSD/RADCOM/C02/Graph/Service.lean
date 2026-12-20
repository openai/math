module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Has
public import OAI.NumberTheory.BSD.RADCOM.C02.Stable

/-!
# Stability of integral matrix graphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G

open Filter C02 OAI.NumberTheory.Transcendence.Schanuel.CAT.UL

class Service : Prop where
  stable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}]
      {P : Type} {ν : P → ℝ} (K : Type) [Field K] (v : P → K → ℝ)
      (active : P → Prop) :
    Stable (ν := ν) (Has K v active)
  ultra [ResetAPI] {P : Type} {ν : P → ℝ} {K : Type} [Field K] {v : P → K → ℝ}
      {ι : Type 1} (u : Ultrafilter ι) [Free u] {S : ι → Stage ν}
      {active : ι → P → Prop} (h : ∀ i, Has K v (active i) (S i))
      {final : P → Prop}
      (hf : ∀ p, final p → ∀ᶠ i in (u : Filter ι), active i p) :
    Has K v final (Ultra.stage u S)

end OAI.NumberTheory.BSD.RADCOM.Graph
