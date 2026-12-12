module

public import OAI.NumberTheory.Transcendence.Eff.Exact
public import OAI.NumberTheory.Transcendence.Eff.Nonuniform
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Geo.SA.EffBaseStep
import OAI.NumberTheory.Transcendence.Eff.DNF


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open Set Classical

scoped instance : ESATheory := by
  have : EffQE := EffQE.assemblyStep
  have : ESABase := EffBaseStep.assemblyStep
  have : SA.QE := DNF.assemblyStepQE
  exact ESATheory.assemblyStep

universe u v

class Easy (ι : Type u) [ERep ι] : Prop where
  can : Can (finData ι)

attribute [scoped effect] Easy.can

lemma exists_easy (ι : Type u) [Finite ι] : ∃ _ : ERep ι, Easy ι := by
  obtain ⟨_, h⟩ := exists_rep_finData ι
  exact ⟨_, ⟨h⟩⟩

variable {ι : Type u} [ERep ι] [Easy ι]
variable {κ : Type v} [ERep κ] [Easy κ]

instance (n : ℕ) : Easy (Fin n) := ⟨by eff⟩

instance : Easy Unit := ⟨by eff⟩

instance : Easy (ι × κ) := ⟨by eff⟩
instance : Easy (ι ⊕ κ) := ⟨by eff⟩

end OAI.AlgebraicGeometry.ZilberPink.Listing
