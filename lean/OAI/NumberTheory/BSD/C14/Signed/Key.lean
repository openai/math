module

public import OAI.NumberTheory.ShaFiniteness.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness

abbrev Key (u : Param) := Fin u.d → u.Γ

variable {u : Param}

def Twins (r s : Key u) : Prop :=
  ∃ e : u.Γ ≃+ u.Γ, ∀ i, e (r i) = s i

@[refl] lemma Twins.refl (r : Key u) : Twins r r := ⟨.refl _, fun _ => rfl⟩

@[symm] lemma Twins.symm {r s : Key u} (h : Twins r s) : Twins s r := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun i => (he i) ▸ e.symm_apply_apply (r i)⟩

lemma Twins.trans {r s t : Key u} (h : Twins r s) (k : Twins s t) : Twins r t := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  exact ⟨e.trans f, fun i => (congrArg f (he i)).trans (hf i)⟩

def twinSetoid (u : Param) : Setoid (Key u) where
  r := Twins
  iseqv := ⟨Twins.refl, Twins.symm, Twins.trans⟩

end OAI.NumberTheory.BSD.C14
