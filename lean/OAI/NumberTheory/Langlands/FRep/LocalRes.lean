module

public import OAI.NumberTheory.Langlands.FRep.UnramifiedBasic
public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.DegreeMap

/-!
# Unramified local restriction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep


open AbsGal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {k : Type} [Field k] {X : FRep k (AbsGal K)}

lemma Unramified.galRes (h : X.Unramified) (f : ClosureHom K L) (hf : Isometry f.base) :
    (X.galRes f).Unramified :=
  fun σ hσ => h _ ((f.galMap_mem_inertia hf.continuous σ).mpr hσ)

lemma unramified_galRes_iff_of_map (f : ClosureHom K L)
    (hm : (inertia L).map f.galMap.toMonoidHom = inertia K) :
    (X.galRes f).Unramified ↔ X.Unramified := by
  unfold Unramified
  rw [← hm]
  exact ⟨fun h _ ⟨σ, hσ, he⟩ => he ▸ h σ hσ, fun h σ hσ => h _ ⟨σ, hσ, rfl⟩⟩

lemma Unramified.ρ_galRes_eq (h : X.Unramified)
    (f : ClosureHom K L) (hf : Isometry f.base)
    {σ : AbsGal L} {τ : AbsGal K} (hd : degree L σ = degree K τ) :
    (X.galRes f).ρ σ = X.ρ (τ ^ resDegree K L) := by
  rw [ρ_galRes]
  exact h.eq_of_degree (by rw [degree_galMap f hf.continuous, hd, map_pow])

lemma Unramified.charpoly_galRes_eq (h : X.Unramified)
    (f : ClosureHom K L) (hf : Isometry f.base)
    {σ : AbsGal L} {τ : AbsGal K} (hd : degree L σ = degree K τ) :
    (X.galRes f).charpoly σ = X.charpoly (τ ^ resDegree K L) :=
  congrArg LinearMap.charpoly (h.ρ_galRes_eq f hf hd)

end OAI.NumberTheory.Langlands.FRep
