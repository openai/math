module

public import OAI.NumberTheory.Langlands.AEB.Dictionary
public import OAI.NumberTheory.Langlands.AEB.API
import OAI.NumberTheory.Langlands.AEB.Model
import OAI.NumberTheory.Langlands.AEB.Model.Realize
import OAI.NumberTheory.Langlands.AEB.Detect
import OAI.NumberTheory.Langlands.AEB.Spherical
import OAI.NumberTheory.Langlands.CuspClosure
-- Also using internal regular-spectrum construction (result, lift, mem)
import all OAI.NumberTheory.Langlands.RegularClosure
import all OAI.NumberTheory.Langlands.SpectralConvention.DictionaryProof
import OAI.NumberTheory.Langlands.RealizationSmooth
import OAI.NumberTheory.Langlands.ReductionClosure
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.NumberTheory.Langlands.Satake.LawClosure

namespace OAI.NumberTheory.Langlands.AEB

open LieTheory.Langlands RepresentationTheory.Langlands

set_option autoImplicit false

open MGL

variable (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n]

/-! ### Centered realizations match embeddings -/

section

open _root_.MeasureTheory RegularProof

attribute [local instance] haveUnipotentDHaar haveAutoApprox

variable {n F}

private lemma matches_realization (π : UCusp F n) (T)
    (hT : SpectralConvention.Embedding π.rep T) : ∃ r, Matches π r T := by
  -- As in SpectralConvention.smooth; keeping the realization.
  obtain ⟨-, d, -, -, hd⟩ := result n F
  obtain ⟨C, hC, E, he⟩ := hd (periodOK n F)
  obtain ⟨L, hL, hm, h⟩ := SpectralConvention.lift he _ T hT
  refine ⟨d.realize L hL hC hm, fun v => ?_⟩
  obtain ⟨ha, ha'⟩ := d.ofFn_realize L hL hC hm v
  obtain ⟨f, hf, hae, hf'⟩ := he.fn ha
  rw [ha', h] at hae
  exact ⟨f, hf, hae, hf'.symm⟩

private lemma matches_embedding (π : UCusp F n) (hc : π.Centered)
    (r : CuspRealization π.rep) :
    ∃ T, SpectralConvention.Embedding π.rep T ∧ Matches π r T := by
  obtain ⟨-, d, -, -, hd⟩ := result n F
  obtain ⟨C, hC, E, he⟩ := hd (periodOK n F)
  have ha (v) : IsAutoL2 (r.form v) :=
    ⟨r.continuous v, fun γ g => r.rational .., r.split_inv hc v, r.memLp v⟩
  obtain ⟨L, hL, h⟩ : ∃ L : π.rep →ₗᵢ[ℂ] d.rep, π.rep.Intertwines d.rep L ∧
      ∀ v, L (π.rep.aVal v) = d.ofFn (r.form v) := by
    apply HilbRep.embedding_of_gram
    · exact π.rep.denseRange_aVal.mono Submodule.subset_span
    · exact fun v w => (r.inner v w).trans (d.inner (ha v) (ha w)).symm
    · intro g v
      exact ⟨π.rep.aρ g v, π.rep.aVal_aρ ..,
        (congrArg d.ofFn (right_form r g v)).symm.trans (d.ofFn_right (ha v) g)⟩
  have hm (x) : L x ∈ C.S := by
    refine π.rep.denseRange_aVal.induction_on x (C.closed.preimage L.continuous) ?_
    exact fun v => (h v).symm ▸ hC.mem (ha v) (r.cusp v)
  refine ⟨E.toLinearIsometry.comp L, ⟨fun g x => ?_, ?_⟩, ?_⟩
  · change E (L _) =ᵐ[spaceMeasure n F] _
    rw [hL]
    exact he.act g (L x)
  · exact fun x => (SpectralConvention.mem he (L x)).mp (hm x)
  · intro v
    obtain ⟨f, hf, hae, hf'⟩ := he.fn (ha v)
    rw [← h] at hae
    exact ⟨f, hf, hae, hf'.symm⟩

end

/-! ### Dictionary -/

variable [HaveHC n F] [HaveBridge n F]

attribute [local instance] hasFiniteVolume haveCuspRealization cuspDecay haveCuspDecomp
  hasFlath Satake.law

section

variable {n F} {K : Subgroup (ArchGL n F)} (hK : MaxCompact K)
  {W : Submodule ℂ (MGL n (Adele F) → ℂ)} (h : HC K W)
include hK h

private theorem centered_model : ∃ (π : UCusp F n) (s : ℂ), Model K W π s ∧ π.Centered := by
  obtain ⟨d⟩ := HaveCuspDecomp.exists_data n F
  obtain ⟨s, hc⟩ := h.center
  obtain ⟨π, m⟩ := Detect.model_of_centered d hK (h.twisted s) hc
  have hu := m.twisted (-s)
  rw [map_map_twist, neg_add_cancel, map_twist_zero] at hu
  refine ⟨_, _, hu, ?_⟩
  rw [← Complex.ofReal_zero] at m
  exact ((m.centered hK).mp hc).1

private theorem model : ∃ (π : UCusp F n) (u : ℝ), Model K W π u := by
  obtain ⟨_, _, m, -⟩ := centered_model hK h
  exact ⟨_, _, m.absorb hK⟩

end

public theorem ofAPI : Dictionary n F where
  std := HaveHC.std
  conjugate := HaveHC.conjugate
  period f hf a b h _ _ := (spectralConvention n F).period f hf.continuous hf.rational a b h
  matches_embedding := matches_embedding
  matches_realization := matches_realization
  spec K hK := {
    model := model hK
    hc := Model.hc hK
    isomorphic := Model.isomorphic hK
    exists_model π _ := by
      obtain ⟨r⟩ := π.exists_realization
      exact ⟨_, r, rfl⟩
    unitarizable := Model.unitarizable hK
    split_unitary := Model.split_unitary hK
    centered := Model.centered hK
    spherical h _ := h.spherical hK
    parameters h _ := h.parameters hK
    vector := Model.vector
    normalized h hc := by
      obtain ⟨π, u, m⟩ := model hK h
      obtain ⟨hπ, rfl⟩ := (m.centered hK).mp hc
      rw [Complex.ofReal_zero] at m
      exact m.normalized hK hπ
    rapid := Model.rapid
    uniform h := by obtain ⟨_, _, m⟩ := model hK h; exact m.uniform
    central h _ hf z := h.weight.value z hf
    dense π := HaveHC.dense hK π.base
    lift π := HaveHC.lift hK π.base
    simple π := HaveHC.simple hK π.base
    realization _ r := ⟨r.form_injective, form_step r⟩
    smooth _ r v := ⟨r.smooth_ofArch v, kFinite_form r v⟩
    centered_model := centered_model hK
    scalar := HC.scalar
  }

end OAI.NumberTheory.Langlands.AEB
