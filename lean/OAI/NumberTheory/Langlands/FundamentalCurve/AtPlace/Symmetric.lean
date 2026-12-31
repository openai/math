module

public import OAI.NumberTheory.Langlands.FieldContact
public import OAI.NumberTheory.Langlands.UnlambdaLemmas

/-!
# Symmetric contact wave on the stabilizer
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open _root_.MeasureTheory TimeGroup Set

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : Place F} (P : Prolong K ι v)

def symmWave : Measure P.D := (unlambda P.fieldContact).comap Subtype.val

omit [HasContact K] in
private lemma emb : MeasurableEmbedding (Subtype.val : P.D → ZF K ι) :=
  MeasurableEmbedding.subtype_coe P.D.isClosed'.measurableSet

lemma map_symmWave :
    (symmWave P).map Subtype.val = unlambda P.fieldContact := by
  rw [symmWave,(emb P).map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_unlambda]
  exact P.good_fieldContact.ae_mem.mono fun x hx => ⟨⟨x,hx⟩,rfl⟩

lemma finite_symmWave : FiniteOffOne (symmWave P) := by
  have hf := P.good_fieldContact.finite.unlambda
  constructor
  · rw [symmWave,(emb P).comap_apply,image_singleton]
    exact hf.zero
  · intro s hs ho
    rw [symmWave,(emb P).comap_apply]
    refine hf.lt_top (hs.image continuous_subtype_val) ?_
    rintro ⟨x,hx,h⟩
    exact ho ((show x = 1 from Subtype.ext h) ▸ hx)

lemma support_symmWave {d : P.D} (hd : d ≠ 1) : d ∈ (symmWave P).support := by
  have h : d.val ∈ (unlambda P.fieldContact).support := by
    have : d.val ∈ P.fieldContact.support :=
      (P.good_fieldContact.support (fun e => hd (Subtype.ext e))).mpr d.prop
    rw [Measure.mem_support_iff_forall] at *
    intro s hs
    apply pos_iff_ne_zero.mpr
    intro hz
    apply (this s hs).ne'
    rw [← lambda_unlambda P.fieldContact]
    exact withDensity_absolutelyContinuous _ _ hz
  rw [← map_symmWave] at h
  have hp : IsProperMap (Subtype.val : P.D → ZF K ι) :=
    P.D.isClosed'.isClosedEmbedding_subtypeVal.isProperMap
  rw [GoodContact.support_map (symmWave P) hp] at h
  obtain ⟨x,hx,he⟩ := h
  exact (show x = d from Subtype.ext he) ▸ hx

instance : SigmaFinite (symmWave P) := (finite_symmWave P).sigmaFinite

lemma conj_symmWave (d : P.D) :
    (symmWave P).map (fun x => d*x*d⁻¹) = symmWave P := by
  apply (emb P).map_injective
  rw [Measure.map_map (emb P).measurable (by fun_prop)]
  let f := fun x => d.val*x*d.val⁻¹
  change Measure.map (f ∘ Subtype.val) _ = _
  rw [← Measure.map_map (show Measurable f from by unfold f; fun_prop)
    (emb P).measurable,map_symmWave,unlambda]
  conv => rhs; rw [← P.good_fieldContact.conj _ d.prop]
  rw [GoodContact.withDensity_map _ (by fun_prop) (by fun_prop)]
  unfold f
  congr 2
  funext x
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
