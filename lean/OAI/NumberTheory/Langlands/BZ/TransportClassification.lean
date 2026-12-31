module

public import OAI.NumberTheory.Langlands.TransportTwist
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.BZ.Heterogeneous
import OAI.NumberTheory.Langlands.BZ.ParabolicRule
import OAI.NumberTheory.Langlands.BZ.ProductList
import OAI.NumberTheory.Langlands.MGL.BinaryMap
import OAI.NumberTheory.Langlands.ParabolicMap
import OAI.NumberTheory.Langlands.SmRep.Pull

/-!
# Compatibility of support and classification with field isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K]
  {L : Type} [NontriviallyNormedField L] (e : ContinuousRingEquiv K L)
  {n a b : ℕ}

lemma Irr.Embeds.transport {x : Irr K} {π : SmRep (MGL n K)} (h : x.Embeds π) :
    (x.transport e).Embeds (transportRep e π) := by
  obtain ⟨rfl,f,hf⟩ := h
  obtain ⟨i⟩ := x.rep_transport e
  exact ⟨rfl,(f.pull _).comp i.toHom,hf.comp i.injective⟩

/-- Componentwise general linear group transport. -/
def pairTransport : MGL a K × MGL b K →ₜ* MGL a L × MGL b L :=
  ContinuousMonoidHom.prodMap (e.mgl (n := a)) (e.mgl (n := b))

variable [LocalFld K] [LocalFld L]

lemma deltaHalf_transport (m : MGL a K × MGL b K) :
    deltaHalf (pairTransport e m) = deltaHalf m := by
  change deltaHalf (e.mgl m.1, e.mgl m.2) = _
  simp only [deltaHalf_apply, ContinuousRingEquiv.det_mgl]
  congr 1 <;> apply Units.ext <;> rw [LocalChar.coe_normPow, LocalChar.coe_normPow]
  all_goals
    simp [ContinuousRingEquiv.modulus_apply]

section

variable (h : a+b=n)

private lemma compat : BlockCompat h h e.mgl (pairTransport e) where
  surj := by
    rintro ⟨x,y⟩
    exact ⟨(e.symm.mgl x,e.symm.mgl y), Prod.ext (e.mgl_mgl_symm x) (e.mgl_mgl_symm y)⟩
  block := MGL.map_block₂ e.toRingHom h
  unip u := by
    constructor
    · intro hu
      rw [← e.mgl_symm_mgl u]
      exact (Blocks.bin a b h).map_mem_unipotent e.symm.toRingHom hu
    · exact (Blocks.bin a b h).map_mem_unipotent e.toRingHom
  delta := deltaHalf_transport e

variable [IsUltrametricDist K] [IsUltrametricDist L]

lemma transportRep_ind (σ : SmRep (MGL a K × MGL b K)) :
    (transportRep e (ind a b h σ)).IsIso (ind a b h (σ.pull (pairTransport e.symm))) :=
  (compat e.symm h).pull_ind σ

lemma transportRep_prodAt (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) :
    (transportRep e (prodAt h π τ)).IsIso (prodAt h (transportRep e π) (transportRep e τ)) :=
  transportRep_ind e h (π.outer τ)

lemma jacquet_transportRep (π : SmRep (MGL n K)) :
    (jacquet a b h (transportRep e π)).IsIso
      ((jacquet a b h π).pull (pairTransport e.symm)) :=
  (compat e.symm h).jacquet_pull π

end

variable [IsUltrametricDist K] [IsUltrametricDist L]

lemma transportRep_induce (l : List (Irr K)) :
    HIso (transportRep e (induce l)) (induce (l.map (Irr.transport e))) := by
  induction l with
  | nil => exact HIso.refl _
  | cons x l ih =>
    exact (HIso.of_isIso (transportRep_prodAt e rfl x.rep (induce l))).trans
      ((HIso.of_isIso (x.rep_transport e).symm).prod ih)

lemma Irr.Embeds.transport_induce {x : Irr K} {l : List (Irr K)} (h : x.Embeds (induce l)) :
    (x.transport e).Embeds (induce (l.map (Irr.transport e))) :=
  ((transportRep_induce e l).embeds_iff _).mp (h.transport e)

lemma Irr.support_transport [SupportTheory K] [SupportTheory L] (x : Irr K) :
    (x.transport e).support = x.support.map (Letter.transport e) := by
  obtain ⟨l,hl,hx⟩ := x.embeds_induce_support
  rw [← hl, Multiset.map_coe, ← occurs_induce_letters_iff]
  have he : (l.map (Letter.transport e)).map Letter.toIrr =
      (l.map Letter.toIrr).map (Irr.transport e) := by
    simp [Function.comp_def, Letter.toIrr_transport]
  rw [he]
  exact (hx.transport_induce e).occurs

section Generic

variable [GenericTheory K] [GenericTheory L]

lemma Irr.transport_ofSupport (m : Multiset (Letter K)) :
    (ofSupport m).transport e = ofSupport (m.map (Letter.transport e)) := by
  rw [eq_ofSupport_iff, support_transport, support_ofSupport]
  exact ⟨(generic_ofSupport m).transport e, rfl⟩

lemma Seg.st_transport (s : Seg K) : (s.transport e).st = s.st.transport e := by
  rw [st_eq_ofSupport, st_eq_ofSupport, Irr.transport_ofSupport, letters_transport,
    Multiset.map_coe]

end Generic

namespace Irr

variable [Classification K] [Classification L]

lemma blocks_transport (x : Irr K) :
    (x.transport e).blocks = x.blocks.map (Seg.transport e) := by
  obtain ⟨l,he,hl,h⟩ := x.hasBlocks
  rw [← he, Multiset.map_coe, ← embeds_induce_st_iff]
  · have he : (l.map (Seg.transport e)).map Seg.st =
        (l.map Seg.st).map (transport e) := by
      simp [Function.comp_def, Seg.st_transport]
    rw [he]
    exact h.transport_induce e
  · simpa only [List.pairwise_map, Seg.exp_transport] using hl

lemma transport_ofBlocks (m : Multiset (Seg K)) :
    (ofBlocks m).transport e = ofBlocks (m.map (Seg.transport e)) := by
  rw [← blocks_eq_iff, blocks_transport, blocks_ofBlocks]

lemma tempered_transport_iff (x : Irr K) : (x.transport e).Tempered ↔ x.Tempered := by
  simp [Tempered, blocks_transport]

lemma Tempered.transport {x : Irr K} (hx : x.Tempered) : (x.transport e).Tempered :=
  (tempered_transport_iff e x).mpr hx

end Irr

end OAI.NumberTheory.Langlands.BZ
