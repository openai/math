module

public import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
public import OAI.AlgebraicGeometry.ZilberPink.AG.QLocal
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import OAI.AlgebraicGeometry.ZilberPink.AG.QTwist
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Openness of étale coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter
variable {X Y ι : Type} [Var X] [Var Y] [Finite ι] {x : X} {e : X → Y} {z : X → ι → ℂ}

lemma EtaleCoord.congr (h : EtaleCoord z x) {z' : X → ι → ℂ} (he : z =ᶠ[znhds x] z') :
    EtaleCoord z' x :=
  ⟨h.smoothPt,h.morphAt.congr he,h.holIsoAt.congr (he.filter_mono nhds_le_znhds)⟩

lemma OpenImm.etaleCoord_iff (he : OpenImm e) {z : Y → ι → ℂ} :
    EtaleCoord (z ∘ e) x ↔ EtaleCoord z (e x) :=
  ⟨fun h => ⟨he.smoothPt_iff.mp h.smoothPt,he.morphAt_comp_iff.mp h.morphAt,
      (he.holIsoAt x).comp_iff.mp h.holIsoAt⟩,
   fun h => ⟨he.smoothPt_iff.mpr h.smoothPt,he.morphAt_comp_iff.mpr h.morphAt,
      (he.holIsoAt x).comp_iff.mpr h.holIsoAt⟩⟩

lemma ZO.etaleCoord_iff {s : Set X} [Fact (ZLC s)] (hs : ZO s) {x : s} :
    EtaleCoord (s.domRestrict z) x ↔ EtaleCoord z x.val :=
  hs.openImm_val.etaleCoord_iff

lemma morph_of_forall_etaleCoord (h : ∀ x, EtaleCoord z x) : Morph z :=
  .of_morphAt (fun x => (h x).morphAt)

lemma Morph.etaleCoord_iff (hz : Morph z) :
    EtaleCoord z x ↔ hz.arrow.hom.EtaleAt (supp x) := by
  have : Smooth (model (ι → ℂ)).π := smooth_pi (fun _ => smooth_complex)
  refine ⟨fun h => hz.etaleAt_of_holIsoAt h.smoothPt (smoothPt _) h.holIsoAt,
    fun h => ⟨?_, hz.morphAt _, hz.holIsoAt_of_etaleAt h⟩⟩
  rw [SmoothPt, ← hz.arrow.over]
  exact h.smoothAt.comp ((model _).π.smoothAt _)

private lemma Morph.isOpen_etaleAt (hz : Morph z) : IsOpen {x | hz.arrow.hom.EtaleAt x} :=
  isOpen_iff_mem_nhds.mpr (fun _ h => Scheme.Hom.EtaleAt.eventually h)

lemma Morph.etale_iff (hz : Morph z) :
    Etale hz.arrow.hom ↔ ∀ x, EtaleCoord z x := by
  simp only [Scheme.Hom.etale_iff_forall_etaleAt,hz.etaleCoord_iff]
  refine ⟨fun h _ => h _, fun h x => ?_⟩
  have k : supp ⁻¹' {x | hz.arrow.hom.EtaleAt x} = univ := eq_univ_of_forall h
  change x ∈ {x | hz.arrow.hom.EtaleAt x}
  rw [← sch_preimage_supp (constr_open hz.isOpen_etaleAt), k,sch_univ]
  trivial

lemma EtaleCoord.eventually (h : EtaleCoord z x) : ∀ᶠ y in znhds x, EtaleCoord z y := by
  obtain ⟨s,hs,hx,hz⟩ := h.morphAt
  have : Fact (ZLC s) := ⟨hs.zlc⟩
  let a : s := ⟨x,hx⟩
  have ho : ZO {x | EtaleCoord (s.domRestrict z) x} := by
    simp only [hz.etaleCoord_iff]
    exact ⟨_,hz.isOpen_etaleAt,rfl⟩
  change ∀ᶠ y in znhds a.val, _
  rw [← hs.openImm_val.map_znhds,eventually_map]
  simp only [← hs.etaleCoord_iff]
  exact ho.mem_znhds (hs.etaleCoord_iff.mpr h)

lemma zo_etaleCoord : ZO {x | EtaleCoord z x} :=
  @isOpen_iff_mem_nhds _ (zar X) _ |>.mpr fun _ hx => EtaleCoord.eventually hx

variable [QForm X]

lemma QMorph.etale_iff (hz : QMorph z) :
    Etale hz.arrow.hom ↔ ∀ x, EtaleCoord z x :=
  (hz.arrow_property_iff @Etale).trans hz.morph.etale_iff

lemma QMorph.defined_etaleCoord (hz : QMorph z) : Defined {x | EtaleCoord z x} := by
  simp only [hz.morph.etaleCoord_iff]
  intro σ x hx
  apply Scheme.Hom.EtaleAt.baseChange (hz.twist_comm σ).pb
  rwa [twistCart_supp]

lemma EtaleCoord.qconj (h : EtaleCoord z x) (hz : QMorphAt z x) (σ : QGal) :
    EtaleCoord z (qconj σ x) := by
  let s := {x | QMorphAt z x}
  have hs : ZO s := zo_qmorphAt
  have : Fact (ZLC s) := ⟨hs.zlc⟩
  have : Fact (Defined s) := ⟨defined_qmorphAt⟩
  have m : QMorph (s.domRestrict z) := qmorph_restrict (fun _ k => k)
  let a : s := ⟨x,hz⟩
  change EtaleCoord z (AG.qconj σ a.val)
  rw [← qconj_val, ← hs.etaleCoord_iff]
  exact m.defined_etaleCoord σ (hs.etaleCoord_iff.mpr h)

lemma EtaleCoord.eventually_q (h : EtaleCoord z x) (hz : QMorphAt z x) :
    ∀ᶠ y in qnhds x, EtaleCoord z y :=
  mem_qnhds.mpr ⟨_ ∩ {x | QMorphAt z x}, inter_subset_left,
    zo_etaleCoord.inter zo_qmorphAt,
    fun σ _ k => ⟨EtaleCoord.qconj k.1 k.2 σ, QMorphAt.qconj k.2 σ⟩, h,hz⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
