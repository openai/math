module

public import OAI.NumberTheory.Langlands.AG.LinearProjection
public import OAI.NumberTheory.Langlands.AG.AmpleAbsolute
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Locally
public import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# More consequences of projective embeddings
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space QC

/-- Projective space inputs to embeddings. -/
class ProperProj (k : Type) [CommRing k] : Prop where
  proper (Y : Space k) (ι : Type) [Finite ι] : Proper (ProjSpace.π Y ι)
  coord (Y : Space k) {ι : Type} [Finite ι] (i : ι) :
    Affine ((ProjSpace.coord Y i).away.ι ≫ ProjSpace.π _ _)

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X}

lemma RelAmple.of_affine_cover (hr : Representable f) (hq : QuasiCompact f)
    (hc : ∀ p : X.Pt, ∃ s : L.sheaf.Sec, p ∈ s.nonvanishing ∧ Affine (s.away.ι ≫ f)) :
    RelAmple f L := by
  intro U V i g j sq hv
  have := hv.scheme
  refine Pic.isAmple_cls.mp ⟨(hr.base sq).scheme,
    ((hq.base sq).isQuasiCompact hv.isQuasiCompact).compact, fun p => ?_⟩
  obtain ⟨s, hp, ha⟩ := hc (ptMap i p)
  let t := pb.isPullback i s.away.ι
  refine ⟨ptMap i ⁻¹' s.nonvanishing, (Pic.cut_cls.mpr ⟨s.pull i,
    s.nonvanishing_pull L.isLine.isBundle i⟩).pCut, hp, ?_⟩
  have he : Set.range (ptMap (pb.fst i s.away.ι)) = ptMap i ⁻¹' s.nonvanishing :=
    t.range_ptMap.trans (congrArg _ (range_ptMap_onSet _))
  rw [← he, AffineLocus.range ((Sec.awayOpenImm s).pb_fst _)]
  exact (ha.base (t.flip.paste_vert sq)).isAffine hv

variable [ProperProj k]

lemma ProperProj.facts : ProjFacts k where
  representable Y ι _ := (proper Y ι).finiteType.locallyFiniteType.representable
  separated Y ι _ := (proper Y ι).separated
  coord hy _ _ i := (coord _ i).isAffine hy

lemma proper_relAmple (Y : Space k) (ι : Type) [Finite ι] :
    RelAmple (ProjSpace.π Y ι) (ProjSpace.O1 Y ι) := by
  let h := (ProperProj.proper Y ι).finiteType
  have hg : Generates (fun i : ι => ProjSpace.coord Y i) := fun _ x => ProjSpace.span_coord x
  refine .of_affine_cover h.locallyFiniteType.representable h.quasiCompact fun p => ?_
  obtain ⟨i, hi⟩ := hg.exists_nonvanishing p
  exact ⟨_, hi, ProperProj.coord Y i⟩

lemma veryAmple_rel [AmpleAPI] (h : VeryAmple f L) : RelAmple f L := by
  obtain ⟨d, i, hi, hq, rfl, ⟨e⟩⟩ := h.exists_immersion
  exact ((proper_relAmple Y _).pull (hi.quasiAffine hq)).of_iso e

variable {ι κ : Type} [Finite ι] [Finite κ] {s : ι → L.sheaf.Sec}

lemma embeds_of_span (h : Embeds f L s) {t : κ → L.sheaf.Sec}
    (hst : ∀ i, s i ∈ Submodule.span k (Set.range t)) :
    Embeds f L t := by
  have hp := ProperProj.proper Y ι
  have hp' := ProperProj.proper Y κ
  refine ⟨h.generates.of_span hst, ?_, ?_⟩
  · obtain ⟨V, a, b, p, hb, hab, hp, hap⟩ := ProjSpace.linear_projection f h.generates hst
    have hs : Separated (p ≫ ProjSpace.π _ _) :=
      hp.symm ▸ hb.immersion.separated.comp hp'.separated
    have him : Immersion (a ≫ p) := hap.symm ▸ h.immersion
    rw [← hab]
    exact (him.of_comp hs.of_comp).comp hb.immersion
  · exact QuasiCompact.of_comp (g := ProjSpace.π _ _)
      (show QuasiCompact f from h.quasiCompact.comp hp.finiteType.quasiCompact)
      hp'.separated.quasiSeparated

lemma veryAmple_embeds (h : Embeds f L s) : VeryAmple f L := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨n, s ∘ e.symm, embeds_of_span h fun i =>
    Submodule.subset_span ⟨e i, congrArg s (e.symm_apply_apply _)⟩⟩

lemma embeds_closed [TargetLocal (k := k) ClosedImm]
    (h : Embeds f L s) (hf : UniversallyClosed f) :
    ClosedImm (ProjSpace.lift f L s h.generates) :=
  h.immersion.closedImm
    (UniversallyClosed.of_comp hf (ProperProj.proper Y ι).separated).isClosed_range

omit [ProperProj k] in
lemma Immersion.locally_finite_type (h : Immersion f) : LocallyFiniteType f := by
  obtain ⟨_, i, j, hi, hj, rfl⟩ := h
  refine Locally.comp ⟨hi.representable, ?_⟩ (hj.locally _)
  intro A T a b c sq
  obtain ⟨B, ⟨e⟩⟩ := hi.affine sq
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.hom ≫ b)
  have hc : ClosedImm (Spec.map φ) :=
    hφ.symm ▸ (ClosedImm.of_isIso _).comp (hi.base sq)
  have hon : OnCharts k RingHom.FiniteType (Spec.map φ) :=
    .of_spec (RingHom.FiniteType.of_surjective _ hc.spec)
  simpa only [hφ, Iso.inv_hom_id_assoc] using hon.restrict (.of_isIso e.inv)

lemma veryAmple_ft (h : VeryAmple f L) : FiniteType f := by
  obtain ⟨d, i, hi, hq, rfl, _⟩ := h.exists_immersion
  let hp := (ProperProj.proper Y (Fin d)).finiteType
  exact ⟨hi.locally_finite_type.comp hp.locallyFiniteType, hq.comp hp.quasiCompact⟩

lemma projMap_closed [AmpleAPI] {i : X ⟶ ProjSpace Y ι}
    (hi : ClosedImm i) : ProjMap (i ≫ ProjSpace.π _ _) := by
  let hp := ProperProj.proper Y ι
  have hv := veryAmple_embeds (immersion_embeds hi.immersion hi.affine.quasiCompact)
  have ha := veryAmple_rel hv
  exact ⟨⟨veryAmple_ft hv, ha.separated, hi.universallyClosed.comp hp.universallyClosed⟩, _, ha⟩

end OAI.NumberTheory.Langlands.AG
