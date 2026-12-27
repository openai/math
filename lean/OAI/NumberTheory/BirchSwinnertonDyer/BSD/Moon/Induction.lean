module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
# Dévissage by open/closed cuts
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

open Set Topology Land TopologicalSpace

variable {X Y Z : Land}

open Scheme.IdealSheafData in
lemma Land.closed_reduced (X : Land) (s : Closeds X.scm) :
    ∃ (Z : Land) (i : Z ⟶ X), Cl i ∧ AlgebraicGeometry.IsReduced Z.scm ∧
      Set.range i.scm = s := by
  let j := (vanishingIdeal s).subschemeι
  refine ⟨X.over j, arrow j, ?_, ?_, ?_⟩
  · unfold Cl
    rw [arrow_scm]
    infer_instance
  · -- as in OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.reduced_vanishing; repeat to avoid heavy deps
    change AlgebraicGeometry.IsReduced (vanishingIdeal s).subscheme
    rw [AlgebraicGeometry.IsReduced.iff_of_openCover _
      (vanishingIdeal s).subschemeCover.openCover]
    intro V
    change X.scm.affineOpens at V
    change AlgebraicGeometry.IsReduced (Spec (.of (_ ⧸ (vanishingIdeal s).ideal V)))
    apply (affine_isReduced_iff _).mpr
    exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)
  · unfold j
    rw [arrow_scm]
    exact (range_subschemeι (vanishingIdeal s)).trans (by rw [coe_support_vanishingIdeal])

lemma Land.integral_open (X : Land) [Nonempty X.scm] [AlgebraicGeometry.IsReduced X.scm] :
    ∃ (Y : Land) (j : Y ⟶ X), Op j ∧ AlgebraicGeometry.IsIntegral Y.scm := by
  obtain ⟨x⟩ := ‹Nonempty X.scm›
  obtain ⟨s,hs,ne,sub⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _
      (irreducibleComponent_mem_irreducibleComponents x)
  let U : X.scm.Opens := ⟨s,hs⟩
  have : IrreducibleSpace U.toScheme :=
    isIrreducible_iff_irreducibleSpace.mp
      ⟨ne, isIrreducible_irreducibleComponent.2.open_subset hs sub⟩
  exact ⟨X.cut U,X.ι U, X.op_ι _, isIntegral_of_irreducibleSpace_of_isReduced U.toScheme⟩

private def locus (f : Y ⟶ X) : Closeds X.scm :=
  .closure (Set.range f.scm)

private lemma locus_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    locus (g ≫ f) ≤ locus f :=
  closure_mono (by rw [comp_scm]; rintro _ ⟨z,rfl⟩; exact ⟨g.scm z,rfl⟩)

private lemma locus_comp_lt (g : Z ⟶ Y) {f : Y ⟶ X} (hf : Imm f)
    (h : ¬DenseRange g.scm) :
    locus (g ≫ f) < locus f := by
  refine lt_of_le_not_ge (locus_comp ..) fun e => h ?_
  intro y
  rw [f.scm.isEmbedding.isInducing.closure_eq_preimage_closure_image,
    ← Set.range_comp]
  have : f.scm y ∈ closure (Set.range (g ≫ f).scm) :=
    e (subset_closure ⟨y,rfl⟩)
  rw [comp_scm] at this
  exact this

private lemma not_dense {i : Y ⟶ X} {j : Z ⟶ X} (hi : Cl i)
    (hne : Nonempty Z.scm) (r : Set.range i = (Set.range j)ᶜ) :
    ¬DenseRange i.scm := by
  obtain ⟨z⟩ := hne
  obtain ⟨z,-⟩ := Z.top_surjective z
  intro h
  have e := h (j z).top
  rw [i.scm.isClosedEmbedding.isClosed_range.closure_eq, ← hi.ft.mem_range, r] at e
  exact e ⟨z,rfl⟩

/-- Noetherian induction for properties over X stable by open/closed cuts.
Only the integral case need be handled, where one may pass to any
nonempty open and assume all nondense loci good. -/
lemma Land.induct_cuts
    (P : ∀ {Y : Land}, (Y ⟶ X) → Prop)
    (empty : ∀ {Y : Land} (f : Y ⟶ X), Imm f → IsEmpty Y.scm → P f)
    (cut : ∀ {Y U Z : Land} (f : Y ⟶ X), Imm f →
      ∀ (j : U ⟶ Y) (i : Z ⟶ Y), Op j → Cl i → Set.range i = (Set.range j)ᶜ →
        P (j ≫ f) → P (i ≫ f) → P f)
    (step : ∀ {Y : Land} (f : Y ⟶ X), Imm f → AlgebraicGeometry.IsIntegral Y.scm →
      (∀ {Z : Land} (g : Z ⟶ Y), Imm g → ¬DenseRange g.scm → P (g ≫ f)) →
      ∃ (U : Land) (j : U ⟶ Y), Op j ∧ Nonempty U.scm ∧ P (j ≫ f)) :
    P (𝟙 X) := by
  suffices ∀ s : Closeds X.scm, ∀ {Y : Land} (f : Y ⟶ X), Imm f → locus f ≤ s → P f from
    this _ _ (Imm.id _) le_rfl
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    intro Y f hf lef
    obtain ⟨R,r,hr,_,full⟩ := Y.closed_reduced ⊤
    have rng : Set.range r = univ := Set.eq_univ_of_forall fun y =>
      hr.ft.mem_range y |>.mpr (by rw [full]; trivial)
    obtain ⟨E,e,he,eq⟩ := hr.complement
    rw [rng, compl_univ] at eq
    refine cut f hf e r he hr (by rw [rng, eq, compl_empty]) ?_ ?_
    · apply empty _ (he.imm.comp hf)
      refine ⟨fun z => ?_⟩
      obtain ⟨z,-⟩ := E.top_surjective z
      exact (show e z ∈ (∅ : Set Y.Pt) by rw [← eq]; exact ⟨z,rfl⟩)
    have h := hr.imm.comp hf
    cases isEmpty_or_nonempty R.scm
    · exact empty _ h ‹_›
    have lh := (locus_comp r f).trans lef
    obtain ⟨U,j,hj,int⟩ := R.integral_open
    have h' := hj.imm.comp h
    have lh' := (locus_comp j _).trans lh
    obtain ⟨W,k,hk,ne,good⟩ := step _ h' int fun g hg nd =>
      ih _ ((locus_comp_lt _ h' nd).trans_le lh') _ (hg.comp h') le_rfl
    obtain ⟨Z,i,hi,ri⟩ := (hk.comp hj).complement
    refine cut _ h (k ≫ j) i (hk.comp hj) hi ri good ?_
    exact ih _ ((locus_comp_lt _ h (not_dense hi ne ri)).trans_le lh)
      _ (hi.imm.comp h) le_rfl

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
