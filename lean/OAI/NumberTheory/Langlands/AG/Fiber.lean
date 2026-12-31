module

public import OAI.NumberTheory.Langlands.AG.StalkResidue

/-!
# Fibers as topological subspaces
-/

@[expose] public section
noncomputable section

open CategoryTheory Topology

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}


lemma ptEmbedding_of_param (i : Z ⟶ X) [Mono i]
    (h : ∀ z : Z.Pt, ∃ (U : Set X.Pt), IsOpen U ∧ ptMap i z ∈ U ∧
      ∃ (A : _) (s : Z A), IsEmbedding (ptMap i ∘ point s) ∧
        ptMap i ⁻¹' U ⊆ Set.range (point s)) :
    IsEmbedding (ptMap i) := by
  refine ⟨isInducing_iff_nhds.mpr fun z => le_antisymm
    (Filter.map_le_iff_le_comap.mp ((continuous_ptMap i).continuousAt)) ?_, injective_ptMap i⟩
  obtain ⟨U, o, zu, A, s, hs, e⟩ := h z
  obtain ⟨p, rfl⟩ := @e z zu
  intro V hV
  have h₁ : point s ⁻¹' V ∈ 𝓝 p := (continuous_point s).continuousAt hV
  rw [isInducing_iff_nhds.mp hs.isInducing p] at h₁
  obtain ⟨W, hW, h⟩ := h₁
  refine ⟨U ∩ W, Filter.inter_mem (o.mem_nhds zu) hW, ?_⟩
  intro y hy
  obtain ⟨q, rfl⟩ := e hy.1
  exact @h q hy.2

/-- Locally, S is parametrized by an embedding of an affine. -/
def LocalParams (S : Set X.Pt) : Prop :=
  ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧
    ∃ (A : _) (s : X A), IsEmbedding (point s) ∧ Set.range (point s) = U ∩ S

open PrimeSpectrum in
lemma affine_reduced_locus (S : Set (PrimeSpectrum A)) (h : IsClosed S) :
    ∃ (B : _) (φ : A ⟶ B), IsReduced B ∧ IsEmbedding (primeMap φ) ∧
      Set.range (primeMap φ) = S ∧ Function.Surjective φ := by
  let I := vanishingIdeal S
  let π := Ideal.Quotient.mk I
  refine ⟨_, CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I),
    (I.isRadical_iff_quotient_reduced).mp (isRadical_vanishingIdeal S),
    (isClosedEmbedding_comap_of_surjective _ π Ideal.Quotient.mk_surjective).isEmbedding,
    ?_, Ideal.Quotient.mk_surjective⟩
  change Set.range (comap π) = S
  unfold π I
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      zeroLocus_vanishingIdeal_eq_closure, h.closure_eq]

/-- Restrict an affine parametrization using an embedding of spectra. -/
private lemma restrict_param {s : X A} (hs : IsEmbedding (point s))
    (φ : A ⟶ B) (hφ : IsEmbedding (primeMap φ)) (T : Set X.Pt)
    (e : Set.range (primeMap φ) = point s ⁻¹' T) :
    IsEmbedding (point (X.map φ s)) ∧
    Set.range (point (X.map φ s)) = Set.range (point s) ∩ T := by
  have he : point (X.map φ s) = point s ∘ primeMap φ := funext (point_map φ s)
  rw [he]
  exact ⟨hs.comp hφ, by rw [Set.range_comp, e, Set.image_preimage_eq_inter_range, Set.inter_comm]⟩

/-- Parametrizable locus cut out further by a closed condition yields a
topological embedding for any representing monomorphism (reduced tests suffice). -/
lemma LocalParams.embedding {S : Set X.Pt} (h : LocalParams S)
    (i : Z ⟶ X) [Mono i] {T : Set X.Pt} (hc : IsClosed T)
    (hi : ∀ z, ptMap i z ∈ S ∩ T)
    (lift : ∀ {B : CommAlgCat.{0} k} [IsReduced B] (t : X B), (∀ q, point t q ∈ S ∩ T) →
      ∃ t', i.app t' = t) :
    IsEmbedding (ptMap i) := by
  apply ptEmbedding_of_param
  intro z
  obtain ⟨U, o, zu, A, s, hs, e⟩ := h _ (hi z).1
  obtain ⟨B, φ, red, emp, ep, _⟩ :=
    affine_reduced_locus _ (hc.preimage (continuous_point s))
  obtain ⟨ht, et⟩ := restrict_param hs φ emp T ep
  rw [e, Set.inter_assoc] at et
  have hsub : Set.range (point (X.map φ s)) ⊆ S ∩ T := by rw [et]; exact Set.inter_subset_right
  obtain ⟨t, eq⟩ := lift _ (fun q => hsub (Set.mem_range_self q))
  have e' : point (X.map φ s) = ptMap i ∘ point t := by rw [← eq]; rfl
  rw [e'] at ht et
  refine ⟨U, o, zu, B, t, ht, ?_⟩
  intro z' h'
  obtain ⟨p, ep⟩ : ptMap i z' ∈ Set.range (ptMap i ∘ point t) := by
    rw [et]; exact ⟨h', hi z'⟩
  exact ⟨p, injective_ptMap i ep⟩

lemma chart_ptEmbedding {s : X A} (hs : IsChart s) : IsEmbedding (point s) := by
  have e : point s = ptMap (ofPoint s) ∘ (ptSpec _).symm :=
    funext fun p => by rw [Function.comp_apply, ptMap_ofPoint, Homeomorph.apply_symm_apply]
  rw [e]
  exact hs.pt.isEmbedding.comp (ptSpec _).symm.isEmbedding

/-- Given a target chart and a point of source living above it, take a source
chart mapping into it. -/
lemma chartAbove [IsScheme X] (f : X ⟶ Y) {t : Y A} (ht : IsChart t)
    (x : X.Pt) (hx : ptMap f x ∈ Set.range (point t)) :
    ∃ (B : _) (s : X B), IsChart s ∧ x ∈ Set.range (point s) ∧
      ∃ φ, Y.map φ t = f.app s := by
  obtain ⟨C, c, hc, p, rfl⟩ := IsScheme.exists_chart x
  rw [ptMap_point, ← range_ptMap_ofPoint] at hx
  obtain ⟨a, ha, φ, e⟩ := (ht.near hx).exists_away
  obtain ⟨q, eq⟩ := exists_primeMap_toAway ha
  refine ⟨_, X.map (toAway a) c, ?_, ⟨q, by rw [point_map, eq]⟩, φ,
    e.trans (f.naturality _ _).symm⟩
  have w : ofPoint (X.map (toAway a) c) = Spec.map (toAway a) ≫ ofPoint c := by
    ext R ψ; exact (X.map_comp (toAway a) ψ c).symm
  rw [IsChart, w]
  exact (openImm_toAway a).comp hc

section
variable [IsScheme X] [IsScheme Y]

lemma localParams_generizations (f : X ⟶ Y) (y : Y.Pt) :
    LocalParams (ptMap f ⁻¹' Set.Iic y) := by
  obtain ⟨A, t, ht, p, rfl⟩ := IsScheme.exists_chart y
  intro x hx
  obtain ⟨B, s, hs, ex, φ, e⟩ :=
    chartAbove f ht x (Specializes.mem_open hx ht.isOpen_range (Set.mem_range_self p))
  let S := p.asIdeal.primeCompl.map φ.hom
  refine ⟨Set.range (point s), hs.isOpen_range, ex, _, X.map (toLoc S) s,
    restrict_param (chart_ptEmbedding hs) (toLoc S)
      (PrimeSpectrum.localization_comap_isEmbedding (LocAlg S) S) _ ?_⟩
  have er : Set.range (primeMap (toLoc S)) =
      {q | Disjoint (S : Set B) (q.asIdeal : Set B)} :=
    PrimeSpectrum.localization_comap_range (LocAlg S) S
  rw [er]
  ext q
  rw [Set.mem_preimage, Set.mem_preimage, ptMap_point, ← e, point_map,
    Set.mem_Iic, Pt.le_iff, (chart_ptEmbedding ht).isInducing.specializes_iff,
    ← PrimeSpectrum.le_iff_specializes]
  rw [Set.mem_ofPred_eq, Set.disjoint_left]
  constructor
  · intro h a ha
    by_contra ne
    exact h ⟨a, ne, rfl⟩ ha
  · rintro h _ ⟨a, ha, rfl⟩ hqa
    exact ha (h hqa)

private lemma scheme_antisymm {x y : Y.Pt} (h : x ≤ y) (h' : y ≤ x) : x = y := by
  obtain ⟨A, t, ht, q, rfl⟩ := IsScheme.exists_chart y
  obtain ⟨p, rfl⟩ := Specializes.mem_open h ht.isOpen_range (Set.mem_range_self q)
  have hi := (chart_ptEmbedding ht).isInducing
  exact congrArg (point t) (Specializes.antisymm
    (hi.specializes_iff.mp h) (hi.specializes_iff.mp h')).eq

lemma stalk_embedding {f : X ⟶ Y} {y : Y.Pt}
    {i : Z ⟶ X} {j : Z ⟶ Spec (stalk y)} (sq : IsPullback i j f (ofStalk y)) :
    IsEmbedding (ptMap i) := by
  have := sq.mono_fst_of_mono
  apply (localParams_generizations f y).embedding i isClosed_univ
  · intro z
    exact ⟨show ptMap f _ ≤ y from by rw [sq.pt_comm]; exact ptMap_ofStalk_le .., trivial⟩
  intro B _ t h
  obtain ⟨φ, e⟩ := (isStalk y).lift (f.app t) (fun p => (h p).1)
  obtain ⟨t', ht, _⟩ := sq.exists_app t φ e.symm
  exact ⟨t', ht⟩

lemma residue_embedding {f : X ⟶ Y} {y : Y.Pt}
    {i : Z ⟶ X} {j : Z ⟶ Spec (residue y)} (sq : IsPullback i j f (ofResidue y)) :
    IsEmbedding (ptMap i) := by
  have := sq.mono_fst_of_mono
  apply (localParams_generizations f y).embedding i
    ((isClosed_closure (s := {y})).preimage (continuous_ptMap f))
  · intro z
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, sq.pt_comm, ptMap_ofResidue]
    exact ⟨show y ≤ y from le_rfl, subset_closure (Set.mem_singleton _)⟩
  intro B _ t h
  obtain ⟨φ, e⟩ := residue_lift y (f.app t)
    (fun p => scheme_antisymm (h p).1 (pt_le_iff.mpr (h p).2))
  obtain ⟨t', ht, _⟩ := sq.exists_app t φ e.symm
  exact ⟨t', ht⟩

end

/-- Scheme-theoretic fiber. -/
abbrev fiber (f : X ⟶ Y) (y : Y.Pt) : Space k :=
  pb f (ofResidue y)

namespace fiber

variable (f : X ⟶ Y) (y : Y.Pt)

/-- Inclusion of the fiber. -/
def ι : fiber f y ⟶ X := pb.fst _ _

/-- Projection to the residue field. -/
def proj : fiber f y ⟶ Spec (residue y) := pb.snd _ _

lemma isPullback : IsPullback (ι f y) (proj f y) f (ofResidue y) :=
  pb.isPullback _ _

@[simp] lemma maps (z : (fiber f y).Pt) :
    ptMap f (ptMap (ι f y) z) = y := by
  rw [(isPullback f y).pt_comm, ptMap_ofResidue]

lemma exists_pt (x : X.Pt) (h : ptMap f x = y) :
    ∃ z, ptMap (ι f y) z = x := by
  obtain ⟨z, e, _⟩ := (isPullback f y).exists_pt x ((ptSpec _).symm ⊥)
    (by rw [h, ptMap_ofResidue])
  exact ⟨z, e⟩

instance [IsScheme Y] : Mono (ι f y) := (isPullback f y).mono_fst_of_mono

lemma embedding [IsScheme X] [IsScheme Y] : IsEmbedding (ptMap (ι f y)) :=
  residue_embedding (isPullback f y)

end fiber

end OAI.NumberTheory.Langlands.AG
