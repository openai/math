module

public import OAI.NumberTheory.Langlands.AG.NormalDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed
import OAI.NumberTheory.Langlands.AG.NormalAux.SmoothAlgebra
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Reduced

/-!
# Normality: basic properties
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {f : X ⟶ Y}

namespace NormalP

open Langlands

lemma local_of (h : ∀ p : X.Pt, ∃ (Y : Space k) (f : Y ⟶ X),
    Etale f ∧ p ∈ Set.range (ptMap f) ∧ NormalP Y) : NormalP X := by
  intro p
  obtain ⟨Y, f, hf, ⟨y, rfl⟩, hn⟩ := h p
  obtain ⟨A, g, h1, h2, hg, x, rfl⟩ := hn y
  exact ⟨A, g ≫ f, h1, h2, hg.comp hf, x, (ptMap_comp ..)⟩

lemma descend (hn : NormalP X) (hf : Etale f) (hs : Function.Surjective (ptMap f)) :
    NormalP Y :=
  local_of fun p => ⟨X, f, hf, hs p, hn⟩

lemma spec (A : CommAlgCat.{0} k) [IsDomain A] [IsIntegrallyClosed A] :
    NormalP (Spec A) :=
  fun p => ⟨A, 𝟙 _, inferInstance, inferInstance, (OpenImm.of_isIso _).etale, p, ptMap_id _⟩

private lemma smooth_spec [IsDomain A] [IsIntegrallyClosed A]
    {f : X ⟶ Spec A} (hf : Smooth f) : NormalP X := by
  have := hf.representable.scheme
  intro p
  obtain ⟨B, x, hx, q, rfl⟩ := IsScheme.exists_chart p
  let φ : A ⟶ B := f.app x
  let : Algebra A B := φ.hom.toRingHom.toAlgebra
  have : Algebra.Smooth A B := hf.onCharts x hx
  obtain ⟨s, t, hd, hn, r, rfl⟩ := NormalAux.smooth A B q
  change AwayAlg s at t
  have hc := (hx.away s).away t
  refine ⟨AwayAlg t, _, hd, hn, OpenImm.etale hc, ?_⟩
  rw [range_ptMap_ofPoint]
  exact ⟨r, (point_map ..).trans (point_map ..)⟩

lemma smooth (hn : NormalP Y) (hf : Smooth f) : NormalP X := by
  refine local_of fun p => ?_
  obtain ⟨A, g, _, _, hg, q, e⟩ := hn (ptMap f p)
  have s := pb.isPullback f g
  obtain ⟨r, hr, -⟩ := s.exists_pt p q e.symm
  exact ⟨_, _, hg.base s.flip, ⟨r, hr⟩, smooth_spec (hf.base s)⟩

lemma etale (hn : NormalP Y) (hf : Etale f) : NormalP X :=
  hn.smooth hf.smooth

lemma openImm (hn : NormalP Y) (hf : OpenImm f) : NormalP X :=
  hn.etale hf.etale

lemma of_iso (e : X ≅ Y) (hn : NormalP Y) : NormalP X :=
  hn.openImm (OpenImm.of_isIso e.hom)


lemma pt (k : Type) [Field k] : NormalP (Space.pt k) :=
  of_iso (ptIso k) (@spec _ _ _ (inferInstanceAs (IsDomain k))
    (inferInstanceAs (IsIntegrallyClosed k)))

lemma cover (hn : NormalP X) :
    ∃ (A : X.Pt → CommAlgCat.{0} k) (f : ∀ i, Spec (A i) ⟶ X),
      (∀ i, IsDomain (A i)) ∧ (∀ i, IsIntegrallyClosed (A i)) ∧
      (∀ i, Etale (f i)) ∧ FpqcJoint f := by
  choose A f hd hc he hs using hn
  exact ⟨A, f, hd, hc, he, FpqcJoint.of_flat_lfp (fun i => (he i).smooth.flat)
    (fun i => (he i).smooth.locallyFinitePresentation) fun p => ⟨p, hs p⟩⟩

lemma reduced (hn : NormalP X) : Reduced X := by
  obtain ⟨B, f, hB, -, -, hs⟩ := hn.cover
  intro A x
  refine (mem_red x).mpr ((hs x).mono ?_)
  rintro C φ ⟨i, y, e⟩
  exact ⟨B i, inferInstance, (f i).app (𝟙 _), fun _ => trivial, y, by
    erw [← (f i).naturality, Spec_map, Category.id_comp, e]⟩

lemma exists_preirreducible (hn : NormalP X) (p : X.Pt) :
    ∃ s : Set X.Pt, IsOpen s ∧ p ∈ s ∧ IsPreirreducible s := by
  obtain ⟨A, f, _, -, hf, hp⟩ := hn p
  have := (ptSpec A).isOpenEmbedding.preirreducibleSpace
  refine ⟨_, (hf.smooth.flat.isOpenMap hf.smooth.locallyFinitePresentation).isOpen_range, hp, ?_⟩
  rw [← Set.image_univ]
  exact PreirreducibleSpace.isPreirreducible_univ.image _ (continuous_ptMap _).continuousOn

lemma isOpen_closure (hn : NormalP X) {u : Set X.Pt} (hu : IsOpen u) :
    IsOpen (closure u) := by
  refine isOpen_iff_forall_mem_open.mpr fun p hp => ?_
  obtain ⟨s, hs, hp', hi⟩ := hn.exists_preirreducible p
  refine ⟨s, fun q hq => mem_closure_iff.mpr fun t ht hqt => ?_, hs, hp'⟩
  obtain ⟨x, -, hx⟩ := hi _ _ ht hu ⟨q, hq, hqt⟩ (mem_closure_iff.mp hp _ hs hp')
  exact ⟨x, hx⟩

lemma preirreducible (hn : NormalP X) (hc : PreconnectedSpace X.Pt) :
    PreirreducibleSpace X.Pt := by
  refine (preirreducibleSpace_iff_open_dense _).mpr fun _ hu he => dense_iff_closure_eq.mpr ?_
  exact IsClopen.eq_univ ⟨isClosed_closure, hn.isOpen_closure hu⟩ he.closure

lemma irreducible (hn : NormalP X) (hc : ConnectedSpace X.Pt) :
    IrreducibleSpace X.Pt where
  toPreirreducibleSpace := hn.preirreducible hc.toPreconnectedSpace
  toNonempty := inferInstance

lemma domain (hn : NormalP (Spec A)) (hc : ConnectedSpace (Spec A).Pt) :
    IsDomain A := by
  have := hn.irreducible hc
  have := (isChart_id A).isReduced hn.reduced
  have h := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
    ((ptSpec A).surjective.irreducibleSpace (ptSpec A).continuous)
  rw [nilradical_eq_zero] at h
  exact @IsDomain.of_bot_isPrime _ _ h

lemma integrallyClosed [IsDomain A] (hn : NormalP (Spec A)) : IsIntegrallyClosed A := by
  apply NormalAux.descend
  intro p
  obtain ⟨B, f, hB, hc, hf, q, e⟩ := hn ((ptSpec A).symm p)
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = f := ⟨_, ofPoint_app_id f⟩
  refine ⟨B, inferInstance, φ.hom.toRingHom, hf.smooth.flat.spec, hB, hc, ptSpec _ q, ?_⟩
  change primeMap φ _ = p
  rw [← ptSpec_ptMap, e]
  exact Homeomorph.apply_symm_apply ..

lemma exists_chart_subset (hn : NormalP X) [IsScheme X]
    {s : Set X.Pt} (hs : IsOpen s) {p : X.Pt} (hp : p ∈ s) :
    ∃ (A : CommAlgCat.{0} k) (x : X A), IsChart x ∧ IsDomain A ∧ IsIntegrallyClosed A ∧
      p ∈ Set.range (point x) ∧ Set.range (point x) ⊆ s := by
  obtain ⟨t, ht, hp', hi⟩ := hn.exists_preirreducible p
  obtain ⟨A, x, hx, hm, hsub⟩ := IsScheme.exists_chart_subset (hs.inter ht) (show p ∈ _ from ⟨hp, hp'⟩)
  have hi' := hi.preimage hx.pt
  rw [show ptMap (ofPoint x) ⁻¹' t = Set.univ from Set.eq_univ_of_forall (fun p =>
    (hsub ((range_ptMap_ofPoint _).le ⟨p, rfl⟩)).2)] at hi'
  have : PreirreducibleSpace (Spec A).Pt := ⟨hi'⟩
  obtain ⟨q, -⟩ := (range_ptMap_ofPoint _).ge hm
  have : ConnectedSpace (Spec A).Pt := { toNonempty := ⟨q⟩ }
  have hn' := hn.openImm hx
  have := hn'.domain this
  exact ⟨A, x, hx, this, hn'.integrallyClosed, hm, hsub.trans Set.inter_subset_left⟩

lemma exists_chart (hn : NormalP X) [IsScheme X] (p : X.Pt) :
    ∃ (A : CommAlgCat.{0} k) (x : X A), IsChart x ∧ IsDomain A ∧ IsIntegrallyClosed A ∧
      p ∈ Set.range (point x) := by
  obtain ⟨A, x, hx, hd, hc, hm, -⟩ := hn.exists_chart_subset isOpen_univ (Set.mem_univ p)
  exact ⟨A, x, hx, hd, hc, hm⟩

end NormalP

end OAI.NumberTheory.Langlands.AG
