module

public import OAI.NumberTheory.Langlands.AG.OpenDefs
public import OAI.NumberTheory.Langlands.AG.SpaceNear
public import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Open immersions
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open Space Topology
variable {X Y Z P : Space k}

namespace Space

lemma pt_isOpen_iff_near (S : Set X.Pt) :
    IsOpen S ↔ ∀ ⦃A⦄ (x : X A) p, point x p ∈ S →
      Near p (fun φ => ∀ q, point (X.map φ x) q ∈ S) := by
  rw [pt_isOpen]
  simp only [point_map]
  refine ⟨fun h _ x _ hx => .of_open (h x) hx (fun _ h => h), fun h _ x => ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨s,hs,h⟩ := h x p hp
  refine ⟨PrimeSpectrum.basicOpen s, ?_, (PrimeSpectrum.basicOpen s).isOpen, hs⟩
  intro q hq
  obtain ⟨r,rfl⟩ := exists_primeMap_toAway (show s ∉ q.asIdeal from hq)
  exact h _ (isUnit_toAway s) r

lemma app_injective (f : X ⟶ Y) [h : Mono f] :
    Function.Injective (f.app : X A → Y A) :=
  (Space.mono_iff_injective _).mp h _

lemma ptMap_comp' (f : X ⟶ Y) (g : Y ⟶ Z) :
    ptMap (f ≫ g) = ptMap g ∘ ptMap f :=
  funext (ptMap_comp _ _)


lemma exists_lift_of_mono (f : X ⟶ Y) [Mono f] (g : Z ⟶ Y)
    (h : ∀ {A} (z : Z A), ∃ x, f.app x = g.app z) :
    ∃ a : Z ⟶ X, a ≫ f = g := by
  choose F hF using @h
  refine ⟨⟨F, ?_⟩, hom_ext @hF⟩
  intro _ _ φ z
  apply app_injective f
  rw [hF, f.naturality, hF, g.naturality]

@[simp]
lemma range_ptMap_onSet (S : Set X.Pt) :
    Set.range (ptMap (X.onSet S).ι) = S := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    cases t with | point A t p => exact t.property p
  · induction x using Pt.inductionField with | point K x =>
    intro hx
    exact ⟨point (X := (X.onSet S).space) ⟨x,fun p => by rwa [Subsingleton.elim p ⊥]⟩ ⊥, rfl⟩

lemma openImm_onSet {S : Set X.Pt} (h : IsOpen S) : OpenImm (X.onSet S).ι where
  mono := inferInstance
  isOpen := by rwa [range_ptMap_onSet]
  exists_lift_point y hy := by
    rw [range_ptMap_onSet] at hy
    exact ⟨⟨y,hy⟩, rfl⟩

end Space

namespace OpenImm

open Langlands

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma injective (hf : OpenImm f) : Function.Injective (ptMap f) :=
  letI := hf.mono
  injective_ptMap f


lemma near (hf : OpenImm f) {y : Y A} {p} (h : point y p ∈ Set.range (ptMap f)) :
    Near p (fun φ => ∃ x, f.app x = Y.map φ y) :=
  ((pt_isOpen_iff_near _).mp hf.isOpen y p h).mono fun _ => hf.exists_lift_point _

lemma isOpenMap (hf : OpenImm f) : IsOpenMap (ptMap f) := by
  intro S hS
  rw [pt_isOpen_iff_near]
  rintro A y p ⟨t,ht,e⟩
  apply (hf.near ⟨_,e⟩).bind
  rintro B φ q rfl ⟨x,hx⟩
  have eq : point x q = t := hf.injective (by rw [ptMap_point, hx, point_map, e])
  refine ((pt_isOpen_iff_near _).mp hS x q (by rwa [eq])).mono fun ψ hψ r => ⟨_,hψ r,?_⟩
  rw [ptMap_point, f.naturality, hx, map_comp]

lemma pt (hf : OpenImm f) : IsOpenEmbedding (ptMap f) :=
  .of_continuous_injective_isOpenMap (continuous_ptMap f) hf.injective hf.isOpenMap

lemma exists_lift (hf : OpenImm f) (a : Z ⟶ Y)
    (h : Set.range (ptMap a) ⊆ Set.range (ptMap f)) :
    ∃ b : Z ⟶ X, b ≫ f = a :=
  letI := hf.mono
  exists_lift_of_mono f a (fun z => hf.exists_lift_point _ fun p => h ⟨point z p,rfl⟩)

/-- Lift a morphism through an open immersion. -/
def lift (hf : OpenImm f) (a : Z ⟶ Y)
    (h : Set.range (ptMap a) ⊆ Set.range (ptMap f)) : Z ⟶ X :=
  (hf.exists_lift a h).choose


@[reassoc (attr := simp)]
lemma lift_fac (hf : OpenImm f) (a : Z ⟶ Y) (h) : hf.lift a h ≫ f = a :=
  (hf.exists_lift a h).choose_spec

@[simp] lemma lift_fac_app (hf : OpenImm f) (a : Z ⟶ Y) (h) (z : Z A) :
    f.app ((hf.lift a h).app z) = a.app z :=
  congrArg (·.app z) (hf.lift_fac a h)

lemma comp (hf : OpenImm f) (hg : OpenImm g) : OpenImm (f ≫ g) where
  mono :=
    letI := hf.mono
    letI := hg.mono
    inferInstance
  isOpen := by
    rw [ptMap_comp', Set.range_comp]
    exact hg.isOpenMap _ hf.isOpen
  exists_lift_point z hz := by
    rw [ptMap_comp', Set.range_comp] at hz
    obtain ⟨y,rfl⟩ := hg.exists_lift_point z fun p => Set.image_subset_range _ _ (hz p)
    have h p : point y p ∈ Set.range (ptMap f) := by
      obtain ⟨t,ht,e⟩ := hz p
      rwa [← hg.injective (show ptMap g t = ptMap g (point y p) from e)]
    obtain ⟨x,rfl⟩ := hf.exists_lift_point y h
    exact ⟨x,rfl⟩

lemma of_isIso (f : X ⟶ Y) [IsIso f] : OpenImm f where
  mono := inferInstance
  isOpen := by
    have h : Function.Surjective (ptMap f) := (ptHomeo (asIso f)).surjective
    rw [Set.range_eq_univ.mpr h]
    exact isOpen_univ
  exists_lift_point y _ := (equivOfIso (asIso f) _).surjective y


lemma base (hf : OpenImm f) {a : P ⟶ X} {b : P ⟶ Z} {c : Z ⟶ Y}
    (h : IsPullback a b f c) : OpenImm b where
  mono := h.mono_snd_of_mono hf.mono
  isOpen := by
    rw [h.flip.range_ptMap]
    exact hf.isOpen.preimage (continuous_ptMap c)
  exists_lift_point z hz := by
    rw [h.flip.range_ptMap] at hz
    obtain ⟨x,hx⟩ := hf.exists_lift_point (c.app z) hz
    obtain ⟨p,_,hp⟩ := h.exists_app x z hx
    exact ⟨p,hp⟩

lemma pb_fst (hf : OpenImm f) (a : Z ⟶ Y) : OpenImm (pb.fst a f) :=
  hf.base (pb.isPullback _ _).flip

lemma pb_snd (hf : OpenImm f) (a : Z ⟶ Y) : OpenImm (pb.snd f a) :=
  hf.base (pb.isPullback _ _)

lemma isIso (hf : OpenImm f) (h : Function.Surjective (ptMap f)) : IsIso f :=
  (Space.isIso_iff_bijective _).mpr fun A => ⟨(Space.mono_iff_injective _).mp hf.mono A,
    fun y => hf.exists_lift_point y fun _ => h _⟩

lemma of_comp [Mono g] (h : OpenImm (f ≫ g)) : OpenImm f :=
  h.base (show IsPullback (𝟙 X) f (f ≫ g) g from
    .mk' rfl (fun _ _ _ e _ => e)
      (fun _ a _ e => ⟨a,rfl,(cancel_mono g).mp e⟩))


lemma of_open (f : X ⟶ Y) [Mono f] {U : Set Y.Pt} (hU : IsOpen U)
    (h : ∀ {A} (y : Y A), (∃ x, f.app x = y) ↔ ∀ p, point y p ∈ U) :
    OpenImm f := by
  have rr : Subsp.range f = Y.onSet U := Subsp.ext @h
  rw [← Subsp.toRange_ι f]
  exact (of_isIso _).comp (rr.symm ▸ openImm_onSet hU)

lemma exists_lift_localRing (hf : OpenImm f) [IsLocalRing A] (y : Y A)
    (h : point y (IsLocalRing.closedPoint A) ∈ Set.range (ptMap f)) :
    ∃ x, f.app x = y := by
  simpa only [map_id] using (hf.near h).localRing

end OpenImm

lemma mono_Spec_map (φ : A ⟶ B) [Epi φ] : Mono (Spec.map φ) :=
  (Space.mono_iff_injective _).mpr fun _ _ _ e => (cancel_epi φ).mp e


lemma range_ptMap_Spec_map (φ : A ⟶ B) :
    Set.range (ptMap (Spec.map φ)) = ptSpec A ⁻¹' Set.range (primeMap φ) := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_, (ptSpec_ptMap φ t).symm⟩
  · rintro ⟨q,e⟩
    exact ⟨(ptSpec B).symm q, by rw [ptMap_ptSpec_symm, e, Homeomorph.symm_apply_apply]⟩

lemma openImm_toAway (s : A) : OpenImm (Spec.map (toAway s)) where
  mono := mono_Spec_map _
  isOpen := by
    rw [range_ptMap_Spec_map, range_primeMap_toAway]
    exact (PrimeSpectrum.basicOpen s).isOpen.preimage (ptSpec A).continuous
  exists_lift_point φ h := by
    rw [range_ptMap_Spec_map, range_primeMap_toAway] at h
    simp only [Set.mem_preimage, ptSpec_point] at h
    exact exists_liftAway s φ (isUnit_iff_primeMap.mpr h)

end OAI.NumberTheory.Langlands.AG
