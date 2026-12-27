module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.VectorProperties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelFun

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] {X Y : Sch R}

namespace LineBundle.Section

variable {L : LineBundle X} (s : L.Section)

instance : IsClosedImmersion s.hom.scheme.left := by
  have : IsClosedImmersion (s.hom.scheme.left ≫ L.vectorProj.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, hom_proj, Sch.scheme_id, Over.id_left]; infer_instance
  exact IsClosedImmersion.of_comp _ L.vectorProj.scheme.left

variable {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}

lemma zero_map {x : X.pt f} (hx : s.app x = 0)
    (i : S →+* T) (h : i.comp f = g) :
    s.app (X.map i h x) = 0 := by
  rw [← s.naturality i h rfl,hx,map_zero]

lemma zero_hom_eq {x : X.pt f} (hx : s.app x = 0) :
    s.hom.app _ x = (0 : L.Section).hom.app _ x :=
  congrArg (VecRaw.mk x) hx

lemma of_hom_eq_zero {x y : X.pt f}
    (h : s.hom.app _ x = (0 : L.Section).hom.app _ y) :
    x = y ∧ s.app x = 0 := by
  obtain ⟨rfl,e⟩ := VecRaw.mk.inj h
  exact ⟨rfl,e.eq⟩

/-- Zero subscheme of a section. -/
@[instance_reducible]
def zeroLocus : Sch R where
  pt f := {x : X.pt f // s.app x = 0}
  map i h x := ⟨X.map i h x.val, s.zero_map x.property i h⟩
  representable := by
    refine SchemeModel.of_bijective (Sch.fiberProd s.hom (0 : L.Section).hom)
      (fun _ x => ⟨(x.val,x.val), s.zero_hom_eq x.property⟩) (fun _ _ _ => rfl) ?_
    intro S _ f
    constructor
    · intro x y e
      exact Subtype.ext (congrArg (fun z => z.val.1) e)
    · rintro ⟨⟨x,y⟩,h⟩
      change s.hom.app _ x = (0 : L.Section).hom.app _ y at h
      obtain ⟨rfl,e⟩ := s.of_hom_eq_zero h
      exact ⟨⟨_,e⟩,rfl⟩

def zeroι : s.zeroLocus ⟶ X where
  app _ := Subtype.val
  naturality _ _ _ := rfl

lemma zero_pb :
    Sch.PtPullback s.zeroι s.zeroι s.hom (0 : L.Section).hom where
  w := Sch.hom_ext fun _ z => s.zero_hom_eq z.property
  ext h _ := Subtype.ext h
  lift x y h := by
    obtain ⟨rfl,e⟩ := s.of_hom_eq_zero h
    exact ⟨⟨_,e⟩,rfl,rfl⟩

instance : IsClosedImmersion s.zeroι.scheme.left :=
  MorphismProperty.of_isPullback s.zero_pb.scheme (by infer_instance)

lemma zeroι_range (x : X.pt f) :
    x ∈ Set.range (s.zeroι.app f) ↔ s.app x = 0 :=
  ⟨by rintro ⟨z,rfl⟩; exact z.property, fun e => ⟨⟨x,e⟩,rfl⟩⟩

lemma zeroLocus_bc : (s.bc f).zeroLocus = s.zeroLocus.bc f := rfl

lemma zeroι_bc : (s.bc f).zeroι = s.zeroι.bc f := rfl

lemma zeroι_pull : s.pull s.zeroι = 0 := LineBundle.Section.ext (fun z => z.property)

def zeroLift (u : Y ⟶ X) (h : s.pull u = 0) : Y ⟶ s.zeroLocus where
  app _ y := ⟨u.app _ y, congr($(h).app y)⟩
  naturality _ _ _ := Subtype.ext (u.naturality ..)

@[simp] lemma zeroLift_ι (u : Y ⟶ X) (h : s.pull u = 0) :
    s.zeroLift u h ≫ s.zeroι = u := rfl

lemma factors_zeroι (u : Y ⟶ X) :
    s.pull u = 0 ↔ ∃ v, v ≫ s.zeroι = u :=
  ⟨fun h => ⟨_, zeroLift_ι _ _ h⟩, by
    rintro ⟨v,rfl⟩
    exact LineBundle.Section.ext fun y => (v.app _ y).property⟩

/-- Topological zero set, the complement of the frame locus. -/
lemma range_zeroι_scheme :
    Set.range s.zeroι.scheme.left = (s.basicOpen.opens : Set X.scheme.left)ᶜ := by
  ext p
  change _ ↔ p ∉ s.basicOpen.opens
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨K,_,a,x,rfl⟩ := Sch.exists_support_field q
    rw [← Sch.support_app, ← Sch.OpenSub.contains_local, mem_basicOpen_field]
    exact not_not_intro x.property
  · obtain ⟨K,_,a,x,rfl⟩ := Sch.exists_support_field p
    rw [← Sch.OpenSub.contains_local, mem_basicOpen_field]
    intro h
    obtain ⟨y,rfl⟩ := (s.zeroι_range x).mpr (not_not.mp h)
    exact ⟨_,(Sch.support_app _ y).symm⟩

lemma eq_zero_of_basicOpen_bot [IsReduced X.scheme.left] (h : s.basicOpen = ⊥) : s = 0 := by
  have : Surjective s.zeroι.scheme.left := ⟨Set.range_eq_univ.mp (by
    rw [range_zeroι_scheme,h,Sch.OpenSub.opens_bot]
    exact Set.compl_empty)⟩
  have hi : IsIso s.zeroι := (Sch.isIso_scheme_iff _).mp
    (isIso_of_isClosedImmersion_of_surjective s.zeroι.scheme.left)
  exact (s.factors_zeroι (𝟙 X)).mpr ⟨_,IsIso.inv_hom_id _⟩

lemma exists_mem_basicOpen [IsReduced X.scheme.left] (hs : s ≠ 0) :
    ∃ p, p ∈ s.basicOpen.opens := by
  by_contra! h
  refine hs (s.eq_zero_of_basicOpen_bot ((Sch.OpenSub.orderIso X).injective ?_))
  change s.basicOpen.opens = (⊥ : X.OpenSub).opens
  rw [Sch.OpenSub.opens_bot]
  exact le_bot_iff.mp (fun _ hp => (h _ hp).elim)

lemma mul_ne_zero {M : LineBundle X} [IsIntegral X.scheme.left]
    (t : M.Section) (hs : s ≠ 0) (ht : t ≠ 0) : s.mul t ≠ 0 := by
  have a := s.exists_mem_basicOpen hs
  have b := t.exists_mem_basicOpen ht

  obtain ⟨p,hp⟩ := nonempty_preirreducible_inter s.basicOpen.opens.isOpen
    t.basicOpen.opens.isOpen a b
  intro e
  change p ∈ s.basicOpen.opens ⊓ t.basicOpen.opens at hp
  rw [← Sch.OpenSub.opens_inf, ← basicOpen_mul, e, basicOpen_zero,
    Sch.OpenSub.opens_bot] at hp
  exact hp

lemma zero_of_dense [IsReduced X.scheme.left] {D : Set X.scheme.left}
    (hD : Dense D) (hz : ∀ {K} [Field K] {f : R →+* K} (x : X.pt f),
      X.support x ∈ D → s.app x = 0) :
    s = 0 := by
  by_contra h
  obtain ⟨p,hp,hD⟩ := hD.inter_open_nonempty _ s.basicOpen.opens.isOpen (s.exists_mem_basicOpen h)
  obtain ⟨K,_,f,x,rfl⟩ := Sch.exists_support_field p
  exact (s.mem_basicOpen_field x).mp ((s.basicOpen.contains_local _).mpr hp) (hz x hD)

lemma zero_of_pull_dense [IsReduced X.scheme.left] {u : Y ⟶ X}
    (hu : DenseRange u.scheme.left) (h : s.pull u = 0) : s = 0 := by
  by_contra ne
  obtain ⟨p,hq,⟨q,rfl⟩⟩ := hu.inter_open_nonempty _ s.basicOpen.opens.isOpen
    (s.exists_mem_basicOpen ne)
  have : q ∈ (s.pull u).basicOpen.opens := by
    rw [basicOpen_pull,Sch.OpenSub.opens_pull]; exact hq
  rw [h,basicOpen_zero, Sch.OpenSub.opens_bot] at this
  exact this

end LineBundle.Section
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
