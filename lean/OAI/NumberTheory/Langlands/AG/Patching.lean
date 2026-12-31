module

public import OAI.NumberTheory.Langlands.AG.Birational
public import OAI.NumberTheory.Langlands.AG.Space.Patching
import OAI.NumberTheory.Langlands.AG.AffineDescent

/-! # Glue birational objects on an étale cover -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k}
  {I : Type*} {U V : I → Space k}
  {f : ∀ i, U i ⟶ X} {g : ∀ i, V i ⟶ U i} {s : Set X.Pt}

lemma FpqcJoint.dense_of (hf : FpqcJoint f) (h : ∀ i, Dense (ptMap (f i) ⁻¹' s)) : Dense s := by
  intro p
  obtain ⟨i, q, rfl⟩ := hf.pt p
  have hm : Set.MapsTo (ptMap (f i)) _ s := Set.mapsTo_preimage ..
  exact hm.closure (continuous_ptMap _) (h i q)

/-- Iso over a subset descends. -/
lemma IsoAbove.of_joint (hf : FpqcJoint f) {a : Y ⟶ X} (ha : RelFpqc a)
    {b : ∀ i, V i ⟶ Y} (sq : ∀ i, IsPullback (b i) (g i) a (f i))
    (h : ∀ i, IsoAbove (g i) (ptMap (f i) ⁻¹' s)) : IsoAbove a s := by
  let W := X.onSet s
  let f' i := pb.snd (f i) W.ι
  have hf' : FpqcJoint f' := hf.base (fun i => pb.isPullback ..)
  have sq0 := W.isPullback_preimage a
  refine iff_isIso.mpr (FpqcLocal.of_joint _ (ha.base sq0) hf' ?_)
  intro i
  let j := pb.fst (f i) W.ι
  have sub : Set.range (ptMap j) ⊆ ptMap (f i) ⁻¹' s := by
    rw [(pb.isPullback ..).range_ptMap, range_ptMap_onSet]
  have sq1 := (pb.isPullback (g i) j).paste_horiz (sq i)
  have sq2 := (pb.isPullback (W.preimageMap a) (f' i)).paste_horiz sq0
  exact BaseStable.factor IsIso sq1 ((h i).base_isIso (pb.isPullback ..) sub)
    sq2 (𝟙 _) ((Category.id_comp _).trans (pb.condition ..))

/-- Glue separated modifications if we can lift from each piece to the others. -/
theorem NormalP.patch [FpqcSheaf X]
    (hf : FpqcJoint f) (he : ∀ i, Etale (f i))
    (hs : ∀ i, Separated (g i)) (hn : ∀ i, NormalP (V i))
    (hi : ∀ i, IsoAbove (g i) (ptMap (f i) ⁻¹' s))
    (hd : ∀ i, Dense (ptMap (g i) ⁻¹' ptMap (f i) ⁻¹' s))
    (lift : ∀ i j, ∃ t, t ≫ g j = pb.snd (g i ≫ f i) (f j))
    [∀ i, FpqcSheaf (V i)] :
    ∃ (Y : Space k) (a : Y ⟶ X), FpqcSheaf Y ∧ NormalP Y ∧
      IsoAbove a s ∧ Dense (ptMap a ⁻¹' s) ∧
      ∃ b : ∀ i, V i ⟶ Y, ∀ i, IsPullback (b i) (g i) a (f i) := by
  have : ∀ i, FpqcSheaf (U i) := fun i => (he i).representable.relFpqc.dom
  choose t fac using lift
  let G i := g i ≫ f i
  let W i j := pb (G i) (f j)
  obtain ⟨p⟩ : Nonempty (Patching f g) := by
    refine ⟨{
      move := fun {A i j} v u e => (t i j).app ⟨(v, u), e⟩
      map := fun _ _ _ _ => (Hom.naturality ..).symm
      over := fun {A i j} v u e => congrArg (·.app ⟨(v, u), e⟩) (fac i j)
      self := ?_
      trans := ?_ }⟩
    · intro A i v
      let d : V i ⟶ W i i := pb.lift (𝟙 _) (g i) (Category.id_comp (G i))
      have : d ≫ t i i = 𝟙 _ := (hi i).lift_unique (hs i) (hn i).reduced (hd i)
        (by rw [Category.assoc, fac]; rfl) (Category.id_comp _)
      exact congrArg (·.app v) this
    · intro A i j l v u r e e'
      let a := pb.fst (G i) (f j)
      have key : t i j ≫ G j = a ≫ G i := by
        change _ ≫ _ ≫ _ = _
        rw [← Category.assoc, fac]
        exact (pb.condition ..).symm
      let T := pb (a ≫ G i) (f l)
      let b := pb.fst (a ≫ G i) (f l)
      let c := pb.snd (a ≫ G i) (f l)
      let d : T ⟶ W i l := pb.lift (b ≫ a) c (by rw [Category.assoc]; exact pb.condition ..)
      let d' : T ⟶ W j l := pb.lift (b ≫ t i j) c (by rw [Category.assoc, key]; exact pb.condition ..)
      have heta : Etale (b ≫ a) := ((he l).pb_fst _).comp ((he j).pb_fst _)
      have dc : Dense (ptMap c ⁻¹' ptMap (f l) ⁻¹' s) := by
        rw [← Set.preimage_comp, ← ptMap_comp', ← pb.condition, ← Category.assoc b a,
          ptMap_comp' (b ≫ a), Set.preimage_comp, ptMap_comp' (g i), Set.preimage_comp]
        exact (hd i).preimage (heta.smooth.flat.isOpenMap heta.smooth.locallyFinitePresentation)
      have et : d' ≫ t j l = d ≫ t i l :=
        (hi l).lift_unique (hs l) ((hn i).etale heta).reduced dc
          (by rw [Category.assoc, fac]; rfl) (by rw [Category.assoc, fac]; rfl)
      exact congrArg (·.app ⟨(⟨(v, u), e⟩, r), e'⟩) et
  obtain ⟨Y, a, b, _, sq, -⟩ := p.exists_space hf
  have hb : FpqcJoint b := hf.base fun i => (sq i).flip
  refine ⟨Y, a, inferInstance, .local_of (fun q => ?_), .of_joint hf (relFpqc _) sq hi,
    hb.dense_of (fun i => ?_), b, sq⟩
  · obtain ⟨i, hq⟩ := hb.pt q
    exact ⟨_, _, (he i).base (sq i).flip, hq, hn i⟩
  · rw [← Set.preimage_comp, ← ptMap_comp', (sq i).w, ptMap_comp', Set.preimage_comp]
    exact hd i

namespace NormalP

def locus (X : Space k) : Set X.Pt :=
  {p | ∃ (Y : Space k) (g : Y ⟶ X), NormalP Y ∧ Etale g ∧ p ∈ Set.range (ptMap g)}

lemma isOpen_locus (X : Space k) : IsOpen (locus X) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro p ⟨Y, g, hn, hg, hp⟩
  exact ⟨_, fun _ h => ⟨Y, g, hn, hg, h⟩,
    (hg.smooth.flat.isOpenMap hg.smooth.locallyFinitePresentation).isOpen_range, hp⟩

lemma of_locus {a : Y ⟶ X} (ha : Etale a) (h : Set.range (ptMap a) ⊆ locus X) : NormalP Y := by
  refine local_of fun p => ?_
  obtain ⟨Z, b, hn, hb, hp⟩ := h (Set.mem_range_self p)
  exact ⟨_, _, hb.pb_fst a, (pb.isPullback a b).range_ptMap.ge hp, hn.etale (ha.pb_snd b)⟩

end NormalP

open NormalP

theorem IsNormalization.patch [FpqcSheaf X]
    (hf : FpqcJoint f) (he : ∀ i, Etale (f i)) (hg : ∀ i, IsNormalization (g i)) :
    ∃ (Y : Space k) (a : Y ⟶ X), IsNormalization a ∧
      ∃ b : ∀ i, V i ⟶ Y, ∀ i, IsPullback (b i) (g i) a (f i) := by
  let s := locus X
  let t i := ptMap (f i) ⁻¹' s
  have ht i : IsOpen (t i) := (isOpen_locus X).preimage (continuous_ptMap _)
  have hn i : NormalP ((U i).onSet (t i)).space := of_locus
    ((openImm_onSet (ht i)).etale.comp (he i)) (by
      rintro _ ⟨p, rfl⟩
      rw [ptMap_comp]
      exact (range_ptMap_onSet (t i)).le ⟨_, rfl⟩)
  have hd i : Dense (t i) := by
    obtain ⟨r, ho, hd, h⟩ := (hg i).normal_dense
    refine hd.mono (fun p hp => ⟨_, _, h, (openImm_onSet ho).etale.comp (he i), ?_⟩)
    obtain ⟨q, rfl⟩ := (range_ptMap_onSet r).ge hp
    exact ⟨q, ptMap_comp ..⟩
  have hd' i := (hg i).birational.preimage (hd i)
  have : ∀ i, FpqcSheaf (V i) := fun i =>
    ((hg i).integral.representable.comp (he i).representable).relFpqc.dom
  obtain ⟨Y, a, _, hy, hi, hda, b, sq⟩ := NormalP.patch hf he
    (fun i => (hg i).integral.affine.separated) (fun i => (hg i).normal)
    (s := s) (fun i => (hg i).isoAbove (ht i) (hn i)) hd' (by
      intro i j
      have h := (he j).pb_fst (g i ≫ f i)
      refine ((hg j).exists_lift (ht j) (hn j) ((hg i).normal.etale h) ?_).exists
      dsimp only [t]
      rw [← Set.preimage_comp, ← ptMap_comp', ← pb.condition, ptMap_comp',
        Set.preimage_comp, ptMap_comp' (g i), Set.preimage_comp]
      exact (hd' i).preimage (h.smooth.flat.isOpenMap h.smooth.locallyFinitePresentation))
  have ha : IntegralMap a := FpqcLocal.of_joint _ (relFpqc _) hf fun i =>
    BaseStable.factor _ (sq i) (hg i).integral (pb.isPullback ..) (𝟙 _) (Category.id_comp _)
  exact ⟨Y, a, ⟨hy, ha, s, isOpen_locus X, hf.dense_of hd, hi, hda⟩, b, sq⟩

end OAI.NumberTheory.Langlands.AG
