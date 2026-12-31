module

public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.Fpqc
public import OAI.NumberTheory.Langlands.AG.FlatDefs
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Partition

/-! # A single affine test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k}


lemma exists_affine_etale [IsScheme X] {s : Set X.Pt} (h : IsCompact s) :
    ∃ A, ∃ f : Spec A ⟶ X, Etale f ∧ s ⊆ Set.range (ptMap f) := by
  classical
  obtain ⟨t,ht⟩ := h.elim_finite_subcover Chart.range Chart.isOpen_range
    (fun x _ => Set.mem_iUnion.mpr (Chart.cover x))
  let e := (Fintype.equivFin t).symm
  let c := fun i => (e i).val
  let B := fun i => (c i).A
  have p := OpenPartition.specPi B
  obtain ⟨f,hf⟩ := p.exists_desc (fun i => (c i).ι)
  refine ⟨_,f,Locally.of_local (representable f) ?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := p.cover x
    exact ⟨_,_,p.openImm i,hi,by rw [hf]; exact (c i).openImm.etale⟩
  · intro x hx
    obtain ⟨b,hb,hx'⟩ := Set.mem_iUnion₂.mp (ht hx)
    obtain ⟨i,hi⟩ := e.surjective ⟨b,hb⟩
    rw [← show c i = b from congrArg Subtype.val hi, ← Chart.range_ptMap, ← hf] at hx'
    obtain ⟨y,rfl⟩ := hx'
    exact ⟨_, (ptMap_comp ..).symm⟩

lemma exists_affine_atlas (X : Space k) [IsScheme X] [CompactSpace X.Pt] :
    ∃ A, ∃ f : Spec A ⟶ X, Etale f ∧ FpqcSurj f := by
  obtain ⟨A,f,h,cover⟩ := exists_affine_etale (X := X) isCompact_univ
  refine ⟨_,f,h,?_⟩
  have j : FpqcJoint (fun _ : Unit => f) :=
    .of_flat_lfp (fun _ => h.smooth.flat) (fun _ => h.smooth.locallyFinitePresentation)
      (fun _ => ⟨(), cover trivial⟩)
  intro _ x
  exact (j x).mono (fun _ ⟨_,a⟩ => a)

variable {A B : CommAlgCat.{0} k}

lemma FpqcSurj.compact {f : X ⟶ Spec A} (h : FpqcSurj f) :
    ∃ s, IsCompact s ∧ ∀ p, ∃ q ∈ s, ptMap f q = p := by
  obtain ⟨c,hc⟩ := (h (𝟙 A)).exists_cover
  choose x e using hc
  refine ⟨_, isCompact_iUnion (fun i => isCompact_range (continuous_point (x i))), ?_⟩
  intro p
  obtain ⟨i,q,hq⟩ := c.cover (ptSpec A p)
  refine ⟨point (x i) q, Set.mem_iUnion.mpr ⟨i,q,rfl⟩, ?_⟩
  erw [ptMap_point,e,point_map,hq,← ptSpec_symm_apply]
  exact (ptSpec A).symm_apply_apply p

/-- If `x` is a flat atlas and `y` flat, there is a faithfully flat
extension of `y` that is also a flat extension of `x`. -/
lemma exists_flat_common {x : X A} {y : X B} (hx : Flat (ofPoint x))
    (h : FpqcSurj (ofPoint x)) (hy : Flat (ofPoint y)) :
    ∃ C, ∃ f : A ⟶ C, ∃ g : B ⟶ C, f.hom.toRingHom.Flat ∧ g.hom.toRingHom.Flat ∧
      Function.Surjective (primeMap g) ∧ X.map f x = X.map g y := by
  have l := hy.pb_fst (ofPoint x)
  have r := hx.pb_snd (ofPoint y)
  have := r.1.scheme
  obtain ⟨s,k,j⟩ := (h.base (pb.isPullback _ (ofPoint y))).compact
  obtain ⟨C,a,e,t⟩ := exists_affine_etale k
  obtain ⟨f,hf⟩ := Spec.map_surjective (a ≫ pb.fst ..)
  obtain ⟨g,hg⟩ := Spec.map_surjective (a ≫ pb.snd ..)
  refine ⟨C,f,g,(show Flat (Spec.map f) from hf.symm ▸ e.smooth.flat.comp l).spec,
    (show Flat (Spec.map g) from hg.symm ▸ e.smooth.flat.comp r).spec, ?_, ?_⟩
  · intro p
    obtain ⟨q,hq,eq⟩ := j ((ptSpec B).symm p)
    obtain ⟨z,rfl⟩ := t hq
    exact ⟨ptSpec C z, by rw [← ptSpec_ptMap,hg,ptMap_comp,eq,Homeomorph.apply_symm_apply]⟩
  · have eq : ofPoint (X.map f x) = ofPoint (X.map g y) := by
      rw [ofPoint_map,ofPoint_map,hf,hg,Category.assoc,Category.assoc,pb.condition]
    simpa only [ofPoint_app,X.map_id] using congrArg (fun k => k.app (𝟙 C)) eq

lemma exists_flat_cover_common {x : X A} {y : X B} (hx : Flat (ofPoint x))
    (h : FpqcSurj (ofPoint x)) (hy : Flat (ofPoint y)) :
    ∃ c : FlatCover B, ∀ i, ∃ f : A ⟶ c.B i, f.hom.toRingHom.Flat ∧ X.map f x = X.map (c.f i) y := by
  obtain ⟨_,f,g,hf,hg,e,w⟩ := exists_flat_common hx h hy
  exact ⟨⟨Unit,_, fun _ => g, fun _ => hg, fun p => ⟨(),e p⟩⟩, fun _ => ⟨f,hf,w⟩⟩

end OAI.NumberTheory.Langlands.AG
