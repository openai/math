module

public import OAI.NumberTheory.Langlands.AG.Pearl.Realize
public import OAI.NumberTheory.Langlands.AG.UnramDiag
public import OAI.NumberTheory.Langlands.AG.Partition

/-!
# An affine étale atlas for a classifying envelope via affine branch lifting
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Pearl

open Langlands

open Space
variable {k : Type} [Field k] {X Z E T : Space k}
  {f : Z ⟶ X} {i : Z ⟶ E} {π : E ⟶ X}

lemma off (h : IsClassifier f i π) {a b : T ⟶ E} (e : a ≫ π = b ≫ π)
    (ha : ∀ t, ptMap a t ∉ Set.range (ptMap i))
    (hb : ∀ t, ptMap b t ∉ Set.range (ptMap i)) :
    a = b := by
  have agree {S : Space k} (t : S ⟶ T) (empty : S.Pt → False) :
      t ≫ a = t ≫ b := by
    let d : _ ⟶ pb π π := pb.lift (t ≫ a) (t ≫ b) (by rw [Category.assoc,e,Category.assoc])
    obtain ⟨g,m⟩ := h.diagonal.exists_lift d
      (by rintro _ ⟨s,-⟩; exact (empty s).elim)
    have eq : d ≫ pb.fst _ _ = d ≫ pb.snd _ _ := by rw [← m]; rfl
    simpa [d] using eq
  obtain ⟨_,u,v,s⟩ := obtain_pb i a
  refine h.unique e s (.mk' ?_ (fun _ _ _ => s.hom_ext) ?_)
  · rw [s.w]
    apply agree
    exact fun x => ha (ptMap v x) ⟨ptMap u x,by rw [← ptMap_comp,s.w,ptMap_comp]⟩
  · intro _ u v eq
    apply s.exists_lift
    rw [eq]
    exact (agree v fun x => hb (ptMap v x) ⟨ptMap u x,
      by rw [← ptMap_comp,eq,ptMap_comp]⟩).symm

lemma onto (h : IsClassifier f i π) {c : T ⟶ E} {j : Z ⟶ T}
    (sq : IsPullback (𝟙 _) j i c)
    (g : X ⟶ T) (e : g ≫ c ≫ π = 𝟙 _)
    (miss : ∀ x, ptMap g x ∉ Set.range (ptMap j)) :
    Function.Surjective (ptMap c) := by
  intro y
  by_cases m : y ∈ Set.range (ptMap i)
  · obtain ⟨x,rfl⟩ := m
    exact ⟨ptMap j x, by rw [← ptMap_comp,← sq.w,Category.id_comp]⟩
  let b := locus.incl (Set.range (ptMap i))ᶜ
  have a := (off h (a := b) (b := ((b ≫ π) ≫ g) ≫ c)
    (by rw [Category.assoc,Category.assoc (b ≫ π),e,Category.comp_id])
    (fun x => locus.mem x)
    (by
      rw [sq.flip.range_ptMap] at miss
      intro x
      rw [ptMap_comp,ptMap_comp _ g]
      exact miss _))
  have : y ∈ Set.range (ptMap b) := by
    simp only [b,locus.incl,range_ptMap_onSet]; exact m
  obtain ⟨x,rfl⟩ := this
  exact ⟨ptMap ((b ≫ π) ≫ g) x, by rw [← ptMap_comp,← a]⟩

lemma extra {A B : CommAlgCat.{0} k} {v : Spec B ⟶ Spec A} (hv : Etale v) :
    ∃ (C : CommAlgCat.{0} k) (c : Spec B ⟶ Spec C) (w : Spec C ⟶ Spec A)
      (g : Spec A ⟶ Spec C),
      ClosedImm c ∧ Etale w ∧ c ≫ w = v ∧ g ≫ w = 𝟙 _ ∧
      ∀ x, ptMap g x ∉ Set.range (ptMap c) := by
  let D : Bool → CommAlgCat k
    | false => A
    | true => B
  let e : ∀ b, Spec (D b) ⟶ Spec A
    | false => 𝟙 _
    | true => v
  have he (b) : Etale (e b) := by
    cases b
    · exact (OpenImm.of_isIso (𝟙 _)).etale
    · exact hv
  have p := OpenPartition.specPi D
  obtain ⟨w,h⟩ := p.exists_desc e
  refine ⟨_,_,w,_,?_,?_, h true,h false,?_⟩
  · exact (closedImm_spec _).mpr (OpenPartition.eval_surjective D true)
  · refine Locally.of_local (representable w) fun x => ?_
    obtain ⟨b,hb⟩ := p.cover x
    exact ⟨_,_,p.openImm b,hb,by rw [h]; exact he b⟩
  · rintro _ ⟨_,z⟩
    exact Bool.noConfusion (p.uniq z)

variable [BranchAPI k]

lemma window_spec {A : CommAlgCat.{0} k} {f : Z ⟶ Spec A} {π : E ⟶ Spec A}
    (h : IsClassifier f i π) :
    ∃ (C : CommAlgCat.{0} k) (u : Spec C ⟶ E),
      Etale u ∧ Function.Surjective (ptMap u) ∧ Etale (u ≫ π) := by
  obtain ⟨_,j,_,z,cj,hv⟩ := h.branch.affine_lift
  obtain ⟨_,c,w,g,cc,hw,e,r,m⟩ := extra hv
  obtain ⟨_,a,sq⟩ := h.lift_from (.id_horiz f) (j ≫ c) w
    (by rw [Category.assoc,e,z]) (cj.comp cc) hw.etale_diag
  rw [Category.comp_id] at a
  subst w
  refine ⟨_,_, Diag.cancel Etale hw h.diagonal.etale, onto h sq g r ?_,hw⟩
  rintro x ⟨y,hy⟩
  exact m x ⟨ptMap j y, by rw [← ptMap_comp,hy]⟩

lemma windowExists : WindowExists k := by
  intro X _ _ _ f _ π h
  obtain ⟨_,v,b,m⟩ := exists_affine_etale (X := X) isCompact_univ
  obtain ⟨_,u,a,r,g⟩ := window_spec (h.baseChange (pb.isPullback f v))
  have sq := pb.isPullback π v
  refine ⟨_,_,a.comp (b.base sq.flip),?_,by
    rw [Category.assoc,sq.w,← Category.assoc]
    exact g.comp b⟩
  intro x
  have : x ∈ Set.range (ptMap (pb.fst π v)) := by rw [sq.range_ptMap]; exact m trivial
  obtain ⟨y,rfl⟩ := this
  obtain ⟨z,rfl⟩ := r y
  exact ⟨z,ptMap_comp ..⟩

end Pearl
end OAI.NumberTheory.Langlands.AG
