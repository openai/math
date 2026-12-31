module

public import OAI.NumberTheory.Langlands.AG.BranchBasic
public import OAI.NumberTheory.Langlands.AG.BranchAPI
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Partition
import OAI.NumberTheory.Langlands.AG.UnramDiag

/-! Producing partial sections of branches. -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space OpenPartition
variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}
    {X Y : Space k}

private lemma pack {I : Type} [Finite I] {D : I → CommAlgCat.{0} k}
    (f : ∀ i, Spec (D i) ⟶ Spec A) (h : ∀ i, Etale (f i)) :
    ∃ p : Spec (piAlg D) ⟶ Spec A, Etale p ∧ (∀ i, Spec.map (eval D i) ≫ p = f i) := by
  obtain ⟨p,hp⟩ := (specPi D).exists_desc f
  refine ⟨p,Locally.of_local (representable _) fun x => ?_,hp⟩
  obtain ⟨i, hi⟩ := (specPi D).cover x
  exact ⟨_,_,(specPi D).openImm i,hi,hp i ▸ h i⟩

lemma Branch.bed [BranchAPI k] {f : X ⟶ Spec A} (h : Branch f) :
    ∃ (B : CommAlgCat.{0} k) (i : X ⟶ Spec B) (p : Spec B ⟶ Spec A),
      i ≫ p = f ∧ ClosedImm i ∧ Etale p ∧ Function.Surjective (ptMap p) := by
  obtain ⟨B,i,p,rfl,hi,hp⟩ := h.affine_lift
  let R b := bif b then A else B
  let g : ∀ b, Spec (R b) ⟶ Spec A
    | false => p
    | true => 𝟙 _

  obtain ⟨q,hq,e⟩ := pack g (by rintro (_|_); exact hp; exact (OpenImm.of_isIso (𝟙 _)).etale)
  refine ⟨_,i ≫ Spec.map (eval R false),q,by erw [Category.assoc,e false],
    hi.comp ((closedImm_spec _).mpr (eval_surjective R false)),hq,fun x => ?_⟩
  exact ⟨ptMap (Spec.map (eval R true)) x,by rw [←ptMap_comp,e]; exact ptMap_id ..⟩

private lemma trim {p : Spec B ⟶ Spec A} (hp : Etale p)
    {S : Set (Spec B).Pt} (h : IsOpen S)
    (hs : ∀ x, ∃ y ∈ S, ptMap p y = x) :
    ∃ (C : CommAlgCat.{0} k) (u : Spec C ⟶ Spec B), Etale u ∧
      Function.Surjective (ptMap (u ≫ p)) ∧ Set.range (ptMap u) ⊆ S := by
  have hh (x : PrimeSpectrum A) :
      ∃ (D : CommAlgCat.{0} k) (f : Spec D ⟶ Spec B),
        Etale f ∧ Set.range (ptMap f) ⊆ S ∧ (ptSpec A).symm x ∈ Set.range (ptMap (f ≫ p)) := by
    obtain ⟨y,m,e⟩ := hs ((ptSpec A).symm x)
    obtain ⟨D,t,ht,⟨z,rfl⟩,s⟩ := IsScheme.exists_chart_subset h m
    exact ⟨_,ofPoint t,ht.etale, by rintro _ ⟨w,rfl⟩;rw [ptMap_ofPoint]; exact s ⟨_,rfl⟩,
      (ptSpec D).symm z,by rwa [ptMap_comp,ptMap_ofPoint,Homeomorph.apply_symm_apply]⟩
  choose D f hf m l using hh
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => Set.range (ptMap (f x ≫ p))) (fun x =>
      let h := ((hf x).comp hp).smooth
      (h.flat.isOpenMap h.locallyFinitePresentation).isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr ⟨ptSpec A x, by simpa using l (ptSpec A x)⟩)
  let D' (x : ↥t) := D x
  obtain ⟨u,hu,e⟩ := pack (D := D') (fun x => f x) (fun x => hf x)
  refine ⟨_,u,hu,fun x => ?_,?_⟩
  · obtain ⟨y,n,z,eq⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨ptMap (Spec.map (eval D' ⟨y,n⟩)) z, by
      rw [← ptMap_comp,←Category.assoc,e]; exact eq⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨i,w,rfl⟩ := (specPi D').cover z
    rw [← ptMap_comp,e]
    exact m _ ⟨w,rfl⟩

def Plant (f : X ⟶ Spec A) (S : Set (Spec A).Pt) : Prop :=
  ∃ (B : CommAlgCat.{0} k) (u : Spec B ⟶ Spec A),
    Etale u ∧ Function.Surjective (ptMap u) ∧
      ∃ (Z : Space k) (i : Z ⟶ Spec B) (d : Z ⟶ X),
        ClosedImm i ∧ d ≫ f = i ≫ u ∧ ptMap u ⁻¹' S ⊆ Set.range (ptMap i)

private lemma shovel {j : X ⟶ Spec B} {p : Spec B ⟶ Spec A} {g : Y ⟶ Spec A}
    (hj : ClosedImm j) (hp : Etale p) (sur : Function.Surjective (ptMap p))
    (hg : UniversallyClosed g) {V : Set (pb g p).Pt}
    (h : IsOpen V) (r : ∀ z ∈ V, ptMap (pb.snd g p) z ∈ Set.range (ptMap j))
    (l : ∀ y : Y.Pt, ∃ x, ptMap p x = ptMap g y ∧
      ∀ z, ptMap (pb.snd g p) z = x → z ∈ V) :
    Plant (j ≫ p) (Set.range (ptMap g)) := by
  let s := pb.isPullback g p
  have o : IsOpen (ptMap (pb.snd g p) '' Vᶜ)ᶜ :=
    ((hg.base s).isClosedMap _ h.isClosed_compl).isOpen_compl
  obtain ⟨C,u,hu,hs,hr⟩ := trim hp o fun x => by
    by_cases m : x ∈ Set.range (ptMap g)
    · obtain ⟨y,rfl⟩ := m
      obtain ⟨b,e,a⟩ := l y
      exact ⟨b, by rintro ⟨z,n,f⟩; exact n (a z f),e⟩
    · obtain ⟨b,rfl⟩ := sur x
      exact ⟨b, by rintro ⟨z,_,rfl⟩; exact m ⟨_,s.pt_comm z⟩,rfl⟩
  let t := pb.isPullback j u
  refine ⟨C,u ≫ p,hu.comp hp,hs,_,pb.snd j u,pb.fst _ _,hj.base t,t.w_assoc _,?_⟩
  rw [t.flip.range_ptMap]
  rintro x ⟨y,e⟩
  obtain ⟨z,-,a⟩ := s.exists_pt y (ptMap u x) (e.trans (ptMap_comp ..))
  have m : z ∈ V := by by_contra w; exact hr ⟨x,rfl⟩ ⟨z,w,a⟩
  simpa only [Set.mem_preimage,a] using r z m

lemma Plant.etale [BranchAPI k] {i : Y ⟶ Spec A} {e : X ⟶ Y}
    (hi : ClosedImm i) (hf : FiniteMap e) (he : Etale e)
    (s : Function.Surjective (ptMap e)) :
    Plant (e ≫ i) (Set.range (ptMap i)) := by
  obtain ⟨B,j,p,w,hj,hp,hr⟩ :=
    ((show Branch e from ⟨hf,he.etale_diag⟩).comp hi.branch).bed
  let t := pb.isPullback i p
  let d := t.lift e j w.symm
  have h : Etale d := Locally.etale_cancel (by simpa [d]) (hp.base t.flip)
  rw [← w]
  refine shovel hj hp hr hi.universallyClosed
    (h.smooth.flat.isOpenMap h.smooth.locallyFinitePresentation).isOpen_range ?_ ?_
  · rintro _ ⟨x,rfl⟩
    rw [← ptMap_comp,t.lift_snd]
    exact ⟨x,rfl⟩
  · intro y
    obtain ⟨x,rfl⟩ := s y
    refine ⟨ptMap j x, by rw [← ptMap_comp,w,ptMap_comp], fun z a => ⟨x,?_⟩⟩
    have := (hi.base t).mono
    apply injective_ptMap (pb.snd i p)
    rw [a, ←ptMap_comp,t.lift_snd]

lemma Plant.stamp [BranchAPI k] {f : X ⟶ Spec A} {g : Y ⟶ Spec A}
    (hf : Branch f) (hg : UniversallyClosed g)
    (e : Y ⟶ X) (he : e ≫ f = g)
    (align : ∀ {Z : Space k} {a b : Z ⟶ Y}, a ≫ g = b ≫ g → ∀ z : Z.Pt,
      ∃ (C : CommAlgCat.{0} k) (w : Z C) (q : PrimeSpectrum C), point w q = z ∧
        ∃ d : Y ⟶ X, d ≫ f = g ∧ d.app (a.app w) = e.app (b.app w)) :
    Plant f (Set.range (ptMap g)) := by
  obtain ⟨B,j,p,rfl,hj,hp,hr⟩ := hf.bed
  let t := pb.isPullback g p
  let D := {d : Y ⟶ X // d ≫ j ≫ p = g}
  let u (d : D) := t.lift (𝟙 _) (d.val ≫ j) (by rw [Category.id_comp,Category.assoc,d.property])
  have ho d : Etale (u d) := Locally.etale_cancel
    (by rw [t.lift_fst]; exact (OpenImm.of_isIso _).etale) (hp.base t.flip)
  refine shovel hj hp hr hg (V := ⋃ d, Set.range (ptMap (u d)))
    (isOpen_iUnion fun d =>
      ((ho d).smooth.flat.isOpenMap (ho d).smooth.locallyFinitePresentation).isOpen_range) ?_ ?_
  · intro z m
    obtain ⟨d,y,rfl⟩ := Set.mem_iUnion.mp m
    rw [← ptMap_comp,t.lift_snd,ptMap_comp]
    exact ⟨_,rfl⟩
  · intro y
    refine ⟨ptMap (e ≫ j) y, by rw [← ptMap_comp,Category.assoc,he], fun z a => ?_⟩
    let l := pb.isPullback (pb.snd g p) (e ≫ j)
    obtain ⟨w,rfl,-⟩ := l.exists_pt z y a
    obtain ⟨C,c,q,rfl,d,hd,h⟩ := align
      (a := pb.fst (pb.snd g p) (e ≫ j) ≫ pb.fst _ _) (b := pb.snd _ _)
      (by rw [Category.assoc,t.w, l.w_assoc,Category.assoc,he]) w
    let d' : D := ⟨d,hd⟩
    rw [ptMap_point]
    refine Set.mem_iUnion.mpr ⟨d',point c.val.1.val.1 q,?_⟩
    rw [ptMap_point]
    congr 1
    refine t.app_ext ?_ ?_
    · rw [← comp_app,t.lift_fst]; rfl
    · rw [← comp_app,t.lift_snd]
      exact (congrArg j.app h).trans c.property.symm

end OAI.NumberTheory.Langlands.AG
