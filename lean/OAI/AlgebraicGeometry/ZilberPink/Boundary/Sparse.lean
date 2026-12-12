module

public import OAI.AlgebraicGeometry.ZilberPink.AG.ZProd
public import OAI.AlgebraicGeometry.ZilberPink.AG.Pi

/-!
# Sparse relations on varieties

Covered by countably many constructible relations with finite fibers.
No fields of definition chosen. This will streamline an interpolation argument.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]

structure ThinZ (s : Set (X × Y)) : Prop where
  zk : ZK s
  finite (x) : {y | (x,y) ∈ s}.Finite

def Sparse (P : X → Y → Prop) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (r : ι → Set (X × Y)),
    (∀ i, ThinZ (r i)) ∧ ∀ x y, P x y → ∃ i, (x,y) ∈ r i

lemma ThinZ.sparse {s : Set (X × Y)} (h : ThinZ s) :
    Sparse (fun x y => (x,y) ∈ s) :=
  ⟨Unit,inferInstance,fun _ => s,fun _ => h,fun _ _ hy => ⟨(),hy⟩⟩

lemma zk_ex {P : X → Y → Prop} (h : ZK {p : X × Y | P p.1 p.2}) :
    ZK {x | ∃ y, P x y} := by
  convert h.image morph_fst using 1
  ext
  simp

lemma zk_all {P : X → Y → Prop} (h : ZK {p : X × Y | P p.1 p.2}) :
    ZK {x | ∀ y, P x y} := by
  have hn : ZK {x | ∃ y, ¬ P x y} := zk_ex h.compl
  convert hn.compl using 1
  ext; simp

lemma zk_imp {P Q : X → Prop} (hp : ZK {x | P x}) (hq : ZK {x | Q x}) :
    ZK {x | P x → Q x} := by
  convert hp.compl.union hq using 1
  ext; simp [imp_iff_not_or]

namespace Sparse

variable {P : X → Y → Prop}

lemma mono {Q : X → Y → Prop} (hp : Sparse P) (h : ∀ x y, Q x y → P x y) :
    Sparse Q := by
  obtain ⟨ι,hι,r,hr,he⟩ := hp
  exact ⟨ι,hι,r,hr,fun x y hq => he x y (h x y hq)⟩

lemma any {I : Type} [Countable I] {Q : I → X → Y → Prop} (h : ∀ i, Sparse (Q i)) :
    Sparse (fun x y => ∃ i, Q i x y) := by
  choose ι hι r hr he using h
  refine ⟨Sigma ι,inferInstance,fun p => r p.1 p.2,fun _ => hr _ _,?_⟩
  rintro x y ⟨i,hi⟩
  obtain ⟨j,hj⟩ := he i x y hi
  exact ⟨⟨i,j⟩,hj⟩

lemma pull (hp : Sparse P) {f : Z → X} (hf : Morph f) :
    Sparse (fun z y => P (f z) y) := by
  obtain ⟨ι,hι,r,hr,he⟩ := hp
  refine ⟨ι,hι,fun i => {p | (f p.1,p.2) ∈ r i},fun i => ⟨?_,fun z => (hr i).finite (f z)⟩,
    fun z => he (f z)⟩
  exact (hr i).zk.preimage ((hf.comp morph_fst).prodMk morph_snd)

lemma lift (hp : Sparse P) {f : Z → Y} (hf : Morph f) (hi : Function.Injective f) :
    Sparse (fun x z => P x (f z)) := by
  obtain ⟨ι,hι,r,hr,he⟩ := hp
  exact ⟨ι,hι,fun i => {p | (p.1,f p.2) ∈ r i},
    fun i => ⟨(hr i).zk.preimage (morph_fst.prodMk (hf.comp morph_snd)),
      fun x => show (f ⁻¹' {y | (x,y) ∈ r i}).Finite from ((hr i).finite x).preimage hi.injOn⟩,fun x z => he x (f z)⟩

lemma prod (hp : Sparse P) {Q : X → Z → Prop} (hq : Sparse Q) :
    Sparse (fun x (p : Y × Z) => P x p.1 ∧ Q x p.2) := by
  obtain ⟨ι,hι,r,hr,he⟩ := hp
  obtain ⟨κ,hκ,t,ht,hg⟩ := hq
  refine ⟨ι × κ,inferInstance,fun i =>
    {p | (p.1,p.2.1) ∈ r i.1 ∧ (p.1,p.2.2) ∈ t i.2},fun i =>
    ⟨?_,fun x => ((hr i.1).finite x).prod ((ht i.2).finite x)⟩,?_⟩
  · exact ((hr _).zk.preimage (morph_fst.prodMk (morph_fst.comp morph_snd))).inter
      ((ht _).zk.preimage (morph_fst.prodMk (morph_snd.comp morph_snd)))
  · intro x p h
    obtain ⟨i,hi⟩ := he x _ h.1
    obtain ⟨j,hj⟩ := hg x _ h.2
    exact ⟨(i,j),hi,hj⟩

lemma bind (hp : Sparse P) {Q : (X × Y) → Z → Prop} (hq : Sparse Q) :
    Sparse (fun x z => ∃ y, P x y ∧ Q (x,y) z) := by
  obtain ⟨ι,hι,r,hr,he⟩ := hp
  obtain ⟨κ,hκ,t,ht,hg⟩ := hq
  refine ⟨ι × κ,inferInstance,fun i =>
    {p | ∃ y, (p.1,y) ∈ r i.1 ∧ ((p.1,y),p.2) ∈ t i.2},fun i => ⟨?_,?_⟩,?_⟩
  · apply zk_ex
    exact ((hr _).zk.preimage ((morph_fst.comp morph_fst).prodMk morph_snd)).inter
      ((ht _).zk.preimage (((morph_fst.comp morph_fst).prodMk morph_snd).prodMk
        (morph_snd.comp morph_fst)))
  · intro x
    refine (((hr i.1).finite x).biUnion (fun y _ => (ht i.2).finite (x,y))).subset ?_
    rintro z ⟨y,h,h'⟩
    exact mem_biUnion h h'
  · rintro x z ⟨y,h,h'⟩
    obtain ⟨i,hi⟩ := he x y h
    obtain ⟨j,hj⟩ := hg _ z h'
    exact ⟨(i,j),y,hi,hj⟩

lemma tuple (hp : Sparse P) (I : Type) [Finite I] :
    Sparse (fun x (y : I → Y) => ∀ i, P x (y i)) := by
  obtain ⟨ι,hι,r,hr,he⟩ := hp
  refine ⟨I → ι,inferInstance,fun j => {p | ∀ i, (p.1,p.2 i) ∈ r (j i)},fun j =>
    ⟨?_,fun x => Set.Finite.pi' (fun i => (hr (j i)).finite x)⟩,?_⟩
  · simp only [ofPred_forall]
    exact zk_iInter fun i => (hr (j i)).zk.preimage (morph_fst.prodMk (morph_snd.apply i))
  · intro x y h
    choose j hj using fun i => he x _ (h i)
    exact ⟨j,hj⟩

lemma of_thin (hk : ZK {p : X × Y | P p.1 p.2}) (hf : ∀ x, {y | P x y}.Finite) :
    Sparse P :=
  ThinZ.sparse (s := {p : X × Y | P p.1 p.2}) ⟨hk,hf⟩

lemma graph {f : X → Y} (hf : Morph f) : Sparse (fun x y => y = f x) :=
  of_thin (zc_eq morph_snd (hf.comp morph_fst)).zk (fun _ => finite_singleton _)

end Sparse
end OAI.AlgebraicGeometry.ZilberPink.AG
