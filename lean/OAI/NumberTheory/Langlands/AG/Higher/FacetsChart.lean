module

public import OAI.NumberTheory.Langlands.AG.Higher.Shapes
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Affine coordinates on a finite cover

Existence of finite families of charts in the sense of k-points on Good spaces.
Used for annihilating-polynomial patches and for transversal slices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology TopologicalSpace
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z : Space k}

lemma square_left (f : X ⟶ Y) (Z : Space k) :
    IsPullback prod.fst (prod.map f (𝟙 Z)) f prod.fst :=
  (.flip (.of_right (by exact (prod.isPullback X Z).flip) (by rfl) (prod.isPullback Y Z).flip))

/-- A chart, open on products also, separated by affine coordinates. -/
structure Eye [BM (Space k)] (X : Space k) where
  Y : Space k
  good : Good Y
  j : Y ⟶ X
  oe : IsOpenEmbedding (j.app : Y.BasePts → X.BasePts)
  on (Z : Space k) [Good Z] :
    IsOpenEmbedding ((prod.map j (𝟙 Z)).app : (Y ×ₛ Z).BasePts → (X ×ₛ Z).BasePts)
  ι : Type
  finite : Finite ι
  f : ι → (Y ⟶ axis k)
  sep : Function.Injective (fun y : Y.BasePts => fun i => (f i).app y)

attribute [instance] Eye.good Eye.finite

variable [BM (Space k)] [PlotAPI k] [Good X]

lemma k_open [Good Y] {f : X ⟶ Y} (h : OpenImm f) :
    IsOpenEmbedding (f.app : X.BasePts → Y.BasePts) :=
  ⟨(open_patch h).emb (open_range h).isLocallyClosed, open_range h⟩

omit [Good X] in
lemma k_eql [Good Y] (f g : X ⟶ Y) :
    IsClosed {x : X.BasePts | f.app x = g.app x} := by
  convert ((uc_closed (PlotAPI.diagonal Y)).isClosed_range.preimage (rat_app (prod.lift f g))) using 1
  ext x; change _ ↔ ∃ y, (y,y) = _
  simp

variable [ChowModelAPI k] [Shapes k]

lemma finite_spy {ι : Type} (f : ι → (X ⟶ axis k))
    (hf : Function.Injective (fun x : X.BasePts => fun i => (f i).app x)) :
    ∃ (σ : Type) (_ : Finite σ) (g : σ → (X ⟶ axis k)),
      Function.Injective (fun x : X.BasePts => fun i => (g i).app x) := by
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact
    {z : (X ×ₛ X).BasePts | z.1 ≠ z.2}).elim_finite_subcover _
    (fun i => (k_eql (prod.fst ≫ f i) (prod.snd ≫ f i)).isOpen_compl)
    (by
      intro z h
      obtain ⟨i,hi⟩ : ∃ i, (f i).app z.1 ≠ (f i).app z.2 := by
        by_contra! e; exact h (hf (funext e))
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨s,inferInstance,fun i => f i, fun x y h => ?_⟩
  by_contra he
  obtain ⟨i,hi,hne⟩ := Set.mem_iUnion₂.mp (hs (show (x,y).1 ≠ _ from he))
  exact hne (congrFun h ⟨i,hi⟩)

lemma spec_spy {A : CommAlgCat.{0} k} (j : X ⟶ Spec A)
    (hj : Function.Injective (j.app : X.BasePts → (Spec A).BasePts)) :
    ∃ (σ : Type) (_ : Finite σ) (g : σ → (X ⟶ axis k)),
      Function.Injective (fun x : X.BasePts => fun i => (g i).app x) := by
  apply finite_spy (fun a : A => j ≫ ofPoint (X:=axis k) a)
  intro x y h
  apply hj
  change @Eq (A ⟶ CommAlgCat.of k k) _ _
  ext a
  exact congrFun h a

lemma scheme_eye [IsScheme X] (x : X.BasePts) :
    ∃ e : Eye X, x ∈ Set.range e.j.app := by
  obtain ⟨c,hx⟩ := Chart.cover (ratPt x)
  let s := tr c.range
  have hs : IsOpen s := c.isOpen_range.preimage (rat_cont _)
  have := loc_good hs.isLocallyClosed
  obtain ⟨a,ha⟩ := c.openImm.exists_lift (co s) (by
    rw [(patch hs.cstr).pt hs.isLocallyClosed,c.range_ptMap]
    exact of_tr_sub (coat_c _) c.isOpen_range.cstr (by rw [tr_coat hs.cstr]))
  have Ho := (patch hs.cstr).op hs
  obtain ⟨σ,hσ,g,hg⟩ := spec_spy a fun y z h => (k_open Ho).injective (by rw [← ha]; exact congrArg c.ι.app h)
  exact ⟨⟨_,inferInstance,co s,k_open Ho,fun Z _ => k_open (Ho.base (square_left _ Z)),
    σ,hσ,g,hg⟩,(show x ∈ Set.range (co s).app by rw [(patch hs.cstr).range hs.isLocallyClosed]; exact hx)⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
include p

omit [ChowModelAPI k] [Shapes k] in
lemma k_perfect [Good Y] {f : X ⟶ Y} (h : PerfectEquiv p f) :
    IsOpenEmbedding (f.app : X.BasePts → Y.BasePts) where
  toIsEmbedding := .of_comp (rat_app f) (rat_cont _) (h.isHomeomorph.isEmbedding.comp (rat_emb X))
  isOpen_range := by rw [Set.range_eq_univ.mpr (h _).surjective]; exact isOpen_univ

lemma has_eye (x : X.BasePts) :
    ∃ e : Eye X, x ∈ Set.range e.j.app := by
  obtain ⟨Y,hY,m,hm⟩ := good_model p X
  obtain ⟨y,rfl⟩ := (hm _).surjective x
  obtain ⟨e,z,rfl⟩ := scheme_eye y
  exact ⟨⟨_,e.good,e.j ≫ m,(k_perfect p hm).comp e.oe,
    fun Z _ => (k_perfect p (hm.base (square_left _ Z))).comp (e.on Z),
    e.ι,e.finite,e.f,e.sep⟩, z, rfl⟩

lemma eyes : ∃ (ι : Type) (_ : Finite ι) (e : ι → Eye X),
    ∀ x : X.BasePts, ∃ i, x ∈ Set.range (e i).j.app := by
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact (Set.univ : Set X.BasePts)).elim_finite_subcover _
    (fun e : Eye X => e.oe.isOpen_range) (fun x _ => Set.mem_iUnion.mpr (has_eye p x))
  let a := s.equivFin.symm
  refine ⟨_,inferInstance,fun i => (a i).val, fun x => ?_⟩
  obtain ⟨e,he,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨a.symm ⟨e,he⟩, by beta_reduce; rw [a.apply_symm_apply]; exact hx⟩

omit p in
lemma irr_of_range {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {f : α → β}
    (hf : IsInducing f) (h : IsIrreducible (Set.range f)) :
    IsIrreducible (Set.univ : Set α) := by
  constructor
  · obtain ⟨_,a,-⟩ := h.1; exact ⟨a,trivial⟩
  rintro s t hs ht ⟨x,-,hx⟩ ⟨y,-,hy⟩
  obtain ⟨s,hs',rfl⟩ := hf.isOpen_iff.mp hs
  obtain ⟨t,ht',rfl⟩ := hf.isOpen_iff.mp ht
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := h.2 s t hs' ht' ⟨_,⟨x,rfl⟩,hx⟩ ⟨_,⟨y,rfl⟩,hy⟩
  exact ⟨z,trivial,hz⟩

lemma window {s : Set X.BasePts} (hs : IsLocallyClosed s) (hi : IsIrreducible s) :
    ∃ (Y : Space k) (_ : Good Y) (j : Y ⟶ X),
      (Set.range (j.app : Y.BasePts → X.BasePts) ⊆ s) ∧
      IsLocallyClosed (Set.range (j.app : Y.BasePts → X.BasePts)) ∧
      s ⊆ closure (Set.range j.app) ∧
      Function.Injective (j.app : Y.BasePts → X.BasePts) ∧
      IsIrreducible (Set.univ : Set Y.BasePts) ∧
      ∃ (ι : Type) (_ : Finite ι) (f : ι → (Y ⟶ axis k)),
        Function.Injective (fun x : Y.BasePts => fun i => (f i).app x) := by
  obtain ⟨x,hx⟩ := hi.1
  obtain ⟨e,hxe⟩ := has_eye p x
  let u := e.j.app ⁻¹' s
  have hu : IsLocallyClosed u := hs.preimage (rat_app _)
  have := loc_good hu
  have H := patch hu.cstr
  have hr : Set.range (co u ≫ e.j).app = s ∩ Set.range e.j.app := by
    change Set.range (e.j.app ∘ (co u).app) = _
    rw [Set.range_comp,H.range hu]
    exact Set.image_preimage_eq_inter_range
  refine ⟨_,inferInstance,co u ≫ e.j,hr.symm ▸ Set.inter_subset_left,
    hr.symm ▸ hs.inter e.oe.isOpen_range.isLocallyClosed, ?_, e.oe.injective.comp H.inj, ?_,
    e.ι,e.finite, fun i => co u ≫ e.f i, fun _ _ h => H.inj (e.sep h)⟩
  · rw [hr]; exact subset_closure_inter_of_isPreirreducible_of_isOpen
      hi.2 e.oe.isOpen_range ⟨x,hx,hxe⟩
  · apply irr_of_range (H.emb hu).isInducing
    rw [H.range hu]; exact hi.preimage e.oe ⟨x,hx,hxe⟩
