module

public import OAI.NumberTheory.Langlands.AG.DimensionExtension
public import OAI.NumberTheory.Langlands.AG.Formula
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.FiniteType

/-! Morphisms with locally closed image and constant fiber dimension. -/

@[expose] public section

open CategoryTheory Topology

namespace OAI.NumberTheory.Langlands.AG.FiberDimension

open Space

variable {k : Type} [Field k] {X Y Z : Space k}
  {A B : CommAlgCat.{0} k}

abbrev Small (X : Space k) := LocallyFiniteExpansion (toPt X)

structure Uniform (f : X ⟶ Y) (n : ℕ) : Prop where
  locallyClosed : IsLocallyClosed (Set.range (ptMap f))
  upper (x : X.Pt) : dimCl x ≤ dimCl (ptMap f x) + n
  sharp (y : Y.Pt) (h : y ∈ Set.range (ptMap f)) :
    ∃ x, ptMap f x = y ∧ dimCl x = dimCl y + n

variable {f : X ⟶ Y} {g : Y ⟶ Z} {n : ℕ}

lemma inheritSmall (hf : LocallyFiniteExpansion f) (hy : Small Y) : Small X :=
  hf.comp hy

lemma lfe (f : X ⟶ Y) (hx : Small X) (hy : Small Y) :
    LocallyFiniteExpansion f :=
  LocallyFiniteExpansion.of_comp (g := toPt Y) hx hy.representable

lemma range_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range (ptMap (f ≫ g)) = ptMap g '' Set.range (ptMap f) := by
  rw [← Set.range_comp, show ptMap (f ≫ g) = _ from funext (ptMap_comp f g)]
  rfl

structure Emb (f : X ⟶ Y) : Prop where
  mono : Mono f
  lfe : LocallyFiniteExpansion f
  emb : IsEmbedding (ptMap f)
  lc : IsLocallyClosed (Set.range (ptMap f))

lemma Emb.comp (hf : Emb f) (hg : Emb g) : Emb (f ≫ g) where
  mono := by have := hf.mono; have := hg.mono; infer_instance
  lfe := hf.lfe.comp hg.lfe
  emb := by
    rw [show ptMap (f ≫ g) = _ from funext (ptMap_comp f g)]
    exact hg.emb.comp hf.emb
  lc := by rw [range_comp]; exact hf.lc.image hg.emb.isInducing hg.lc

lemma Emb.ofOpen (hf : OpenImm f) : Emb f :=
  ⟨hf.mono, hf.etale.locallyFiniteExpansion, hf.pt.isEmbedding, hf.isOpen.isLocallyClosed⟩

lemma Emb.ofClosed (hf : ClosedImm f) : Emb f :=
  ⟨hf.mono, hf.finiteMap.integralMap.locallyFiniteExpansion, hf.pt.isEmbedding,
    hf.pt.isClosed_range.isLocallyClosed⟩

lemma Emb.dim (hf : Emb f) (hy : Small Y) (x) : dimCl (ptMap f x) = dimCl x := by
  have := hf.mono
  exact (fibersPureDim_mono f).dimCl_eq hf.lfe hy x

lemma Uniform.comp (hf : Uniform f n) (hg : Emb g) (hz : Small Z) :
    Uniform (f ≫ g) n where
  locallyClosed := by rw [range_comp]; exact hf.locallyClosed.image hg.emb.isInducing hg.lc
  upper x := by rw [ptMap_comp, hg.dim hz]; exact hf.upper x
  sharp := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨x',e,h⟩ := hf.sharp _ (Set.mem_range_self x)
    exact ⟨x',by rw [ptMap_comp, ptMap_comp, e],by rw [ptMap_comp, hg.dim hz]; exact h⟩

lemma Uniform.pre (hg : Uniform g n) (hf : IntegralMap f)
    (surj : Function.Surjective (ptMap f)) (hy : Small Y) :
    Uniform (f ≫ g) n where
  locallyClosed := by rw [range_comp, surj.range_eq, Set.image_univ]; exact hg.locallyClosed
  upper x := by
    rw [ptMap_comp, ← hf.fibersPureDim.dimCl_eq hf.locallyFiniteExpansion hy x]
    exact hg.upper _
  sharp := by
    rw [range_comp, surj.range_eq, Set.image_univ]
    intro z hz
    obtain ⟨y,e,h⟩ := hg.sharp z hz
    obtain ⟨x,rfl⟩ := surj y
    exact ⟨x,by rw [ptMap_comp, e],
      by rwa [← hf.fibersPureDim.dimCl_eq hf.locallyFiniteExpansion hy x]⟩

lemma uniform (hy : Small Y) (hf : Smooth f) (hd : FibersPureDim f n) :
    Uniform f n := by
  have l := hf.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion
  have hx := inheritSmall l hy
  have aux (x : X.Pt) :
      ∃ z, ptMap f z = ptMap f x ∧ dimCl x ≤ dimCl z ∧ dimCl z = dimCl (ptMap f x) + n := by
    obtain ⟨w,e⟩ := fiber.exists_pt f _ x rfl
    have : IsScheme (fiber f (ptMap f x)) := (l.onFiber _).representable.scheme
    obtain ⟨z,hz,h⟩ := pt_exists_isMin_scheme w
    refine ⟨_, fiber.maps _ _ z, ?_, ?_⟩
    · exact (congrArg dimCl e).symm.le.trans (dimCl_le (ptMap_mono _ h))
    · rw [l.dimCl_formula hx hy, hd.fiber _ z hz]
  constructor
  · exact (hf.flat.isOpenMap hf.locallyFinitePresentation).isOpen_range.isLocallyClosed
  · intro x
    obtain ⟨z,-,le,eq⟩ := aux x
    exact le.trans_eq eq
  · rintro _ ⟨x,rfl⟩
    obtain ⟨z,e,-,h⟩ := aux x
    exact ⟨z,e,h⟩

open AffSpace in
lemma uniform_poly (A : CommAlgCat.{0} k) (ι : Type) [Finite ι]
    (hy : Small (Spec A)) {i : X ⟶ Spec (Poly A ι)} (hi : OpenImm i) :
    Uniform (i ≫ Spec.map (polyMap A ι)) (Nat.card ι) ∧ Small X := by
  rw [← ofSpec_π, ← Category.assoc]
  have l := (hi.comp (OpenImm.of_isIso (ofSpec A ι))).etale
  have m := smooth_π (Spec A) ι
  have e := m.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion
  refine ⟨uniform hy (l.smooth.comp m) ?_,
    inheritSmall (l.locallyFiniteExpansion.comp e) hy⟩
  simpa only [zero_add] using l.fibersPureDim.comp (fibersPureDim_π _ _)
    l.locallyFiniteExpansion e l.smooth.flat

end OAI.NumberTheory.Langlands.AG.FiberDimension
