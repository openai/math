module

public import OAI.NumberTheory.Langlands.AG.DimensionScene
public import OAI.NumberTheory.Langlands.AG.Space

import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry

/-! # Stability of scenes built by finite-type and perfection steps -/

public section
noncomputable section
open CategoryTheory Topology TopologicalSpace
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k}

/-- Locally of finite expansion; finite type schemes over it have noetherian space. -/
structure Studio (X : Space k) : Prop where
  expansion : LocallyFiniteExpansion (toPt X)
  stable {Y : Space k} {f : Y ⟶ X} : FiniteType f → NoetherianSpace Y.Pt

namespace Studio

open Langlands

lemma scene (h : Studio X) : Scene X :=
  ⟨h.expansion,h.stable (CompStable.id (P := FiniteType) X)⟩

lemma finiteType (h : Studio X) {f : Y ⟶ X} (hf : FiniteType f) : Studio Y := by
  refine ⟨?_, fun hg => h.stable (hg.comp hf)⟩
  exact hf.locallyFiniteType.locallyFiniteExpansion.comp h.expansion

lemma of_open (h : Studio X) {f : Y ⟶ X} (hf : OpenImm f) : Studio Y := by
  have := h.scene
  have := hf.pt.isInducing.noetherianSpace
  have := hf.scheme
  exact h.finiteType ⟨hf.locally _,quasiCompact_of_noetherian _⟩

lemma point (k : Type) [Field k] : Studio (pt k) := by
  have : NoetherianScheme (Spec (baseAlg k)) := by
    have : IsNoetherianRing (baseAlg k) := inferInstanceAs (IsNoetherianRing k)
    infer_instance
  have : NoetherianScheme (pt k) := (OpenImm.of_isIso (ptIso k).hom).noetherian
  refine ⟨?_,fun hf => ?_⟩
  · exact CompStable.id (P := LocallyFiniteExpansion) (pt k)
  · have := hf.noetherian
    infer_instance

private lemma noeth_cover {ι : Type*} [Finite ι] {U : ι → Space k}
    (f : ∀ i, U i ⟶ X) (c : ∀ x : X.Pt, ∃ i, x ∈ Set.range (ptMap (f i)))
    (h : ∀ i, NoetherianSpace (U i).Pt) :
    NoetherianSpace X.Pt := by
  let R i := Set.range (ptMap (f i))
  have e : (Set.univ : Set X.Pt) = ⋃ i, R i := Set.ext fun x =>
    ⟨fun _ => Set.mem_iUnion.mpr (c x),fun _ => trivial⟩
  have hi (i) : NoetherianSpace (R i) := NoetherianSpace.range _ (continuous_ptMap _)
  rw [← noetherian_univ_iff,e]
  exact NoetherianSpace.iUnion _

lemma cover [Zariski X] {ι : Type*} [Finite ι] {U : ι → Space k} {f : ∀ i, U i ⟶ X}
    (o : ∀ i, OpenImm (f i)) (c : ∀ x : X.Pt, ∃ i, x ∈ Set.range (ptMap (f i)))
    (h : ∀ i, Studio (U i)) :
    Studio X := by
  have := IsScheme.of_cover o c fun i => (h i).expansion.scheme
  constructor
  · apply Locally.of_local (representable _)
    intro x
    obtain ⟨i,m⟩ := c x
    exact ⟨_,_,o i,m,(h i).expansion⟩
  · intro Y g hg
    apply noeth_cover (fun i => pb.fst g (f i))
    · intro y
      obtain ⟨i,m⟩ := c (ptMap g y)
      exact ⟨i,by rw [(pb.isPullback ..).range_ptMap]; exact m⟩
    · exact fun i => (h i).stable (hg.base (pb.isPullback ..))

private lemma noeth_local [CompactSpace X.Pt]
    (h : ∀ x : X.Pt, ∃ (Y : Space k) (f : Y ⟶ X), OpenImm f ∧
      x ∈ Set.range (ptMap f) ∧ NoetherianSpace Y.Pt) :
    NoetherianSpace X.Pt := by
  choose Y f o m n using h
  obtain ⟨t,c⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (ptMap (f x)))
    (fun x => (o x).pt.isOpen_range) (fun x _ => Set.mem_iUnion.mpr ⟨x,m x⟩)
  apply noeth_cover (fun i : t => f i) _ (fun i => n i)
  intro x
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (c (Set.mem_univ x))
  exact ⟨⟨i,hi⟩,hx⟩

private lemma noeth_spec {A B : CommAlgCat.{0} k} {φ : A ⟶ B}
    (h : φ.hom.toRingHom.FiniteType)
    (ha : ∀ (ι : Type) [Finite ι], NoetherianSpace (AffSpace (Spec A) ι).Pt) :
    NoetherianSpace (Spec B).Pt := by
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun x => (φ.hom.commutes x).symm
  obtain ⟨ι,_,f,s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp (show Algebra.FiniteType A B from h)
  let g : AffSpace.Poly A ι ⟶ B := CommAlgCat.ofHom (f.restrictScalars k)
  have := ha ι
  have := (OpenImm.of_isIso (AffSpace.ofSpec A ι)).pt.isInducing.noetherianSpace
  exact ((closedImm_spec g).mpr s).pt.isInducing.noetherianSpace

private lemma of_aff [CompactSpace X.Pt] (hf : LocallyFiniteExpansion (toPt X))
    (ha : ∀ (ι : Type) [Finite ι], NoetherianSpace (AffSpace X ι).Pt) :
    Studio X := by
  have := hf.scheme
  refine ⟨hf, ?_⟩
  intro Y f h
  have := h.locallyFiniteType.representable.scheme
  have := (h.quasiCompact.isQuasiCompact (isQuasiCompact X)).compact
  apply noeth_local
  intro y
  obtain ⟨c,m⟩ := Chart.cover (ptMap f y)
  obtain ⟨z,e⟩ : y ∈ Set.range (ptMap (pb.fst f c.ι)) := by
    rw [(pb.isPullback ..).range_ptMap,c.range_ptMap]; exact m
  obtain ⟨d,n⟩ := Chart.cover z
  refine ⟨_,_,d.openImm.comp (c.openImm.pb_fst f), ?_, ?_⟩
  · rw [← d.range_ptMap] at n
    obtain ⟨w,rfl⟩ := n
    exact ⟨w,by rwa [ptMap_comp]⟩
  · apply noeth_spec ((h.locallyFiniteType.pb_snd c.ι).onCharts d.x d.isChart)
    intro ι _
    have := ha ι
    exact (c.openImm.base (AffSpace.isPullback c.ι ι).flip).pt.isInducing.noetherianSpace

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma perf_expansion (X : Space k) [IsScheme X] :
    LocallyFiniteExpansion (perfection.proj p X) := by
  apply TargetLocal.of_chart LocallyFiniteExpansion (relZariski _)
  intro A x hx
  apply BaseStable.factor LocallyFiniteExpansion (hx.cartesian p) _ (pb.isPullback ..) (𝟙 _) (Category.id_comp _)
  have a := IsAffine.spec A
  apply IntegralMap.locallyFiniteExpansion
  refine UniversallyClosed.integralMap ?_ ((a.perfection p).affine a _)
  intro _ _ _ _ _ sq
  exact ((PerfectEquiv.proj p _).base sq).isHomeomorph.isClosedMap

lemma perfection (h : Studio X) : Studio (X.perfection p) := by
  have := h.scene
  have := (PerfectEquiv.proj p X).isHomeomorph.isInducing.noetherianSpace
  apply of_aff ((perf_expansion p X).comp h.expansion)
  intro ι _
  have := h.stable (show FiniteType (AffSpace.π X ι) from
    ⟨(AffSpace.smooth_π X ι).locallyFinitePresentation.locallyFiniteType,
     (AffSpace.affine_π X ι).quasiCompact⟩)
  exact ((PerfectEquiv.proj p X).base
    (AffSpace.isPullback _ _).flip).isHomeomorph.isInducing.noetherianSpace

end Studio
end OAI.NumberTheory.Langlands.AG
