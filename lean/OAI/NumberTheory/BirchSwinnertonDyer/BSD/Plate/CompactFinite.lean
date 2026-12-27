module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.LocalFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Finite type: compact manifolds; local criterion for normal crossing opens. -/

open Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : X → Y} {y : Y}

theorem FiniteType.preimage_of_isEmbedding (hf : IsEmbedding f) {s : Set Y}
    (h : FiniteType ↥(s ∩ Set.range f)) :
    FiniteType ↥(f ⁻¹' s) := by
  apply homeomorph (hf.comp IsEmbedding.subtypeVal).toHomeomorph.symm
  rwa [Set.range_comp, Subtype.range_val, Set.image_preimage_eq_inter_range]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem BoxBasis.of_chart (hf : IsEmbedding f) (e : OpenPartialHomeomorph Y E)
    (hy : y ∈ e.source)
    (h : ∀ u ⊆ e.target, IsOpen u → Convex ℝ u →
      FiniteType ↥(u ∩ e.symm ⁻¹' Set.range f)) :
    BoxBasis f y := by
  refine ⟨_,e.open_source.mem_nhds hy,
    fun v => ∃ u ⊆ e.target, IsOpen u ∧ Convex ℝ u ∧ e.symm '' u = v, ?_, ?_, ?_⟩
  · intro t ht w hw
    obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
      (e.open_target.mem_nhds (e.map_source ht))
      ((e.symm.continuousAt (e.map_source ht)).preimage_mem_nhds (by rwa [e.left_inv ht])))
    exact ⟨_,⟨_,br.trans Set.inter_subset_left,Metric.isOpen_ball,convex_ball _ r,rfl⟩,
      ⟨_,Metric.mem_ball_self hr,e.left_inv ht⟩,
      Set.image_subset_iff.mpr (br.trans Set.inter_subset_right)⟩
  · rintro _ _ ⟨u,hu,ou,cu,rfl⟩ ⟨v,hv,ov,cv,rfl⟩
    exact ⟨_,Set.inter_subset_left.trans hu,ou.inter ov,cu.inter cv,e.symm.injOn.image_inter hu hv⟩
  · rintro _ ⟨u,hu,ou,cu,rfl⟩
    exact ⟨e.symm.isOpen_image_of_subset_source ou hu,
      .preimage_of_isEmbedding hf ((h u hu ou cu).homeomorph
        (e.symm.homeomorphOfImageSubsetSource (Set.inter_subset_left.trans hu)
          (Set.image_inter_preimage _ _ _)))⟩

theorem FiniteType.convex {u : Set E} (hu : Convex ℝ u) : FiniteType u := by
  rcases u.eq_empty_or_nonempty with rfl | ne
  · exact subsingleton _
  · have := hu.contractibleSpace ne
    exact contractible _

/-- Compact smooth manifolds have finite type. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.finiteType (A : Stage X) [CompactSpace X] :
    FiniteType X := by
  have := A.t2
  refine .of_boxBasis continuous_id (fun x => ?_)
  obtain ⟨e,h⟩ := (A.chart x).exists_map
  refine .of_chart .id e h.1 (fun u _ _ c => ?_)
  rw [Set.range_id, Set.preimage_univ, Set.inter_univ]
  exact .convex c

variable {I : Type} [Finite I]

/-- Convex open minus kernels of finitely many continuous real-linear maps to ℂ. -/
theorem FiniteType.convex_away (l : I → E →L[ℝ] ℂ) {u : Set E}
    (ou : IsOpen u) (cu : Convex ℝ u) :
    FiniteType ↥(u ∩ {x | ∀ i, l i x ≠ 0}) := by
  let c : Bool → (ℂ →L[ℝ] ℝ) := fun
    | false => Complex.reCLM
    | true => Complex.imCLM
  let d : Bool × Bool → (ℂ →L[ℝ] ℝ) := fun
    | (i,false) => c i
    | (i,true) => -c i
  have neg (z : ℂ) (hz : z ≠ 0) : ∃ j, d j z < 0 := by
    by_contra! h
    have both (i) : c i z = 0 := le_antisymm (neg_nonneg.mp (h (i,true))) (h (i,false))
    exact hz (Complex.ext (both false) (both true))
  let s (b : I → Bool × Bool) := u ∩ ⋂ i, {x | d (b i) (l i x) < 0}
  have os b : IsOpen (s b) :=
    ou.inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt ((d _).continuous.comp (l i).continuous) continuous_const)
  have cs b : Convex ℝ (s b) :=
    cu.inter (convex_iInter fun i =>
      convex_halfSpace_lt ((d (b i)).comp (l i)).isLinear 0)
  have e : u ∩ {x | ∀ i, l i x ≠ 0} = ⋃ b, s b := by
    ext x
    simp only [s, Set.mem_inter_iff, _root_.Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hx,h⟩
      choose b hb using fun i => neg _ (h i)
      exact ⟨b,hx,hb⟩
    · rintro ⟨b,hx,h⟩
      exact ⟨hx,fun i he => (h i).ne (by rw [he,map_zero])⟩
  rw [e]
  exact iUnion s os fun t _ => convex (convex_iInter fun i => convex_iInter fun _ => cs i)

/-- Embedding looks locally like a complement of such kernels in a chart
(cf. `FiniteType.convex_away`). -/
theorem BoxBasis.of_crossing (hf : IsEmbedding f) (e : OpenPartialHomeomorph Y E)
    (hy : y ∈ e.source) (l : I → E →L[ℝ] ℂ)
    (h : ∀ z ∈ e.target, e.symm z ∈ Set.range f ↔ ∀ i, l i z ≠ 0) :
    BoxBasis f y := by
  refine of_chart hf e hy fun u hu ou cu => ?_
  have m : u ∩ e.symm ⁻¹' Set.range f = u ∩ {x | ∀ i, l i x ≠ 0} := by
    ext x
    exact and_congr_right fun hx => h x (hu hx)
  rw [m]
  exact .convex_away l ou cu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
