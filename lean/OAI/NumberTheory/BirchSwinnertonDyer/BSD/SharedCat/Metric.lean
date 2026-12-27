module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Graph
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Rank metric on arrows

Open scope `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RankMetric` for `NormedAddCommGroup (X ⟶ Y)` and
`NormedAddCommGroup (End X)`. Use only in the absence of other topologies or
norms on morphisms; in particular beware diamonds when working on concrete
categories or categories with e.g. `CostCat`. For those one may prefer direct
lemmas about rank.

Subobjects have their metric unconditionally (see [length definitions](LengthDefs.lean)).
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open scoped NNReal

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
variable {X Y Z : C}

namespace RankMetric

scoped instance : NormedAddCommGroup (X ⟶ Y) where
  norm := rk
  dist f g := rk (f - g)
  dist_self f := by simp
  dist_comm := rk_sub_comm
  dist_triangle := rk_sub_triangle
  eq_of_dist_eq_zero h := sub_eq_zero.mp ((rk_eq_zero _).mp h)
  dist_eq f g := by rw [add_comm, ← sub_eq_add_neg, rk_sub_comm]

scoped instance : NormedAddCommGroup (End X) :=
  inferInstanceAs (NormedAddCommGroup (X ⟶ X))

end RankMetric

open scoped RankMetric

theorem norm_eq_rk (f : X ⟶ Y) : ‖f‖ = rk f := rfl

theorem dist_eq_rk (f g : X ⟶ Y) : dist f g = rk (f - g) := rfl

theorem norm_end_eq_rk (f : End X) : ‖f‖ = rk f := rfl

theorem dist_end_eq_rk (f g : End X) : dist f g = rk (f - g) := rfl

theorem tendsto_iff_rk {ι : Type*} {l : Filter ι} {u : ι → (X ⟶ Y)} {f : X ⟶ Y} :
    Tendsto u l (𝓝 f) ↔ Tendsto (fun i => rk (u i - f)) l (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero

theorem continuous_rk : Continuous (rk : (X ⟶ Y) → ℝ) := continuous_norm

namespace RankMetric

attribute [scoped fun_prop] continuous_rk

theorem lipschitzWith_pre (f : X ⟶ Y) : LipschitzWith 1 (fun g : Y ⟶ Z => f ≫ g) :=
  .of_dist_le_mul fun g g' => by
    rw [dist_eq_rk, dist_eq_rk, NNReal.coe_one, one_mul, ← Preadditive.comp_sub]
    exact rk_comp_le_right ..

theorem lipschitzWith_post (g : Y ⟶ Z) : LipschitzWith 1 (fun f : X ⟶ Y => f ≫ g) :=
  .of_dist_le_mul fun f f' => by
    rw [dist_eq_rk, dist_eq_rk, NNReal.coe_one, one_mul, ← Preadditive.sub_comp]
    exact rk_comp_le_left ..

theorem lipschitzWith_comp :
    LipschitzWith (1 + 1) (fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) :=
  LipschitzWith.uncurry lipschitzWith_post lipschitzWith_pre

@[scoped fun_prop] theorem continuous_comp :
    Continuous (fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) :=
  lipschitzWith_comp.continuous

scoped instance : IsTopologicalRing (End X) where
  continuous_add := continuous_add
  continuous_neg := continuous_neg
  continuous_mul :=
    (continuous_comp (X := X) (Y := X) (Z := X)).comp continuous_swap

theorem lipschitzWith_imageSubobject :
    LipschitzWith 2 (fun f : X ⟶ Y => imageSubobject f) :=
  .of_dist_le_mul fun f g => by rw [dist_eq_rk, NNReal.coe_ofNat]; exact dist_imageSubobject_le ..

theorem lipschitzWith_kernelSubobject :
    LipschitzWith 2 (fun f : X ⟶ Y => kernelSubobject f) :=
  .of_dist_le_mul fun f g => by rw [dist_eq_rk, NNReal.coe_ofNat]; exact dist_kernelSubobject_le ..

@[scoped fun_prop] theorem continuous_imageSubobject :
    Continuous (fun f : X ⟶ Y => imageSubobject f) :=
  lipschitzWith_imageSubobject.continuous

@[scoped fun_prop] theorem continuous_kernelSubobject :
    Continuous (fun f : X ⟶ Y => kernelSubobject f) :=
  lipschitzWith_kernelSubobject.continuous

theorem lipschitzWith_push_pair :
    LipschitzWith (2 + 1) (fun p : (X ⟶ Y) × Subobject X => p.2.push p.1) :=
  LipschitzWith.uncurry
    (fun S => .of_dist_le_mul fun f g => by simpa [dist_eq_rk] using dist_push_mixed_le f g S S)
    lipschitzWith_push

theorem lipschitzWith_pull_pair :
    LipschitzWith (2 + 1) (fun p : (X ⟶ Y) × Subobject Y => p.2.pull p.1) :=
  LipschitzWith.uncurry
    (fun S => .of_dist_le_mul fun f g => by simpa [dist_eq_rk] using dist_pull_mixed_le f g S S)
    lipschitzWith_pull

@[scoped fun_prop] theorem continuous_push_pair :
    Continuous (fun p : (X ⟶ Y) × Subobject X => p.2.push p.1) :=
  lipschitzWith_push_pair.continuous

@[scoped fun_prop] theorem continuous_pull_pair :
    Continuous (fun p : (X ⟶ Y) × Subobject Y => p.2.pull p.1) :=
  lipschitzWith_pull_pair.continuous

@[scoped fun_prop] theorem continuous_imageSubobject_of
    {α : Type*} [TopologicalSpace α] {f : α → (X ⟶ Y)} (h : Continuous f) :
    Continuous (fun a => imageSubobject (f a)) :=
  continuous_imageSubobject.comp h

@[scoped fun_prop] theorem continuous_kernelSubobject_of
    {α : Type*} [TopologicalSpace α] {f : α → (X ⟶ Y)} (h : Continuous f) :
    Continuous (fun a => kernelSubobject (f a)) :=
  continuous_kernelSubobject.comp h

end RankMetric

theorem size_graphSub (f : X ⟶ Y) : size (graphSub f) = len X :=
  (Length.std C).size_graphSub f

theorem dirDist_graphSub (f g : X ⟶ Y) :
    dirDist (graphSub f) (graphSub g) = rk (f - g) := by
  rw [dirDist_eq_defect]
  exact (Length.std C).defect_graphSub f g

theorem dist_graphSub (f g : X ⟶ Y) :
    dist (graphSub f) (graphSub g) = 2 * rk (f - g) := by
  rw [dist_eq_dirDist_add, dirDist_graphSub, dirDist_graphSub, rk_sub_comm g, two_mul]

theorem isClosed_range_graphSub :
    IsClosed (Set.range (graphSub : (X ⟶ Y) → _)) := by
  rw [range_graphSub, _root_.Set.ofPred_and]
  exact (isClosed_eq (continuous_id.inf continuous_const) continuous_const).inter
    (isClosed_eq (continuous_push _) continuous_const)

namespace RankMetric

theorem lipschitzWith_graphSub : LipschitzWith 2 (graphSub : (X ⟶ Y) → _) :=
  .of_dist_le_mul fun f g => by rw [dist_graphSub, dist_eq_rk, NNReal.coe_ofNat]

@[scoped fun_prop] theorem continuous_graphSub : Continuous (graphSub : (X ⟶ Y) → _) :=
  lipschitzWith_graphSub.continuous

theorem isUniformEmbedding_graphSub : IsUniformEmbedding (graphSub : (X ⟶ Y) → _) :=
  (AntilipschitzWith.of_le_mul_dist (K := 1) fun f g => by
    rw [NNReal.coe_one, one_mul, dist_eq_rk, ← dirDist_graphSub]
    exact dirDist_le_dist _ _).isUniformEmbedding lipschitzWith_graphSub.uniformContinuous

scoped instance [Length.Complete C] : CompleteSpace (X ⟶ Y) :=
  isUniformEmbedding_graphSub.isUniformInducing.completeSpace isClosed_range_graphSub.isComplete

scoped instance [Length.Complete C] : CompleteSpace (End X) :=
  inferInstanceAs (CompleteSpace (X ⟶ X))

theorem isClosed_mono : IsClosed {f : X ⟶ Y | Mono f} := by
  simpa only [rk_eq_len_source_iff] using
    isClosed_eq (continuous_rk (X := X) (Y := Y)) (continuous_const (y := len X))

theorem isClosed_epi : IsClosed {f : X ⟶ Y | Epi f} := by
  simpa only [rk_eq_len_target_iff] using
    isClosed_eq (continuous_rk (X := X) (Y := Y)) (continuous_const (y := len Y))

theorem isClosed_isIso : IsClosed {f : X ⟶ Y | IsIso f} := by
  have h : {f : X ⟶ Y | IsIso f} = {f | Mono f} ∩ {f | Epi f} := by
    ext f
    change IsIso f ↔ Mono f ∧ Epi f
    exact ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ => isIso_of_mono_of_epi _⟩
  rw [h]
  exact isClosed_mono.inter isClosed_epi

theorem dist_inv (f g : X ⟶ Y) [IsIso f] [IsIso g] : dist (inv f) (inv g) = dist f g := by
  rw [dist_eq_rk, dist_eq_rk, ← rk_epi_comp g (inv f - inv g), ← rk_comp_mono _ f,
    Preadditive.comp_sub, Preadditive.sub_comp, IsIso.hom_inv_id, Category.assoc,
    IsIso.inv_hom_id, Category.id_comp, Category.comp_id, rk_sub_comm]

end RankMetric

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
