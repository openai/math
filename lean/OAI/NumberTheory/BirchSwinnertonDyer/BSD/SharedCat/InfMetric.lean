module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Graph
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Extended rank metric on arrows and subobjects

Open scope `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ERankMetric` for `EMetricSpace` instances on
`X ⟶ Y`, `End X`, and `Subobject X` for a category with `LengthInf`.
Only use in the absence of other topologies (e.g. `Length` or `CostCat`).
For categories `C` with `Length` and `D` with `LengthInf`, one may open both
`RankMetric` and `ERankMetric` as long as domains are unambiguous.
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open scoped ENNReal

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
variable {X Y Z : C}

namespace ERankMetric

scoped instance : EMetricSpace (X ⟶ Y) where
  edist f g := erk (f - g)
  edist_self f := by simp
  edist_comm := erk_sub_comm
  edist_triangle := erk_sub_triangle
  eq_of_edist_eq_zero h := sub_eq_zero.mp ((erk_eq_zero _).mp h)

scoped instance : EMetricSpace (End X) :=
  inferInstanceAs (EMetricSpace (X ⟶ X))

scoped instance : EMetricSpace (Subobject X) where
  edist S T := edefect S T + edefect T S
  edist_self S := by simp
  edist_comm _ _ := add_comm ..
  edist_triangle S T U := by
    rw [add_add_add_comm (edefect S T), add_comm (edefect T S)]
    exact add_le_add (edefect_triangle ..) (edefect_triangle ..)
  eq_of_edist_eq_zero := by
    intro S T h
    simp only [add_eq_zero, edefect_eq_zero] at h
    exact le_antisymm h.1 h.2

end ERankMetric

open scoped ERankMetric

theorem edist_eq_erk (f g : X ⟶ Y) : edist f g = erk (f - g) := rfl

theorem edist_end_eq_erk (f g : End X) : edist f g = erk (f - g) := rfl

theorem edist_eq_edefect_add (S T : Subobject X) : edist S T = edefect S T + edefect T S := rfl

theorem edist_zero_eq_erk (f : X ⟶ Y) : edist f 0 = erk f := by rw [edist_eq_erk, sub_zero]

theorem edist_bot_eq_esize (S : Subobject X) : edist S ⊥ = esize S := by
  rw [edist_eq_edefect_add, edefect_of_le (bot_le : ⊥ ≤ S), add_zero, edefect_bot]

theorem edefect_le_edist (S T : Subobject X) : edefect S T ≤ edist S T :=
  le_self_add

theorem edist_eq_edefect {S T : Subobject X} (h : T ≤ S) : edist S T = edefect S T := by
  rw [edist_eq_edefect_add, edefect_of_le h, add_zero]

theorem continuous_erk : Continuous (erk : (X ⟶ Y) → ℝ≥0∞) := by
  have : (erk : (X ⟶ Y) → _) = fun f => edist f 0 := funext fun f => (edist_zero_eq_erk f).symm
  rw [this]
  exact continuous_id.edist continuous_const

theorem continuous_esize : Continuous (esize : Subobject X → ℝ≥0∞) := by
  have : (esize : Subobject X → _) = fun S => edist S ⊥ :=
    funext fun S => (edist_bot_eq_esize S).symm
  rw [this]
  exact continuous_id.edist continuous_const

theorem tendsto_iff_erk {ι : Type*} {l : Filter ι} {u : ι → (X ⟶ Y)} {f : X ⟶ Y} :
    Tendsto u l (𝓝 f) ↔ Tendsto (fun i => erk (u i - f)) l (𝓝 0) :=
  tendsto_iff_edist_tendsto_0

theorem edist_inf_le_add (S T U V : Subobject X) :
    edist (S ⊓ T) (U ⊓ V) ≤ edist S U + edist T V := by
  simp only [edist_eq_edefect_add]
  rw [add_add_add_comm (edefect S U)]
  exact add_le_add (edefect_inf_le ..) (edefect_inf_le ..)

theorem edist_sup_le_add (S T U V : Subobject X) :
    edist (S ⊔ T) (U ⊔ V) ≤ edist S U + edist T V := by
  simp only [edist_eq_edefect_add]
  rw [add_add_add_comm (edefect S U)]
  exact add_le_add (edefect_sup_le ..) (edefect_sup_le ..)

theorem edist_push_le (f : X ⟶ Y) (S T : Subobject X) :
    edist (S.push f) (T.push f) ≤ edist S T := by
  rw [edist_eq_edefect_add, edist_eq_edefect_add]
  exact add_le_add (edefect_push_le ..) (edefect_push_le ..)

theorem edist_pull_le (f : X ⟶ Y) (S T : Subobject Y) :
    edist (S.pull f) (T.pull f) ≤ edist S T := by
  rw [edist_eq_edefect_add, edist_eq_edefect_add]
  exact add_le_add (edefect_pull_le ..) (edefect_pull_le ..)

theorem edist_push_of_mono (f : X ⟶ Y) [Mono f] (S T : Subobject X) :
    edist (S.push f) (T.push f) = edist S T := by
  rw [edist_eq_edefect_add, edist_eq_edefect_add,
    edefect_push_of_mono, edefect_push_of_mono]

theorem edist_pull_of_epi (f : X ⟶ Y) [Epi f] (S T : Subobject Y) :
    edist (S.pull f) (T.pull f) = edist S T := by
  rw [edist_eq_edefect_add, edist_eq_edefect_add,
    edefect_pull_of_epi, edefect_pull_of_epi]

theorem edist_push_mixed_le (f g : X ⟶ Y) (S T : Subobject X) :
    edist (S.push f) (T.push g) ≤ 2 * erk (f - g) + edist S T := by
  rw [edist_eq_edefect_add, edist_eq_edefect_add, two_mul,
    add_add_add_comm (erk _)]
  exact add_le_add (edefect_push_mixed_le ..)
    (by rw [erk_sub_comm]; exact edefect_push_mixed_le ..)

theorem edist_pull_mixed_le (f g : X ⟶ Y) (S T : Subobject Y) :
    edist (S.pull f) (T.pull g) ≤ 2 * erk (f - g) + edist S T := by
  rw [edist_eq_edefect_add, edist_eq_edefect_add, two_mul,
    add_add_add_comm (erk _)]
  exact add_le_add (edefect_pull_mixed_le ..)
    (by rw [erk_sub_comm]; exact edefect_pull_mixed_le ..)

theorem edist_imageSubobject_le (f g : X ⟶ Y) :
    edist (imageSubobject f) (imageSubobject g) ≤ 2 * erk (f - g) := by
  simpa only [Subobject.push_top, edist_self, add_zero] using edist_push_mixed_le f g ⊤ ⊤

theorem edist_kernelSubobject_le (f g : X ⟶ Y) :
    edist (kernelSubobject f) (kernelSubobject g) ≤ 2 * erk (f - g) := by
  simpa only [Subobject.pull_bot, edist_self, add_zero] using edist_pull_mixed_le f g ⊥ ⊥

namespace ERankMetric

attribute [scoped fun_prop] continuous_erk continuous_esize

private theorem lip_pair {α β γ : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    [PseudoEMetricSpace γ] {f : α × β → γ}
    (h : ∀ x y, edist (f x) (f y) ≤ edist x.1 y.1 + edist x.2 y.2) :
    LipschitzWith 2 f := by
  intro x y
  rw [Prod.edist_eq, ENNReal.coe_ofNat, two_mul]
  exact (h x y).trans (add_le_add (le_max_left ..) (le_max_right ..))

theorem lipschitzWith_inf :
    LipschitzWith 2 (fun p : Subobject X × Subobject X => p.1 ⊓ p.2) :=
  lip_pair fun _ _ => edist_inf_le_add ..

theorem lipschitzWith_sup :
    LipschitzWith 2 (fun p : Subobject X × Subobject X => p.1 ⊔ p.2) :=
  lip_pair fun _ _ => edist_sup_le_add ..

scoped instance : TopologicalLattice (Subobject X) where
  continuous_inf := lipschitzWith_inf.continuous
  continuous_sup := lipschitzWith_sup.continuous

scoped instance : OrderClosedTopology (Subobject X) where
  isClosed_le' := by simpa only [inf_eq_left] using (isClosed_eq
    (continuous_inf : Continuous fun p : Subobject X × Subobject X => p.1 ⊓ p.2)
    continuous_fst)

@[scoped fun_prop] theorem continuous_edefect :
    Continuous (fun p : Subobject X × Subobject X => edefect p.1 p.2) :=
  (continuous_fst.edist continuous_inf).congr (fun _ => by
    rw [edist_eq_edefect inf_le_left, edefect_inf_of_le _ le_rfl])

theorem lipschitzWith_push (f : X ⟶ Y) : LipschitzWith 1 (Subobject.push f) :=
  fun S T => by simpa using edist_push_le f S T

theorem lipschitzWith_pull (f : X ⟶ Y) : LipschitzWith 1 (Subobject.pull f) :=
  fun S T => by simpa using edist_pull_le f S T

@[scoped fun_prop] theorem continuous_push (f : X ⟶ Y) : Continuous (Subobject.push f) :=
  (lipschitzWith_push f).continuous

@[scoped fun_prop] theorem continuous_pull (f : X ⟶ Y) : Continuous (Subobject.pull f) :=
  (lipschitzWith_pull f).continuous

scoped instance : IsUniformAddGroup (X ⟶ Y) where
  uniformContinuous_sub := (lip_pair (f := fun p => p.1 - p.2) (fun f g => by
    rw [edist_eq_erk, sub_sub_sub_comm]
    exact erk_sub_le ..)).uniformContinuous

scoped instance : IsUniformAddGroup (End X) :=
  inferInstanceAs (IsUniformAddGroup (X ⟶ X))

theorem lipschitzWith_pre (f : X ⟶ Y) : LipschitzWith 1 (fun g : Y ⟶ Z => f ≫ g) :=
  fun g g' => by
    rw [edist_eq_erk, edist_eq_erk, ENNReal.coe_one, one_mul, ← Preadditive.comp_sub]
    exact erk_comp_le_right ..

theorem lipschitzWith_post (g : Y ⟶ Z) : LipschitzWith 1 (fun f : X ⟶ Y => f ≫ g) :=
  fun f f' => by
    rw [edist_eq_erk, edist_eq_erk, ENNReal.coe_one, one_mul, ← Preadditive.sub_comp]
    exact erk_comp_le_left ..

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
  fun f g => by rw [edist_eq_erk, ENNReal.coe_ofNat]; exact edist_imageSubobject_le ..

theorem lipschitzWith_kernelSubobject :
    LipschitzWith 2 (fun f : X ⟶ Y => kernelSubobject f) :=
  fun f g => by rw [edist_eq_erk, ENNReal.coe_ofNat]; exact edist_kernelSubobject_le ..

@[scoped fun_prop] theorem continuous_imageSubobject :
    Continuous (fun f : X ⟶ Y => imageSubobject f) :=
  lipschitzWith_imageSubobject.continuous

@[scoped fun_prop] theorem continuous_kernelSubobject :
    Continuous (fun f : X ⟶ Y => kernelSubobject f) :=
  lipschitzWith_kernelSubobject.continuous

theorem lipschitzWith_push_pair :
    LipschitzWith (2 + 1) (fun p : (X ⟶ Y) × Subobject X => p.2.push p.1) :=
  LipschitzWith.uncurry
    (fun S => fun f g => by simpa [edist_eq_erk] using edist_push_mixed_le f g S S)
    lipschitzWith_push

theorem lipschitzWith_pull_pair :
    LipschitzWith (2 + 1) (fun p : (X ⟶ Y) × Subobject Y => p.2.pull p.1) :=
  LipschitzWith.uncurry
    (fun S => fun f g => by simpa [edist_eq_erk] using edist_pull_mixed_le f g S S)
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

end ERankMetric

theorem esize_graphSub (f : X ⟶ Y) : esize (graphSub f) = elen X :=
  (LengthInf.std C).size_graphSub f

theorem edefect_graphSub (f g : X ⟶ Y) :
    edefect (graphSub f) (graphSub g) = erk (f - g) := by
  exact (LengthInf.std C).defect_graphSub f g

theorem edist_graphSub (f g : X ⟶ Y) :
    edist (graphSub f) (graphSub g) = 2 * erk (f - g) := by
  rw [edist_eq_edefect_add, edefect_graphSub, edefect_graphSub, erk_sub_comm g, two_mul]

theorem eisClosed_range_graphSub :
    IsClosed (Set.range (graphSub : (X ⟶ Y) → _)) := by
  rw [range_graphSub, _root_.Set.ofPred_and]
  exact (isClosed_eq (continuous_id.inf continuous_const) continuous_const).inter
    (isClosed_eq (ERankMetric.continuous_push _) continuous_const)

namespace ERankMetric

theorem lipschitzWith_graphSub : LipschitzWith 2 (graphSub : (X ⟶ Y) → _) :=
  fun f g => by rw [edist_graphSub, edist_eq_erk, ENNReal.coe_ofNat]

@[scoped fun_prop] theorem continuous_graphSub : Continuous (graphSub : (X ⟶ Y) → _) :=
  lipschitzWith_graphSub.continuous

theorem isUniformEmbedding_graphSub : IsUniformEmbedding (graphSub : (X ⟶ Y) → _) :=
  (show AntilipschitzWith 1 graphSub from fun f g => by
    rw [ENNReal.coe_one, one_mul, edist_eq_erk, ← edefect_graphSub]
    exact edefect_le_edist _ _).isUniformEmbedding lipschitzWith_graphSub.uniformContinuous

scoped instance [CompleteSpace (Subobject (X ⊞ Y))] : CompleteSpace (X ⟶ Y) :=
  isUniformEmbedding_graphSub.isUniformInducing.completeSpace eisClosed_range_graphSub.isComplete

scoped instance [CompleteSpace (Subobject (X ⊞ X))] : CompleteSpace (End X) :=
  inferInstanceAs (CompleteSpace (X ⟶ X))

theorem isClosed_mono : IsClosed {f : X ⟶ Y | Mono f} := by
  simpa only [Subobject.kernel_eq_bot_iff] using
    isClosed_eq (continuous_kernelSubobject (X := X) (Y := Y)) (continuous_const (y := ⊥))

theorem isClosed_epi : IsClosed {f : X ⟶ Y | Epi f} := by
  simpa only [Subobject.image_eq_top_iff] using
    isClosed_eq (continuous_imageSubobject (X := X) (Y := Y)) (continuous_const (y := ⊤))

end ERankMetric

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
