module

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Operator metric topology on real orthogonal groups -/

@[expose] public section
noncomputable section

open Set Topology Metric

namespace OAI.Analysis.Langlands.RealOrth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "G" => E ≃ₗᵢ[ℝ] E

def op : (G) →* (E →L[ℝ] E) where
  toFun g := g.toLinearIsometry.toContinuousLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma op_apply (g : G) (x : E) : op g x = g x := rfl

lemma op_injective : Function.Injective (op (E := E)) :=
  fun _ _ h ↦ LinearIsometryEquiv.ext (fun x ↦ DFunLike.congr_fun h x)

lemma norm_op_le (g : G) : ‖op g‖ ≤ 1 :=
  (op g).opNorm_le_bound zero_le_one (by simp)

scoped instance : MetricSpace (G) := .induced op op_injective inferInstance
scoped instance : MeasurableSpace (G) := borel _
scoped instance : BorelSpace (G) := ⟨rfl⟩

lemma isEmbedding_op : IsEmbedding (op (E := E)) := ⟨⟨rfl⟩, op_injective⟩

@[fun_prop] lemma continuous_op : Continuous (op (E := E)) := isEmbedding_op.continuous

lemma dist_eq (g h : G) : dist g h = ‖op g - op h‖ := dist_eq_norm (op g) (op h)

scoped instance : ContinuousEval (G) E E :=
  ⟨(continuous_op.comp continuous_fst).clm_apply continuous_snd⟩

scoped instance : MulAction (G) E where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

scoped instance : ContinuousSMul (G) E := ⟨continuous_eval⟩

scoped instance (r : ℝ) : MulAction (G) (closedBall (0:E) r) where
  smul g x := ⟨g x.val, by simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using x.property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma val_smul (g : G) {r : ℝ} (x : closedBall (0:E) r) :
    (g • x).val = g x.val := rfl

scoped instance (r : ℝ) : ContinuousSMul (G) (closedBall (0:E) r) :=
  ⟨continuous_induced_rng.mpr (continuous_fst.eval continuous_snd.subtype_val)⟩

lemma lipschitz_inv : LipschitzWith 1 (fun g : G ↦ g⁻¹) := by
  refine .of_dist_le_mul fun g h ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_comm g h, dist_eq, dist_eq]
  have eq : op g⁻¹ - op h⁻¹ = op g⁻¹ * (op h - op g) * op h⁻¹ := by
    rw [mul_sub, sub_mul, mul_assoc, ← map_mul op h h⁻¹, ← map_mul op g⁻¹ g]
    simp
  rw [eq]
  refine (norm_mul_le ..).trans ?_
  refine (mul_le_mul (norm_mul_le ..) (norm_op_le _) (norm_nonneg _) (by positivity)).trans ?_
  simpa using mul_le_mul_of_nonneg_right (norm_op_le g⁻¹) (norm_nonneg (op h - op g))

scoped instance : IsTopologicalGroup (G) where
  continuous_inv := lipschitz_inv.continuous
  continuous_mul := isEmbedding_op.continuous_iff.mpr
    ((continuous_op.comp continuous_fst).mul (continuous_op.comp continuous_snd))

section Finite
variable [FiniteDimensional ℝ E]

lemma range_op : range (op (E := E)) = ⋂ x : E, {f | ‖f x‖ = ‖x‖} := by
  ext f
  rw [mem_iInter]
  constructor
  · rintro ⟨g,rfl⟩ x
    exact g.norm_map x
  · intro h
    let g : E →ₗᵢ[ℝ] E := ⟨f.toLinearMap,h⟩
    have hs := LinearMap.surjective_of_injective (f := g.toLinearMap) g.injective
    exact ⟨.ofSurjective g hs, ContinuousLinearMap.ext fun _ ↦ rfl⟩

scoped instance : CompactSpace (G) := by
  constructor
  rw [isEmbedding_op.isCompact_iff, image_univ]
  refine (isCompact_closedBall 0 1).of_isClosed_subset ?_ ?_
  · rw [range_op]
    refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
    fun_prop
  · rintro _ ⟨g,rfl⟩
    simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using norm_op_le g

lemma continuous_iff {X : Type*} [TopologicalSpace X] {g : X → (G)} :
    Continuous g ↔ ∀ x : E, Continuous (fun s ↦ g s x) := by
  rw [isEmbedding_op.continuous_iff, continuous_clm_apply]
  rfl

end Finite

lemma dist_sq_lower (g : G) (hg : dist g 1 ≤ 1 / 2) :
    3 / 2 * dist g 1 ≤ dist (g * g) 1 := by
  rw [dist_eq, map_one] at hg
  rw [dist_eq, dist_eq, map_one, map_mul]
  have eq : op g * op g - 1 - (op g - 1) * (op g - 1) = (2:ℝ) • (op g - 1) := by
    rw [two_smul ℝ, sub_mul, mul_sub, one_mul, mul_one]
    abel
  have h := norm_sub_le (op g * op g - 1) ((op g - 1) * (op g - 1))
  rw [eq, norm_smul] at h
  norm_num at h
  linarith [(norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg (op g - 1)))]

lemma nss : ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup (G), (H : Set (G)) ⊆ U → H = ⊥ := by
  refine ⟨closedBall 1 (1 / 2), closedBall_mem_nhds _ (by norm_num), ?_⟩
  intro H h
  let f (g : H) := dist (g.val) 1
  have half (g : H) : f g ≤ 1 / 2 := h g.property
  have bd : BddAbove (range f) := ⟨1/2, by rintro _ ⟨g,rfl⟩; exact half g⟩
  let s := ⨆ g, f g
  have hs : s ≤ s / (3 / 2) := by
    refine ciSup_le fun g ↦ (le_div_iff₀' (by norm_num)).mpr ?_
    exact (dist_sq_lower g.val (half g)).trans (le_ciSup bd (g*g))
  exact le_bot_iff.mp fun g hg ↦ dist_le_zero.mp ((le_ciSup bd ⟨g,hg⟩).trans (by change s ≤ _; linarith))

end OAI.Analysis.Langlands.RealOrth
