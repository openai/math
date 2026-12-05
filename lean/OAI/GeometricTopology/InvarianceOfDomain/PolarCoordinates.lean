module

public import OAI.GeometricTopology.InvarianceOfDomain.ManifoldPoints
public import Mathlib.Topology.Compactification.OnePoint.Sphere

namespace OAI

@[expose] public section

namespace GeometricTopology.InvarianceOfDomain.Point
open Function Set Topology TopologicalSpace Metric Filter Bornology
open scoped OnePoint
set_option autoImplicit false
noncomputable section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] Classical.propDecidable
def invertRadius (x : E) := ‖x‖⁻¹ • ‖x‖⁻¹ • x
omit [FiniteDimensional ℝ E] in
theorem norm_invertRadius (x : E) : ‖invertRadius x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl|e; simp [invertRadius]
  have k : 0 ≤ ‖x‖⁻¹ := by positivity
  rw [invertRadius, norm_smul_of_nonneg k, norm_smul_of_nonneg k, inv_mul_cancel₀ (norm_ne_zero_iff.mpr e), mul_one]

def project (x : OnePoint E) : OnePoint E := OnePoint.rec (↑(0 : E))
    (fun x => if x = (0 : E) then ∞ else ↑(invertRadius x)) x
omit [FiniteDimensional ℝ E] in
lemma def_coe (x : E) : project (E := E) ↑x = if x = 0 then ∞ else ↑(invertRadius x) := rfl
omit [FiniteDimensional ℝ E] in
theorem inversion_involutive : Involutive (project : OnePoint E → OnePoint E) := by
  refine OnePoint.forall.mpr ⟨?_, fun x => ?_⟩
  · change project (E := E) ↑(0 : E) =∞; rw [def_coe, ite_eq_left rfl]
  rw [def_coe]; by_cases e : x = 0
  · subst x; rw [ite_eq_left rfl]; rfl
  have d := norm_ne_zero_iff.mpr e
  rw [ite_eq_right e, def_coe, ite_eq_right (norm_ne_zero_iff.mp ((norm_invertRadius x).symm ▸ inv_ne_zero d))]
  exact congrArg (OnePoint.some) (by
    dsimp only [invertRadius]; simp_rw [(show ‖‖x‖⁻¹ • _‖=‖x‖⁻¹ from norm_invertRadius x)]
    rw [inv_inv, smul_inv_smul₀ d, smul_inv_smul₀ d])

theorem cont : Continuous (project : OnePoint E → OnePoint E) := by
  apply (OnePoint.continuous_iff _).mpr; constructor
  · rw [coclosedCompact_eq_cocompact]
    refine tendsto_def.mpr (fun s v => ?_)
    obtain ⟨ε, i, t⟩ := Metric.mem_nhds_iff.mp (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (x := (0 : E)) v)
    filter_upwards [ (isCompact_closedBall (0 : E) ε⁻¹).compl_mem_cocompact ] with x t0
    have h : ε⁻¹ < ‖x‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr t0)
    rw [mem_preimage, def_coe, ite_eq_right (norm_pos_iff.mp ((inv_pos.mpr i).trans h))]
    exact t (mem_ball_zero_iff.mpr (by rw [norm_invertRadius]; simpa using inv_strictAnti₀ (inv_pos.mpr i) h))
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : x = 0
  · subst x; rw [ContinuousAt, def_coe, ite_eq_left rfl, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨v, c⟩
    obtain ⟨R, w⟩ := c.isBounded.exists_norm_le
    let δ := max R 1
    have i : 0 < δ := zero_lt_one.trans_le (le_max_right ..)
    filter_upwards [ball_mem_nhds (0 : E) (inv_pos.mpr i)] with x t
    rw [def_coe]
    split_ifs with k; exact Or.inr rfl
    refine Or.inl (mem_image_of_mem (fun x : E => (↑x : OnePoint E)) (show invertRadius x ∉ C from fun h => ?_))
    apply not_lt_of_ge ((w _ h).trans (le_max_left R 1))
    rw [norm_invertRadius]; simpa only [inv_inv] using inv_strictAnti₀ (norm_pos_iff.mpr k) (mem_ball_zero_iff.mp t)
  apply (OnePoint.continuous_coe.continuousAt.comp (show ContinuousAt invertRadius x from by
    unfold invertRadius; fun_prop (disch := exact norm_ne_zero_iff.mpr h))).congr
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show x ∉ {(0 : E)} from h)] with x h
  symm; rw [def_coe, ite_eq_right (show x ≠ 0 from h)]
  rfl

/-- Exchange the origin and infinity in the exact ambient sphere. Works for all norms, not only
inner product norms. -/
def inversionHomeomorph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : OnePoint E ≃ₜ OnePoint E :=
 ⟨⟨project, project, inversion_involutive, inversion_involutive⟩, cont, cont⟩

abbrev point (x : E) := OnePoint.some x
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp] theorem point_mem {s : Set E} (x : E) : point x ∈ point '' s ↔ x ∈ s :=
  OnePoint.coe_injective.mem_set_image
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp] theorem far_free {s : Set E} : ∞ ∉ point '' s := OnePoint.infty_notMem_image_coe

@[simp] theorem earth_far : inversionHomeomorph E ∞ = point 0 := rfl
@[simp] theorem far_earth : inversionHomeomorph E (point 0) =∞ := inversion_involutive (∞: OnePoint E)
@[simp] theorem earth_earth (x : OnePoint E) : inversionHomeomorph E (inversionHomeomorph E x) = x := inversion_involutive x

theorem image_compl_ball (ε : ℝ) (h : 0<ε) : inversionHomeomorph E ''
    (point '' closedBall (0 : E) ε) =
    (point '' ball (0 : E) ε⁻¹)ᶜ := by
  ext x; rw [Homeomorph.image_eq_preimage_symm]; change project x ∈ point '' closedBall (0 : E) ε ↔ x ∉ point '' ball (0 : E) ε⁻¹
  induction x using OnePoint.rec with
  | infty => exact iff_of_true (point_mem (0 : E) |>.2 (mem_closedBall_self h.le)) far_free
  | coe x =>
    rcases eq_or_ne x 0 with rfl|e
    · change inversionHomeomorph E (point 0) ∈ point '' closedBall (0 : E) ε ↔ _
      rw [far_earth]; exact iff_of_false far_free (fun u => u ((point_mem _).2 (mem_ball_self (inv_pos.mpr h))))
    rw [def_coe, ite_eq_right e]
    change point (invertRadius x) ∈ point '' closedBall (0 : E) ε ↔ point x ∉ point '' ball (0 : E) ε⁻¹; rw [point_mem, point_mem, mem_ball_zero_iff, mem_closedBall_zero_iff, norm_invertRadius, not_lt]
    constructor
    · intro m; simpa using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr e)) m
    intro m; simpa using inv_anti₀ (inv_pos.mpr h) m

theorem invert_shell (ε : ℝ) (h : 0<ε) : inversionHomeomorph E '' (point '' Metric.sphere (0 : E) ε) =
    point '' Metric.sphere (0 : E) ε⁻¹ := by
  ext x; rw [Homeomorph.image_eq_preimage_symm]; change project x ∈ point '' Metric.sphere (0 : E) ε ↔ _
  induction x using OnePoint.rec with
  | infty => exact iff_of_false (fun u => h.ne' (by simpa using Eq.symm (mem_sphere_zero_iff_norm.mp ((point_mem 0).1 u)))) far_free
  | coe x =>
    rcases eq_or_ne x 0 with rfl|e
    · change inversionHomeomorph E (point 0) ∈ point '' Metric.sphere (0 : E) ε ↔ _
      rw [far_earth]; exact iff_of_false far_free (fun u => (inv_pos.mpr h).ne (by simpa using mem_sphere_zero_iff_norm.mp ((point_mem 0).1 u)))
    rw [def_coe, ite_eq_right e]; change point (invertRadius x) ∈ point '' Metric.sphere (0 : E) ε ↔ point x ∈ point '' Metric.sphere (0 : E) ε⁻¹; rw [point_mem, point_mem, mem_sphere_zero_iff_norm, norm_invertRadius, mem_sphere_zero_iff_norm, inv_eq_iff_eq_inv]

scoped instance metric : MetricSpace (OnePoint E) := by
  letI : MetrizableSpace (OnePoint E) := (onePointEquivSphereOfFinrankEq (V := E) (ι := Fin (Module.finrank ℝ E+1))
    (by simp)).isEmbedding.metrizableSpace
  exact TopologicalSpace.metrizableSpaceMetric _

theorem polar_charts (_d : Module.finrank ℝ E = n) (x : OnePoint E) :
    ∃ e : E → OnePoint E, IsOpenEmbedding e ∧ x ∈ range e := by
  induction x using OnePoint.rec with
  | infty => exact ⟨inversionHomeomorph E ∘ point, (inversionHomeomorph E).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe, 0, far_earth⟩
  | coe x => exact ⟨point, OnePoint.isOpenEmbedding_coe, x, rfl⟩

theorem euclideanAt (d : Module.finrank ℝ E = n) (x : OnePoint E) : EuclideanAt n x := by
  obtain ⟨p, k, b, rfl⟩ := polar_charts d x; exact EuclideanAt.of_model d k _

scoped instance locallyPathConnected : LocallyPathConnectedSpace (OnePoint E) := by
  constructor; intro x; rw [hasBasis_self]
  obtain ⟨p, k, b, rfl⟩ := polar_charts rfl x
  intro U h
  obtain ⟨s, ⟨v, h⟩, d⟩ := (path_connected_basis b).mem_iff.mp (k.continuous.continuousAt.preimage_mem_nhds h)
  exact ⟨_, k.isOpenMap.image_mem_nhds v, h.image k.continuous, image_subset_iff.mpr d⟩

end
end GeometricTopology.InvarianceOfDomain.Point

end

end OAI
