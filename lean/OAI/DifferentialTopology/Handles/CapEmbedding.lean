module

public import OAI.DifferentialTopology.Handles.TraceComparison
public import OAI.DifferentialTopology.StereographicCharts

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

abbrev stereographicSplit (p : ℕ) := OrthogonalSplit (euclidean (p+1)) (euclidean p) ℝ
variable {p : ℕ} (P : stereographicSplit p)

def splitLastAxis (p : ℕ) : stereographicSplit p := splitOfDim (by simp)

def stereographicCap (r : ℝ) : capMaps p := fun x => P.stereographic (r • x.val)
def openCap (r : ℝ) := P.stereographic '' ball 0 r

lemma openCap_open (r) : IsOpen (openCap P r) :=
    (P.diffeoOn_stereographic.mono (subset_univ _)).image isOpen_ball

variable {r : ℝ}

lemma stereographicCap_continuousInjection (h : 0 < r) : ContinuousInjection
    (stereographicCap P r) := by
  have e := continuousOn_univ.mp P.diffeoOn_stereographic.cont
  refine ⟨by unfold stereographicCap; fun_prop, fun x y d => Subtype.ext ?_⟩
  exact smul_right_injective _ h.ne' (P.stereographic_inj d)

lemma stereographicCap_range (h : 0 < r) :
    range (stereographicCap P r) = P.stereographic '' closedBall 0 r := by
  apply Subset.antisymm
  · exact range_subset_iff.mpr fun z => ⟨r • z.val, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg h.le]
      nlinarith [z.le]), rfl⟩
  · rintro _ ⟨v, k, rfl⟩
    exact ⟨⟨r⁻¹ • v, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ h, mul_one]
      exact mem_closedBall_zero_iff.mp k)⟩, congr_arg P.stereographic (smul_inv_smul₀ h.ne' _)⟩

lemma stereographicCap_openCap (h : 0 < r) (x : unitEuclideanDisk p) :
    stereographicCap P r x ∈ openCap P r ↔ x ∉ range sphereToDisk := by
  unfold stereographicCap openCap
  rw [P.stereographic_inj.mem_set_image, mem_ball_zero_iff, norm_smul,
    Real.norm_of_nonneg h.le, not_mem_sphereToDisk_range]
  simpa using (mul_lt_mul_iff_right₀ (b :=‖x.val‖) (c := 1) h)

/-- Opposite closed cap = complement of open cap. -/
lemma stereographicCap_comp (h : 0 < r) :
    range (stereographicCap P.reflect r⁻¹) = (openCap P r)ᶜ := by
  ext x; rw [stereographicCap_range P.reflect (inv_pos.mpr h)]
  unfold openCap
  by_cases k : x = P.pole
  · subst x
    exact iff_of_false
      (by rintro ⟨v,-, d⟩; exact P.reflect.stereographic_ne v (P.reflect_reflect.symm ▸ d)) (by
        intro w; exact w ⟨0, mem_ball_self h, P.zero_stereographic⟩)
  by_cases k' : x = P.reflect.pole
  · subst x
    exact iff_of_true ⟨0, mem_closedBall_self (by positivity), P.reflect.zero_stereographic⟩
      (by rintro ⟨v,-, d⟩; exact P.stereographic_ne v d)
  obtain ⟨v, rfl⟩ : x ∈ range P.stereographic := by rw [P.range_stereographic]; exact k'
  have n : v ≠ 0 := by rintro rfl; exact k P.zero_stereographic
  rw [mem_compl_iff, P.stereographic_inj.mem_set_image,← P.reflect_stereographic n, P.reflect.stereographic_inj.mem_set_image,
     mem_closedBall_zero_iff, mem_ball_zero_iff, norm_inversion, inv_le_inv₀ (by positivity) h, not_lt]

lemma stereographicCap_sphereToDisk (h : 0 < r) (x : unitEuclideanSphere p) :
    stereographicCap P r (sphereToDisk x) = stereographicCap P.reflect r⁻¹ (sphereToDisk x) := by
  unfold stereographicCap
  rw [← P.reflect_stereographic (by simpa using (smul_ne_zero h.ne' x.ne)), inversion_smul,
    show sphereInversion (sphereToDisk x).val = x.val by simp [sphereInversion, x.unit]]
  rfl

lemma stereographicCap_compactPushout (h : 0 < r) :
    CompactPushout sphereToDisk sphereToDisk (stereographicCap P r) (stereographicCap P.reflect r⁻¹) := by
  have u := stereographicCap_continuousInjection P h
  have v := stereographicCap_continuousInjection P.reflect (inv_pos.mpr h)
  refine ⟨⟨u, v,?_⟩, continuousInjection_sphereToDisk _, continuousInjection_sphereToDisk _, fun z => ?_⟩
  · intro x y
    constructor
    · intro d
      have k : stereographicCap P r x ∉ openCap P r := by
        change stereographicCap P r x ∈ (openCap P r)ᶜ
        rw [← stereographicCap_comp P h]
        exact ⟨y, d.symm⟩
      obtain ⟨w, rfl⟩ := not_not.mp ((stereographicCap_openCap P h _).not.mp k)
      rw [stereographicCap_sphereToDisk P h] at d
      exact ⟨w, rfl, v.injective d⟩
    · rintro ⟨w, rfl, rfl⟩; exact stereographicCap_sphereToDisk P h w
  · rw [stereographicCap_range P h, stereographicCap_comp P h, mem_compl_iff]
    by_cases t : z ∈ openCap P r
    · exact .inl (image_mono ball_subset_closedBall t)
    · exact .inr t

end DifferentialTopology.Handles

end

end

end OAI
