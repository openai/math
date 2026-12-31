module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact.Measure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone

/-!
# Secant comparisons from strict quadratic form bounds
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter MeasureTheory
open scoped Topology ENNReal _root_.Matrix Matrix.Norms.Elementwise

variable {M : Mfd 4}

variable {n : ℕ}

/-- A strict derivative transfers homogeneous inequalities from tangent vectors to chords. -/
private lemma transfer {F : V n → V 4} {J : V n →L[ℝ] V 4} {x : V n}
    (hj : HasStrictFDerivAt F J x) (P : V n → V 4 → Prop)
    (scale : ∀ (a : ℝ) v w, P v w → P (a • v) (a • w)) (zero : P 0 0)
    (hp : ∀ v, ‖v‖ = 1 → ∀ᶠ p in 𝓝 (v, J v), P p.1 p.2) :
    ∀ᶠ p in 𝓝 (x, x), P (p.1-p.2) (F p.1-F p.2) := by
  have aux : ∀ᶠ e in 𝓝 (0 : V 4), ∀ v ∈ Metric.sphere (0 : V n) 1, P v (e + J v) := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro v hv
    have h : Tendsto (fun p : V 4 × V n => (p.2, p.1 + J p.2)) (𝓝 (0, v)) (𝓝 (v, J v)) := by
      rw [nhds_prod_eq, show J v = 0 + J v from (zero_add _).symm]
      exact tendsto_snd.prodMk_nhds
        (tendsto_fst.add (J.continuous.continuousAt.tendsto.comp tendsto_snd))
    exact h.eventually (hp v (mem_sphere_zero_iff_norm.mp hv))
  filter_upwards [hj.isLittleO.norm_right.tendsto_inv_smul_nhds_zero.eventually aux] with p h
  by_cases he : p.1 = p.2
  · rw [he, sub_self, sub_self]; exact zero
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  specialize h (‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  rw [map_smul, ← smul_add, sub_add_cancel] at h
  have h' := scale ‖p.1 - p.2‖ _ _ h
  rwa [smul_inv_smul₀ hn, smul_inv_smul₀ hn] at h'

/-- Pullback matrix. -/
def gram (g : Lor M) (f : V n → M) (x : V n) : Mat n n :=
  pull (g.mat (f x)) (jac (flat n) M f x)

variable {g : Lor M} {f : V n → M} {x : V n}

lemma gram_continuousAt {U : Set M} (hg : g.Regular 0 U) (hf : CdAt (flat n) M 1 f x)
    (hx : f x ∈ U) : ContinuousAt (gram g f) x :=
  (Mfd.tensorAt_flat_iff.mp ((hg.isMetricAt hx).tensorAt.pullback hf)).continuousAt

private lemma strict (hf : CdAt (flat n) M 1 f x) :
    HasStrictFDerivAt ((M.chart (f x)) ∘ f)
      (matCL 4 n (jac (flat n) M f x)) x := by
  rw [jac, (matCL _ _).apply_symm_apply]
  exact (hf.contDiffAt ((flat n).mem x) (M.mem (f x))).hasStrictFDerivAt one_ne_zero

/-- Strict inequality on the unit sphere. -/
def Below (A B : Mat n n) : Prop := ∀ v : V n, ‖v‖ = 1 → bil A v v < bil B v v

lemma chord_upper (hf : CdAt (flat n) M 1 f x) {A : Mat n n} (ha : Below (gram g f x) A) :
    ∀ᶠ p in 𝓝 (x, x), chord g (f x) (f p.1) (f p.2) ≤ bil A (p.1-p.2) (p.1-p.2) := by
  refine transfer (strict hf) (fun v w => bil (g.mat (f x)) w w ≤ bil A v v)
    ?_ ?_ ?_
  · intro a v w h
    rw [bil_smul_smul, bil_smul_smul]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · rw [bil_zero_left, bil_zero_left]
  · intro v hv
    have op : IsOpen {p : V n × V 4 | bil (g.mat (f x)) p.2 p.2 < bil A p.1 p.1} :=
      isOpen_lt (continuous_const.bil continuous_snd continuous_snd)
        (continuous_const.bil continuous_fst continuous_fst)
    rw [matCL_apply]
    apply (op.eventually_mem ?_).mono (fun _ h => le_of_lt h)
    change bil _ (_ *ᵥ v) _ < _
    rw [← bil_pull]
    exact ha v hv

lemma chord_lower (hf : CdAt (flat n) M 1 f x) {A : Mat n n} (ha : Below A (gram g f x)) :
    ∀ᶠ p in 𝓝 (x, x), bil A (p.1-p.2) (p.1-p.2) ≤ chord g (f x) (f p.1) (f p.2) := by
  refine transfer (strict hf) (fun v w => bil A v v ≤ bil (g.mat (f x)) w w)
    ?_ ?_ ?_
  · intro a v w h
    rw [bil_smul_smul, bil_smul_smul]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · rw [bil_zero_left, bil_zero_left]
  · intro v hv
    have op : IsOpen {p : V n × V 4 | bil A p.1 p.1 < bil (g.mat (f x)) p.2 p.2} :=
      isOpen_lt (continuous_const.bil continuous_fst continuous_fst)
        (continuous_const.bil continuous_snd continuous_snd)
    rw [matCL_apply]
    apply (op.eventually_mem ?_).mono (fun _ h => le_of_lt h)
    change _ < bil _ (_ *ᵥ v) _
    rw [← bil_pull]
    exact ha v hv

lemma Below.eventually {A B : Mat n n} (h : Below A B) :
    ∀ᶠ p in 𝓝 (A, B), Below p.1 p.2 := by
  have aux : ∀ᶠ p in 𝓝 (A, B), ∀ v ∈ Metric.sphere (0 : V n) 1, bil p.1 v v < bil p.2 v v := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro v hv
    exact (isOpen_lt
      (continuous_fst.fst.bil continuous_snd continuous_snd)
      (continuous_fst.snd.bil continuous_snd continuous_snd)).eventually_mem
        (h v (mem_sphere_zero_iff_norm.mp hv))
  exact aux.mono fun _ hp v hv => hp v (mem_sphere_zero_iff_norm.mpr hv)

/-- A map into a slice has positive semidefinite Gram form. -/
lemma gram_pos {U S : Set M} (hg : g.Regular 0 U) (hs : Slice g U S)
    (hf : CdAt (flat n) M 1 f x) (hm : ∀ᶠ y in 𝓝 x, f y ∈ S) :
    Matrix.PosSemidef (gram g f x) := by
  have hx := hm.self_of_nhds
  have hu := hs.cauchy.subset hx
  refine posSemidef_iff_bil.mpr ⟨(hg.isMetricAt hu).isSymm.pull _, fun v => ?_⟩
  obtain ⟨t, _, ht, e⟩ := hs.regular _ hx
  have eq : t ∘ f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hm, hf.continuousAt.tendsto.eventually e] with y hy e
    exact e.mp hy
  have hJ := (jac_comp _ ht.cdAt hf).symm.trans ((jac_congr eq).trans jac_const)
  let w := jac (flat n) M f x *ᵥ v
  have hw : jac M line t (f x) *ᵥ w = 0 := by
    rw [show w = _ from rfl, Matrix.mulVec_mulVec, hJ, Matrix.zero_mulVec]
  rw [gram, bil_pull]
  change 0 ≤ bil _ w w
  by_cases hz : w = 0
  · rw [hz, bil_zero_left]
  · by_contra! hn
    rcases (hg.good _ hu).causal_or_neg hn.le with h|h
    · have bad := ht.pos _ h hz
      rw [hw] at bad
      exact lt_irrefl _ bad
    · have bad := ht.pos _ h (neg_ne_zero.mpr hz)
      rw [Matrix.mulVec_neg, hw, neg_zero] at bad
      exact lt_irrefl _ bad

/-! ## Comparing via an injective parametrization -/

variable {m : ℕ} {p : V n → V m} {D : Set (V n)}

lemma image_le {r : V m → V n}
    (hf : ContinuousOn f D) (hr : LeftInvOn r p D) (hc : ContinuousOn r (p '' D))
    (h : ∀ x ∈ D, ∀ᶠ q in 𝓝 (x, x), q.1 ∈ D → q.2 ∈ D →
      chord g (f x) (f q.1) (f q.2) ≤ quad (p q.1 - p q.2)) :
    area g (f '' D) ≤ euclidean m (p '' D) := by
  have e : f '' D = (f ∘ r) '' (p '' D) := by
    rw [image_comp, hr.image_image]
  rw [e]
  apply Short.upper
  have hm : MapsTo r (p '' D) D := mapsTo_iff_image_subset.mpr hr.image_image.subset
  refine ⟨hf.comp hc hm, fun y hy => ?_⟩
  have t := ((hc y hy).prodMap (hc y hy)).tendsto.eventually (h _ (hm hy))
  filter_upwards [eventually_nhdsWithin_iff.mp t] with q h ha hb
  have h' : chord g _ _ _ ≤ quad (p (r q.1) - p (r q.2)) := h ⟨ha, hb⟩ (hm ha) (hm hb)
  rwa [hr.rightInvOn_image ha, hr.rightInvOn_image hb] at h'

lemma le_image {r : M → V n} (hr : LeftInvOn r f D) (hc : ContinuousOn r (f '' D))
    (h : ∀ x ∈ D, ∀ᶠ q in 𝓝 (x, x), quad (p q.1 - p q.2) ≤ chord g (f x) (f q.1) (f q.2)) :
    euclidean m (p '' D) ≤ area g (f '' D) := by
  have e : p '' D = (p ∘ r) '' (f '' D) := by
    rw [image_comp, hr.image_image]
  rw [e]
  apply Test.lower
  have hm : MapsTo r (f '' D) D := mapsTo_iff_image_subset.mpr hr.image_image.subset
  intro y hy
  have t := ((hc y hy).prodMap (hc y hy)).tendsto.eventually (h _ (hm hy))
  filter_upwards [eventually_nhdsWithin_iff.mp t] with q h ha hb
  have h' : quad _ ≤ chord g (f (r y)) (f (r q.1)) (f (r q.2)) := h ⟨ha, hb⟩
  rwa [hr.rightInvOn_image ha, hr.rightInvOn_image hb, hr.rightInvOn_image hy] at h'

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact
