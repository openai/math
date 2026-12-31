module

public import OAI.NumberTheory.Langlands.CAT0DirectionalDifferential
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0ConvexMinimization
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.LinearCombination

/-!
# Gradients

By strong concavity, as in P9 first variation section.
-/

public section
open Filter Topology Set NNReal
namespace OAI.NumberTheory.Langlands

variable {X : Type*} [MetricSpace X] [CAT0 X] {f : X → ℝ}
  {o : X} {v w : CATangent o} {s : Set X}

namespace IsGeoGradient

section
omit [CAT0 X]

lemma of_eq (h : ∀ w, geoDiff f o w = pairing v w) : IsGeoGradient f o v :=
  ⟨(h v).trans (pairing_self _), fun w ↦ (h w).le⟩

lemma gap (h : IsGeoGradient f o v) (w : CATangent o) :
    geoDiff f o w - dist w 0 ^ 2 / 2 ≤
      geoDiff f o v - dist v 0 ^ 2 / 2 - dist v w ^ 2 / 2 := by
  rw [h.1, dist_sq_eq v w]
  linear_combination h.2 w

lemma unique (h : IsGeoGradient f o v) (h' : IsGeoGradient f o w) : v = w := by
  have hw := h'.gap v
  rw [dist_comm w v] at hw
  refine dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl)
  linear_combination hw + h.gap w

lemma eq (h : IsGeoGradient f o v) : v = geoGradient f o :=
  h.unique (Classical.epsilon_spec ⟨_, h⟩)

end

lemma of_gap (hf : GeoDiffAt f o)
    (h : ∀ w, geoDiff f o w - dist w 0 ^ 2 / 2 ≤
      geoDiff f o v - dist v 0 ^ 2 / 2 - dist v w ^ 2 / 2) : IsGeoGradient f o v := by
  have h0 := h 0
  rw [hf.lipschitz.zero, dist_self] at h0
  have ht : 0 ≤ (2:ℝ) := by norm_num
  have h2 := h (dilate 2 v)
  rw [hf.dilate _ ht, dist_dilate_zero _ ht, dist_comm v (dilate ..),
    dist_dilate_self _ ht, show |(2:ℝ)-1| = 1 by norm_num] at h2
  have he : geoDiff f o v = dist v 0 ^ 2 := by linarith
  refine ⟨he,fun w ↦ ?_⟩
  have hw := h w
  rw [he, dist_sq_eq v w] at hw
  linear_combination hw

lemma chord_bound (h : IsGeoGradient f o v) (hc : GeoConcaveOn s f)
    (ho : o ∈ s) (hf : LipschitzNear f o) {x : X} (hx : x ∈ s) :
    f x - f o ≤ pairing v (geoLog o x) :=
  (hc.support ho hf hx).trans (h.2 _)

lemma upper (h : IsGeoGradient f o v) (w : CATangent o) :
    geoDiff f o w ≤ dist v 0 * dist w 0 :=
  (h.2 w).trans ((le_abs_self _).trans (abs_pairing_le _ _))

lemma slope_le (h : IsGeoGradient f o v) (hf : LipschitzNear f o)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᶠ x in 𝓝 o, f x - f o ≤ K * dist x o) :
    dist v 0 ≤ K := by
  rcases (dist_nonneg (x := v) (y := 0)).eq_or_lt with hv|hv
  · exact hv ▸ hK
  apply (mul_le_mul_iff_left₀ hv).mp
  rw [← sq, ← h.1]
  have hp := v.val.represents_rep
  refine le_of_tendsto_of_tendsto (hf.ultra hp)
    ((CATangent.rep_dist hp (CATangent.rep_zero o)).const_mul _) ?_
  filter_upwards [CATangent.pos, (CATangent.rep_tendsto hp).eventually hb] with t ht hb'
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb' ht.le

lemma perturb (h : IsGeoGradient f o v) {g : X → ℝ} (h' : IsGeoGradient g o w)
    (hf : LipschitzNear f o) (hg : LipschitzNear g o) {K : ℝ≥0}
    (hs : s ∈ 𝓝 o) (hK : LipschitzOnWith K (fun x ↦ f x - g x) s) :
    dist v w ≤ K := by
  rcases (dist_nonneg (x := v) (y := w)).eq_or_lt with hv|hv
  · exact hv ▸ K.coe_nonneg
  have hlip := lipschitz_geoDiff hs hK
  have hneg := hg.const_mul (-1)
  have hfg : (fun x ↦ f x - g x) = (fun x ↦ f x + (-1)*g x) := by ext; ring
  have hdist := (lipschitzWith_iff_dist_le_mul.mp hlip) v w
  rw [Real.dist_eq, abs_le, hfg, geoDiff_add hf hneg, geoDiff_add hf hneg,
    geoDiff_const_mul hg, geoDiff_const_mul hg] at hdist
  have hv' := h'.gap v
  rw [dist_comm w v] at hv'
  apply (mul_le_mul_iff_left₀ hv).mp
  linear_combination hdist.2 + hv' + h.gap w

end IsGeoGradient

lemma GeoDiffAt.gradient (hf : GeoDiffAt f o) (hc : GeoConcaveOn univ (geoDiff f o)) :
    IsGeoGradient f o (geoGradient f o) := by
  let F (v : CATangent o) := dist v 0 ^ 2 - 2 * geoDiff f o v
  have hS : StrongGeoConvexOn 1 univ F := by
    refine ⟨hc.1, fun x hx y hy t ht ht' ↦ ?_⟩
    unfold F
    linear_combination dist_interp_sq_le x y 0 ht ht' + 2*hc.2 hx hy ht ht'
  have hF : Continuous F := by
    have := hf.lipschitz.continuous_geoDiff
    unfold F
    fun_prop
  obtain ⟨K,s,hs,hK⟩ := hf.lipschitz
  have hb (v : CATangent o) (_ : v ∈ univ) : -(K:ℝ)^2 ≤ F v := by
    have h := (lipschitz_geoDiff hs hK).dist_le_mul v 0
    rw [hf.lipschitz.zero, Real.dist_eq, abs_le] at h
    unfold F
    linear_combination 2 * h.2 + sq_nonneg (dist v 0 - (K:ℝ))
  obtain ⟨v,_,hv⟩ := hS.exists_min zero_lt_one isClosed_univ.isComplete
    ⟨0,trivial⟩ hF.continuousOn ⟨_,hb⟩
  refine Classical.epsilon_spec ⟨v, IsGeoGradient.of_gap hf fun w ↦ ?_⟩
  unfold F at hv
  linear_combination (hv w trivial)/2

lemma GeoConcaveOn.gradient (hc : GeoConcaveOn s f) (hs : s ∈ 𝓝 o)
    (hf : LipschitzNear f o) : IsGeoGradient f o (geoGradient f o) :=
  (hc.geoDiffAt hs hf).gradient (hc.geoDiff hs hf)

end OAI.NumberTheory.Langlands
