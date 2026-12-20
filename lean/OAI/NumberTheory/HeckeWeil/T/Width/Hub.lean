module
public import OAI.NumberTheory.HeckeWeil.T.Width.Basic
import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth

/-!
# Hub at infinity

The width of the cloud together with a hub at distance J along the axis
is J plus half cloud width plus o(1). Prove via a general lemma on adjoining
a far site in either of two opposite directions (sum the widths).
Dominated convergence after subtracting the linear-scale term.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open MeasureTheory Filter Topology
open scoped Classical

open OAI.NumberTheory.Transcendence.TensorRate ProbabilityTheory
open OAI.NumberTheory.Transcendence.TensorRate.DiagonalPrice
open scoped RealInnerProductSpace

/-- Reflect through cloud plane. -/
def flipHub (x : Site) : Site := WithLp.toLp 2 (-x.fst, x.snd)

namespace Width

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [DecidableEq E]

private theorem large_pair {S : Finset E} (hs : S.Nonempty) {x : E} (hx : x ≠ 0) :
    Tendsto (fun r : ℝ => width (insert (r • x) S) + width (insert (-(r • x)) S) -
      2 * ‖r • x‖) atTop (𝓝 (width S)) := by
  borelize E
  let μ := stdGaussian E
  let sx (x : E) := DiagonalPrice.support (insert x S) (Finset.insert_nonempty ..)
  let s := DiagonalPrice.support S hs
  let F (r : ℝ) (g : E) := sx (r • x) g + sx (-(r • x)) g - |⟪g, r • x⟫|
  have ex y : Integrable (sx y) μ := integrable_support ..
  have ea y : Integrable (fun g => |⟪g, y⟫|) μ :=
    ((IsGaussian.integrable_fun_id (μ := μ)).inner_const y).abs
  have ef r : Integrable (F r) μ := ((ex _).add (ex _)).sub (ea _)
  have e1 r g :
      F r g = s g + max 0 (|s g| - |⟪g, r • x⟫|) := by
    have e y : sx y g = max ⟪g, y⟫ (s g) :=
      Finset.sup'_insert hs _
    dsimp only [F]; rw [e, e, inner_neg_right]
    grind
  have hlim : Tendsto (fun r => ∫ g, F r g ∂μ) atTop (𝓝 (∫ g, s g ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun g => 2 * |s g|)
      (Eventually.of_forall fun r => (ef r).aestronglyMeasurable)
      (Eventually.of_forall fun r => ae_of_all _ fun g => ?_)
      ((integrable_support ..).abs.const_mul _) ?_
    · rw [Real.norm_eq_abs, e1]; grind
    filter_upwards [ae_no_ties {x, 0}] with g hg
    have hn : 0 < |⟪g, x⟫| := abs_pos.mpr fun e => hx (hg x (by simp) 0 (by simp) (by simp [e]))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (|s g| / |⟪g, x⟫|)] with r hr
    rw [e1, inner_smul_right, abs_mul]
    rw [max_eq_left (sub_nonpos.mpr
      (((div_le_iff₀ hn).mp hr).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hn.le))),
      add_zero]
  rw [width_W, W_eq hs, meanWidth]
  refine (hlim.const_mul _).congr (fun r => ?_)
  rw [width_W, width_W, W_eq (Finset.insert_nonempty ..), W_eq (Finset.insert_nonempty ..)]
  dsimp only [F]
  rw [integral_sub _ (ea _), integral_add (ex _) (ex _),
    mul_sub, mul_add, normalized_integral_abs_inner]
  · rfl
  · exact (ex _).add (ex _)

end Width

lemma isometry_flipHub : Isometry flipHub :=
  Isometry.of_dist_eq fun x y => by
    simp [WithLp.prod_dist_eq_of_L2, flipHub]

lemma flipHub_cloud (r : ℝ) (x : Plane) : flipHub (cloud r x) = cloud r x := by
  simp [flipHub, cloud]

lemma flipHub_hub (r : ℝ) : flipHub (hub r) = -hub r := by
  apply WithLp.ofLp_injective; simp [flipHub, hub]

lemma dist_hub (u v : ℝ) : dist (hub u) (hub v) = |u - v| := by
  simp [hub, Real.dist_eq]

lemma norm_hub (u : ℝ) : ‖hub u‖ = |u| := by simp [hub]

lemma dist_cloud (r : ℝ) (x y : Plane) :
    dist (cloud r x) (cloud r y) = |r| * dist x y := by
  simp [cloud, dist_smul₀]

lemma isometry_cloud_one : Isometry (cloud 1) :=
  Isometry.of_dist_eq fun x y => by simp [dist_cloud]

namespace Width

variable [DecidableEq Site]

lemma cloud_rule (r : ℝ) (s : Finset Plane) : width (s.image (cloud r)) = |r| * width s := by
  rw [show cloud r = cloud 1 ∘ (r • ·) by ext; simp [cloud]]
  rw [← Finset.image_image, isometry isometry_cloud_one, smul]

lemma hub_rule (r : ℝ) {s : Finset Plane} (hs : s.Nonempty) :
    Tendsto (fun J => width (insert (hub J) (s.image (cloud r))) - J)
      atTop (𝓝 (|r| * width s / 2)) := by
  have hu : hub 1 ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_hub])
  rw [← cloud_rule]
  apply ((large_pair (hs.image (cloud r)) hu).div_const 2).congr'
  filter_upwards [eventually_ge_atTop 0] with J hJ
  have e := isometry isometry_flipHub (insert (hub J) (s.image (cloud r)))
  rw [Finset.image_insert, flipHub_hub, Finset.image_image,
    show flipHub ∘ cloud r = cloud r from funext (flipHub_cloud r)] at e
  rw [show J • hub 1 = hub J by apply WithLp.ofLp_injective; simp [hub], e, norm_hub,
    abs_of_nonneg hJ]
  ring

end Width

instance : WidthAPI where
  widthRules := Width.rules
  width_cloud := Width.cloud_rule
  width_hub := Width.hub_rule
  width_triangle := Width.triangle
  width_ball := Width.ball_site
  width_insert_ball := Width.insert_ball_site

end OAI.NumberTheory.HeckeWeil.T
