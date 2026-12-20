module

public import OAI.NumberTheory.HeckeWeil.AR.Boolean
public import OAI.NumberTheory.HeckeWeil.AR.Chain
public import OAI.NumberTheory.HeckeWeil.AR.CutProof

/-!
# Joint score interface discharge
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

section
variable {X : Type*} [Flags X] [CutTheory X] [LawTheory X] [StrikeAPI]

/-- The pairing itself satisfies a layer formula. Just use the scores representing
a common maximal flat; use layers of the first score in the product. -/
lemma layer_pair_eq (x y : X) :
    Integrable (layer (fun U => pair (ind U) y) x) ∧
    (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y := by
  obtain ⟨S, d, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := d.law zero_le_one
  have := h.finite
  let K (ω : X → ℝ) := Layers.ker (fun _ => ω y) (ω x)
  have k (ω : X → ℝ) := Layers.ker_integral (continuous_const (y := ω y)) (ω x)
  have i ω : (∫ t, K ω t) = ω x * ω y := by simpa using (k ω).2
  have n ω : (∫ t, ‖K ω t‖) = |ω x * ω y| := by
    have e t : ‖K ω t‖ = ((Ioc 0 (ω x)).indicator (fun _ => |ω y|) t +
        (Ioc (ω x) 0).indicator (fun _ => |ω y|) t) := by
      simp only [K, Layers.ker, indicator_apply, mem_Ioc, Real.norm_eq_abs]
      grind
    simp only [e]
    have f (a b : ℝ) := (Continuous.integrableOn_Ioc (a := a) (b := b)
      (μ := volume) (continuous_const (y := |ω y|))).integrable_indicator measurableSet_Ioc
    rw [integral_add (f ..) (f ..)]
    simp [integral_indicator_const _ measurableSet_Ioc, abs_mul, ← add_mul]
  -- Fubini.
  have im {w} (hw : w ∈ S) : Integrable (fun ω => ω w * ω y) μ :=
    (h.lp hw).integrable_mul (h.lp hy)
  have j : Integrable (Function.uncurry K) (μ.prod volume) := by
    rw [integrable_prod_iff]
    · refine ⟨.of_forall fun ω => (k ω).1, ?_⟩
      simpa only [Function.uncurry, n] using (im hx).abs
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry K Layers.ker
      apply Measurable.sub <;> apply Measurable.ite
      all_goals first | (apply measurableSet_le <;> fun_prop) | fun_prop
  have u t : layer (fun U => pair (ind U) y) x t = ∫ ω, K ω t ∂μ := by
    have a := d.cut_mem hx t
    have b := d.anchor_mem 1
    have s : ∀ᵐ ω ∂μ, (ω (ind (cut x t)) = 1) = (t ≤ ω x) := h.seen_cut hx t
    rw [layer, ind_top, ← one_mul (pair (ind _) y), ← one_mul (pair (anchor 1) y),
      ← h.integral_mul a hy, ← h.integral_mul b hy]
    split
    · rw [← integral_sub (im a) (im b)]
      apply integral_congr_ae
      filter_upwards [s, h.ae_ind a, h.ae_anchor 1] with ω
      unfold K Layers.ker; grind
    · rw [sub_zero]
      apply integral_congr_ae
      filter_upwards [s, h.ae_ind a] with ω
      unfold K Layers.ker; grind
  rw [funext u]
  exact ⟨j.integral_prod_right,
    by simp_rw [← integral_integral_swap j, i, h.integral_mul hx hy, one_mul]⟩

lemma scoreTheory : ScoreTheory X where
  patch_flat d := d.panel_closure.flat
  scores_scale d := d.law
  chains_flat h k := by
    obtain ⟨x, p⟩ := encode_chain h
    obtain ⟨y, q⟩ := encode_chain k
    obtain ⟨S, d, hx, hy⟩ := exists_maxFlat_pair x y
    exact ⟨S, d, fun U h => p U h ▸ d.cut_mem hx _, fun U h => q U h ▸ d.cut_mem hy _⟩
  integrable_layer_pair x y := (layer_pair_eq x y).1
  integral_layer_pair x y := (layer_pair_eq x y).2

end

attribute [local instance] strikeAPI cutAPI displAPI

lemma scoreAPI : ScoreAPI := ⟨fun _ _ => scoreTheory⟩

end OAI.NumberTheory.HeckeWeil.AR
