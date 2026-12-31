module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPushProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Causality on the rough edge

Here we prove the rough-edge causal facts à la CLK W4,
as packaged for the visibility arguments in `RoughAPI`.

- Directional estimate in edge coordinates: integrate the
  inverse square root singularity across zero and exploit the screen
  decomposition to get the essential extra velocity factor for
  the push-up criterion. We also obtain the usual Hölder bound.
- Angular estimate and chord shortcut in edge coordinates.
- Globalization with fitted edge charts: widening, past properties,
  face order and corner shortcuts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
noncomputable section

/-!
## Directional estimate at the rough edge

The bound `‖∂H‖ ≲ |y|⁻¹ᐟ²` gives the natural modulus along a transverse
line (we use mean value comparisons on each side of zero). But this
alone wouldn't give push-up. As in W3b, in the double-null formula one can
absorb the worst variation with a factor of velocity towards
the face, when tested on causal vectors. Indeed the purely screen
term is controlled via small screen speed, changes in the shift
are cheaper and the null-coordinate term already has this factor.
-/

section
namespace Edge

open Filter Set Lor.Shift
open scoped Topology Matrix.Norms.Elementwise

section MeanValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {B : ℝ → ℝ} {S : Set ℝ}

/-- A derivative comparison valid through zero by continuity. -/
structure Comparison (f : ℝ → E) (B : ℝ → ℝ) (S : Set ℝ) : Prop where
  cf : ContinuousOn f S
  cB : ContinuousOn B S
  bound : ∀ t ∈ S, t ≠ 0 →
    ∃ v b, HasDerivAt f v t ∧ HasDerivAt B b t ∧ ‖v‖ ≤ b

variable {a b : ℝ}

lemma Comparison.side (h : Comparison f B S) (ab : a ≤ b)
    (s : Icc a b ⊆ S) (nz : 0 ∉ Ioo a b) :
    ‖f b - f a‖ ≤ B b - B a := by
  rcases ab.eq_or_lt with rfl | ab
  · simp
  have : (𝓝[Ioc a b] a).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT ab]; infer_instance
  -- Approach a from the right so the derivative test needn't hold at a.
  have cf := ((h.cf.mono s) a (left_mem_Icc.mpr ab.le)).mono Ioc_subset_Icc_self
  have cb := ((h.cB.mono s) a (left_mem_Icc.mpr ab.le)).mono Ioc_subset_Icc_self
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub cf).norm (tendsto_const_nhds.sub cb)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have sub := (Icc_subset_Icc hx.1.le (le_refl b)).trans s
  have d (t : ℝ) (ht : t ∈ Ico x b) :
      HasDerivAt f (deriv f t) t ∧ HasDerivAt B (deriv B t) t ∧ ‖deriv f t‖ ≤ deriv B t := by
    obtain ⟨_, _, df, db, k⟩ := h.bound _ (sub (Ico_subset_Icc_self ht))
      (ne_of_mem_of_not_mem (show t ∈ Ioo a b from ⟨hx.1.trans_le ht.1, ht.2⟩) nz)
    rw [df.deriv, db.deriv]
    exact ⟨df, db, k⟩
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    ((h.cf.mono sub).sub (continuousOn_const (c := f x)))
    (fun t ht => ((d t ht).1.sub_const _).hasDerivWithinAt)
    (by simp)
    ((h.cB.mono sub).sub (continuousOn_const (c := B x)))
    (fun t ht => ((d t ht).2.1.sub_const _).hasDerivWithinAt)
    (fun t ht => (d t ht).2.2)
    (right_mem_Icc.mpr hx.2)

lemma Comparison.le (h : Comparison f B S) (ab : a ≤ b) (s : Icc a b ⊆ S) :
    ‖f b - f a‖ ≤ B b - B a := by
  by_cases hz : 0 ∈ Ioo a b
  · have l := h.side hz.1.le ((Icc_subset_Icc le_rfl hz.2.le).trans s) (by simp)
    have r := h.side hz.2.le ((Icc_subset_Icc hz.1.le le_rfl).trans s) (by simp)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f 0) _).trans
      ((add_le_add r l).trans (sub_add_sub_cancel _ _ _).le)
  · exact h.side ab s hz

lemma Comparison.modulus (h : Comparison f B (uIcc a b)) :
    ‖f b - f a‖ ≤ |B b - B a| := by
  rcases le_total a b with ab | ba
  · exact (h.le ab Icc_subset_uIcc).trans (le_abs_self _)
  · rw [norm_sub_rev, abs_sub_comm]
    exact (h.le ba Icc_subset_uIcc').trans (le_abs_self _)

lemma root_eq (t : ℝ) : root 0 t * |root 0 t| = 4 * t := by
  unfold root
  split
  · rename_i h
    rw [add_zero, Real.sqrt_zero, sub_zero, abs_of_nonneg (by positivity)]
    linarith only [Real.sq_sqrt h]
  · rename_i h
    rw [add_zero, Real.sqrt_zero, zero_sub, mul_neg, abs_neg, abs_of_nonneg (by positivity)]
    linarith only [Real.sq_sqrt (show 0 ≤ -t from neg_nonneg.mpr (le_of_not_ge h))]

lemma root_sq (t : ℝ) : |root 0 t| ^ 2 = 4 * |t| := by
  simpa only [abs_mul, abs_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), sq]
    using congrArg abs (root_eq t)

lemma strong (s t : ℝ) (ts : t ≤ s) :
    (s - t) * (|s| + |t|) ≤ 2 * (s * |s| - t * |t|) := by
  have k : 0 ≤ (s + t) * (|s| - |t|) := by
    rcases le_total 0 (s + t) with h | h
    · refine mul_nonneg h (sub_nonneg.mpr (abs_le.mpr ⟨?_, ts.trans (le_abs_self _)⟩))
      linarith only [h, le_abs_self s]
    · apply mul_nonneg_of_nonpos_of_nonpos h
      rw [sub_nonpos, abs_le]
      constructor <;> linarith only [ts, h, neg_le_abs t]
  linarith only [k]

lemma root_aux (a b : ℝ) (h : root 0 a ≤ root 0 b) :
    |root 0 b - root 0 a| * (|root 0 b| + |root 0 a|) ≤ 8 * |b - a| := by
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  refine (strong _ _ h).trans ?_
  rw [root_eq, root_eq]
  linarith only [le_abs_self (b - a)]

lemma root_modulus (a b : ℝ) :
    |root 0 b - root 0 a| * √(|a| + |b - a|) ≤ 8 * |b - a| := by
  have h : √(|a| + |b - a|) ≤ |root 0 b| + |root 0 a| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, root_sq, root_sq]
    have k : 0 ≤ 2 * |root 0 b| * |root 0 a| := by positivity
    linarith only [k, abs_sub b a, abs_nonneg a, abs_nonneg b]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rcases le_total (root 0 a) (root 0 b) with ab | ba
  · exact root_aux a b ab
  · rw [abs_sub_comm, add_comm, abs_sub_comm b]
    exact root_aux b a ba

variable {F : V 4 → E} {x e : V 4} {d : ℝ}

lemma line_comparison (ey : e 1 = -1)
    (cf : ContinuousOn F (segment ℝ x (x + d • e))) (cB : Continuous B)
    (k : ∀ z ∈ segment ℝ x (x + d • e), z 1 ≠ 0 →
      DifferentiableAt ℝ F z ∧
      ∃ b, HasDerivAt B b (z 1) ∧ ‖fderiv ℝ F z e‖ ≤ b) :
    ‖F (x + d • e) - F x‖ ≤ |B (x 1 - d) - B (x 1)| := by
  -- Parametrize the line by y.
  let p (t : ℝ) := x + (x 1 - t) • e
  have dp (t : ℝ) : HasDerivAt p (-e) t := by
    simpa only [neg_smul, one_smul] using
      (((hasDerivAt_id' t).const_sub (x 1)).smul_const e).const_add x
  have m : MapsTo p (uIcc (x 1) (x 1 - d)) (segment ℝ x (x + d • e)) := by
    rw [← segment_eq_uIcc, segment_eq_image', segment_eq_image']
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    dsimp [p]
    rw [add_sub_cancel_left, sub_right_comm, sub_self, zero_sub, mul_neg,
      ← sub_eq_add_neg, sub_sub_cancel, smul_smul]
  have cmp : Comparison (F ∘ p) B (uIcc (x 1) (x 1 - d)) := by
    refine ⟨cf.comp (fun t _ => (dp t).continuousAt.continuousWithinAt) m, cB.continuousOn, ?_⟩
    intro t ht tn
    have eq : p t 1 = t := by
      rw [show p t 1 = x 1 + (x 1 - t) * e 1 from rfl, ey]
      ring
    obtain ⟨df, b, db, hb⟩ := k _ (m ht) (by rwa [eq])
    rw [eq] at db
    refine ⟨_, b, df.hasFDerivAt.comp_hasDerivAt _ (dp t), db, ?_⟩
    rwa [map_neg, norm_neg]
  simpa only [Function.comp_apply, p, sub_sub_cancel, sub_self, zero_smul, add_zero] using
    cmp.modulus

variable {A : ℝ}

lemma line_linear (ey : e 1 = -1) (ha : 0 ≤ A)
    (cf : ContinuousOn F (segment ℝ x (x + d • e)))
    (k : ∀ z ∈ segment ℝ x (x + d • e), z 1 ≠ 0 →
      DifferentiableAt ℝ F z ∧ ‖fderiv ℝ F z e‖ ≤ A) :
    ‖F (x + d • e) - F x‖ ≤ A * |d| := by
  have h : Continuous (fun t => A * t) := continuous_const.mul continuous_id
  refine (line_comparison ey cf h ?_).trans ?_
  · intro z hz zn
    obtain ⟨df, hz⟩ := k _ hz zn
    exact ⟨df, _, (hasDerivAt_id' _).const_mul A, by rwa [mul_one]⟩
  · rw [← mul_sub, sub_right_comm, sub_self, zero_sub, abs_mul, abs_of_nonneg ha, abs_neg]

lemma line_root (ey : e 1 = -1) (ha : 0 ≤ A)
    (cf : ContinuousOn F (segment ℝ x (x + d • e)))
    (k : ∀ z ∈ segment ℝ x (x + d • e), z 1 ≠ 0 →
      DifferentiableAt ℝ F z ∧ √|z 1| * ‖fderiv ℝ F z e‖ ≤ A) :
    ‖F (x + d • e) - F x‖ ≤ 8 * A * (|d| / √(|x 1| + |d|)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have h : Continuous (fun t => A * root 0 t) :=
    continuous_const.mul (continuous_root.comp (continuous_const.prodMk continuous_id))
  refine (line_comparison ey cf h ?_).trans ?_
  · intro z hz zn
    obtain ⟨df, hz⟩ := k _ hz zn
    refine ⟨df, _, (deriv_root (by positivity)).const_mul A, ?_⟩
    rw [add_zero, ← div_eq_mul_inv]
    exact (le_div_iff₀' (by positivity)).mpr hz
  · rw [← mul_sub, abs_mul, abs_of_nonneg ha, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_assoc, mul_comm 8 A, mul_assoc]
    have hm := root_modulus (x 1) (x 1 - d)
    rw [sub_right_comm (x 1) d (x 1), sub_self, zero_sub, abs_neg] at hm
    exact mul_le_mul_of_nonneg_left hm ha

variable {S : Set (V 4)}

/-- Detour estimate to a point w lower by at least r, at distance ≤ 3r. -/
lemma detour_estimate (cv : Convex ℝ S) (ha : 0 ≤ A) (cf : ContinuousOn F S)
    (k : ∀ z ∈ S, z 1 ≠ 0 → DifferentiableAt ℝ F z ∧
      ∀ v, √|z 1| * ‖fderiv ℝ F z v‖ ≤ A * ‖v‖)
    {w : V 4} (hx : x ∈ S) (hw : w ∈ S) {r : ℝ} (hr : 0 < r)
    (dy : r ≤ x 1 - w 1) (dist : ‖w - x‖ ≤ 3 * r) :
    ‖F w - F x‖ ≤ 24 * A * √r := by
  let d := x 1 - w 1
  have hd : 0 < d := hr.trans_le dy
  let e := d⁻¹ • (w - x)
  have ey : e 1 = -1 := by
    change d⁻¹ * (w 1 - x 1) = -1
    rw [← neg_sub, mul_neg, inv_mul_cancel₀ hd.ne']
  have eq : x + d • e = w := by rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_sub_cancel]
  have sub := cv.segment_subset hx (eq.symm ▸ hw : x + d • e ∈ S)
  have bound := line_root ey (mul_nonneg ha (norm_nonneg e)) (cf.mono sub)
    (fun z hz h => (k z (sub hz) h).imp_right (· e))
  rw [eq, abs_of_pos hd, ← mul_div_assoc, mul_assoc, mul_assoc A, mul_comm ‖e‖ d] at bound
  have speed : d * ‖e‖ ≤ 3 * r := by
    rw [← Real.norm_of_nonneg hd.le, ← norm_smul]
    rwa [← eq, add_sub_cancel_left] at dist
  apply bound.trans
  apply (div_le_iff₀ (Real.sqrt_pos_of_pos (by positivity))).mpr
  calc
    8 * (A * (d * ‖e‖)) ≤ 8 * (A * (3 * r)) := by gcongr
    _ = 24 * A * √r * √r := by rw [mul_assoc, Real.mul_self_sqrt hr.le]; ring
    _ ≤ _ := by gcongr; exact dy.trans (le_add_of_nonneg_left (abs_nonneg _))

lemma holder_local (hs : S ∈ 𝓝 x) (cv : Convex ℝ S) (ha : 0 ≤ A) (cf : ContinuousOn F S)
    (k : ∀ z ∈ S, z 1 ≠ 0 → DifferentiableAt ℝ F z ∧
      ∀ v, √|z 1| * ‖fderiv ℝ F z v‖ ≤ A * ‖v‖) :
    ∀ᶠ p : V 4 × V 4 in 𝓝 (x, x), ‖F p.1 - F p.2‖ ≤ 48 * A * √‖p.1 - p.2‖ := by
  let v : V 4 := Pi.single 1 2
  let detour (p : V 4 × V 4) := p.1 - ‖p.1 - p.2‖ • v
  have h : Continuous detour :=
    continuous_fst.sub ((continuous_fst.sub continuous_snd).norm.smul continuous_const)
  have t : Tendsto detour (𝓝 (x, x)) (𝓝 x) := by
    have hd : detour (x, x) = x := by simp [detour]
    simpa only [hd] using h.tendsto (x, x)
  filter_upwards [continuousAt_fst hs, continuousAt_snd hs, t hs]
  rintro ⟨a, b⟩ ah bh hw
  change ‖F a - F b‖ ≤ _
  rcases eq_or_ne a b with rfl | ab
  · rw [sub_self, norm_zero]; positivity
  let r := ‖a - b‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr ab)
  let w := detour (a, b)
  change w ∈ S at hw
  have wy : w 1 = a 1 - r * 2 := by
    have eq : v 1 = 2 := Pi.single_eq_same _ _
    rw [← eq]; rfl
  have da : ‖w - a‖ = r * 2 := by
    change ‖(a - r • v) - a‖ = _
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hr.le]
    rw [Pi.norm_single, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have db : ‖w - b‖ ≤ 3 * r := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ a _).trans
    rw [da]
    exact (show r * 2 + r = 3 * r by ring).le
  have ax : a 1 - b 1 ≤ r :=
    (le_abs_self _).trans (norm_le_pi_norm (a - b) 1)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F w) _).trans
  rw [norm_sub_rev (F a)]
  refine (add_le_add (detour_estimate cv ha cf k ah hw hr
    (by linarith only [wy, hr]) (by linarith only [da, hr]))
    (detour_estimate cv ha cf k bh hw hr (by linarith only [wy, ax]) db)).trans ?_
  change _ ≤ 48 * A * √r
  exact le_of_eq (by ring)

end MeanValue

variable {N : Mfd 4} {h : Lor N} (E : Edge h) {x : V 4}

lemma holder_coord (hx : x ∈ E.chart.target) :
    ∃ C, ∀ᶠ p : V 4 × V 4 in 𝓝 (x, x), ‖E.H p.1 - E.H p.2‖ ≤ C * √‖p.1 - p.2‖ := by
  obtain ⟨A, ha, hA⟩ := E.bounds
  obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.mp (E.chart.open_target.mem_nhds hx)
  exact ⟨_, holder_local (Metric.ball_mem_nhds _ hr) (convex_ball x r) ha.le (E.cont.mono s)
    (fun z hz ne => let b := hA z (s hz) ne; ⟨b.diff, b.d⟩)⟩

section MetricComparison
open Lor.DirectionAt
variable {C D r : ℝ}

lemma quadratic_change {A B : Mat 4 4} {v w : V 4}
    (hB : ‖B‖ ≤ C) (hv : ‖v‖ ≤ D) (hw : ‖w‖ ≤ D)
    (hv2 : ‖v‖ ^ 2 ≤ C * r) :
    bil B w w - bil A v v ≤
      16 * C * r * ‖B - A‖ + 32 * C * D * ‖w - v‖ := by
  have hC := (norm_nonneg _).trans hB
  have l : bil B (w - v) w ≤ 16 * C * ‖w - v‖ * D :=
    (bil_le_four _ _ _).trans (by gcongr)
  have m : bil B v (w - v) ≤ 16 * C * D * ‖w - v‖ :=
    (bil_le_four _ _ _).trans (by gcongr)
  have k : bil (B - A) v v ≤ 16 * ‖B - A‖ * (C * r) := by
    refine (bil_le_four _ _ _).trans ?_
    rw [mul_assoc, ← sq]
    gcongr
  rw [bil_sub_left] at l
  rw [bil_sub_right] at m
  rw [sub_bil] at k
  linarith only [l, m, k]

variable {E} {v z : V 4}

lemma screen_size (hx : E.Control x C) (hv : ‖v‖ = 1) : ‖E.screen x v‖ ≤ C + 2 := by
  have hL : ‖L‖ = 1 := by rw [L, Pi.norm_single, norm_neg, norm_one]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  have xu : ‖v 0‖ * ‖E.X x‖ ≤ 1 * C :=
    mul_le_mul ((norm_le_pi_norm v 0).trans hv.le) hx.X (norm_nonneg _) zero_le_one
  rw [norm_smul, norm_smul, hL]
  linarith only [hv, xu, norm_le_pi_norm v 1]

lemma screen_change (hv : ‖v‖ = 1) :
    ‖E.screen z v - E.screen x v‖ ≤ ‖E.X z - E.X x‖ := by
  rw [screen, screen, add_sub_add_right_eq_sub, sub_sub_sub_cancel_left,
    ← smul_sub, norm_smul, norm_sub_rev]
  exact mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm v 0).trans hv.le)

/-- In testing at a causal vector, the worst metric error always
comes with a factor of the optical speed. -/
lemma metric_change (hx : E.Control x C) (hz : E.Control z C)
    (hv : ‖v‖ = 1) (hc : E.k.causal x v) :
    bil (E.H z) v v ≤
      (2 + 16 * C) * (-v 1) * ‖E.H z - E.H x‖ +
      32 * C * (C + 2) * ‖E.X z - E.X x‖ := by
  have hC := zero_le_one.trans hx.one
  obtain ⟨hu, hy, sq⟩ := hx.causal hc
  have hr := neg_nonneg.mpr hy
  have u : v 0 ≤ 1 := (le_abs_self _).trans ((norm_le_pi_norm v 0).trans hv.le)
  have sq' := sq.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC u) hr)
  have screen := (quadratic_change (A := E.H x) hz.H
    (screen_size hx hv) (screen_size hz hv) sq').trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (screen_change hv) (by positivity)))
  have df : E.f x - E.f z ≤ ‖E.H z - E.H x‖ := by
    rw [norm_sub_rev]
    exact (le_abs_self _).trans (Matrix.norm_entry_le_entrywise_sup_norm
      (i := 1) (j := 0) (E.H x - E.H z))
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right df hu |>.trans
    (mul_le_of_le_one_right (norm_nonneg _) u)) hr
  have b : bil (E.H x) v v ≤ 0 := hc.1
  rw [hx.bil_screen] at b
  rw [hz.bil_screen]
  linarith only [screen, k, b]

end MetricComparison

section Direction
variable {C : ℝ} {a e : V 4}

/-- Combining constants in the line estimates. -/
lemma combine {d r S ΔH ΔX A B D : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hD : 0 ≤ D) (hr : 0 ≤ r) (hs : 0 ≤ S)
    (hm : ΔH ≤ 8 * D * (|d| / S)) (hx : ΔX ≤ D * |d|) :
    A * r * ΔH + B * ΔX ≤
      (1 + (8 * A + B) * D) * |d| * (1 + r / S) := by
  calc
    _ ≤ A * r * (8 * D * (|d| / S)) + B * (D * |d|) := by gcongr
    _ = (8 * A * D) * |d| * (r / S) + (B * D) * |d| := by ring
    _ ≤ (1 + (8 * A + B) * D) * |d| * (r / S) +
        (1 + (8 * A + B) * D) * |d| := by
      have h₁ : 0 ≤ 8 * A * D := by positivity
      have h₂ : 0 ≤ B * D := by positivity
      gcongr <;> linarith only [h₁, h₂]
    _ = _ := by ring

lemma transverse_time (ha : E.Control a C) :
    ∃ e, E.k.time a e ∧ e 1 = -1 := by
  let e := E.X a + L
  have rule := E.rules _ ha.target
  have u : e 0 = 1 := by simp [e, L, rule.X_u]
  have y : e 1 = -1 := by simp [e, L, rule.X_y]
  have s : E.screen a e = 0 := by
    rw [screen, u, y, one_smul, neg_one_smul, add_sub_cancel_left, add_neg_cancel]
  exact ⟨e, ha.time (by rw [u]; exact zero_lt_one) (by simp [s, u, y]), y⟩

lemma direction [EdgeAPI] (ha : a ∈ E.chart.target) : E.k.DirectionAt a := by
  obtain ⟨C, h⟩ := EdgeAPI.control E a ha
  have hC := zero_le_one.trans h.self_of_nhds.one
  obtain ⟨e, he, ey⟩ := E.transverse_time h.self_of_nhds
  let A := 2 + 16 * C
  let B := 32 * C * (C + 2)
  let D := C * ‖e‖
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := mul_nonneg hC (norm_nonneg _)
  refine ⟨e, .proj 1, 1 + (8 * A + B) * D, he, by positivity, ?_⟩
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp h
  have t : Tendsto (fun p : V 4 × ℝ => p.1 + p.2 • e) (𝓝 (a, 0)) (𝓝 a) := by
    have : Continuous (fun p : V 4 × ℝ => p.1 + p.2 • e) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    simpa only [zero_smul, add_zero] using this.tendsto (a, 0)
  have n := Metric.ball_mem_nhds a hr
  filter_upwards [continuousAt_fst n, t n]
  rintro ⟨x, d⟩ hx hz v hv norm
  have k : ∀ z ∈ segment ℝ x (x + d • e), E.Control z C :=
    fun _ m => sub ((convex_ball a r).segment_subset hx hz m)
  have s : segment ℝ x (x + d • e) ⊆ E.chart.target := fun _ m => (k _ m).target
  have cx : E.Control x C := sub hx
  have cy := (cx.causal hv).2.1
  refine ⟨cy, (metric_change cx (sub hz) norm hv).trans
    (combine hA hB hD (neg_nonneg.mpr cy) (Real.sqrt_nonneg _) ?_ ?_)⟩
  · refine line_root ey hD (E.cont.mono s) ?_
    intro z hz ne
    have b := (k z hz).bounds ne
    exact ⟨b.diff, b.d e⟩
  · refine line_linear ey hD (E.cont_X.mono s) ?_
    intro z hz ne
    have b := (k z hz).bounds ne
    exact ⟨b.diff_X, (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right b.dX (norm_nonneg _))⟩

end Direction

end Edge
end

/-!
## Angular control at the face

Here is a variant shortcut proof tailored to the specific generator
corner needed (`parts/causal` and Iq2 use strict comparisons via the
W4b push-up argument). We test linear functionals on the causal cones. On a
strip of width `a` in `y`, the cone estimate is convex-quadratic with
a loss from shift (itself O(a)). Thus this bound also holds for
the total coordinate displacement.

For a causal arrival with initial `y=a` and short generator-time `b`,
the squared angular displacement is O(ab). The same angular displacement
then fits a strictly timelike budget with added generator-time
(fix the addition first, then take a and b small). This gives
a local shortcut after the arrival.
-/

section
namespace Edge

attribute [local irreducible] CdWithinAt

open Set Filter
open scoped Topology

section Dual

lemma norm_attains (v : V 4) : ∃ i, ‖v‖ = |v i| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  exact ⟨i, le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    fun j => hi j (Finset.mem_univ j)) (norm_le_pi_norm v i)⟩

lemma test_nonneg {v : V 4} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ‖v‖ ^ 2 ≤ a * b) (i : Fin 4) (t : ℝ) :
    0 ≤ (t * t) * a + (t + t) * (v i) + b := by
  have k : (v i) ^ 2 ≤ a * b := by
    refine (sq_le_sq.mpr ?_).trans h
    rw [abs_of_nonneg (norm_nonneg _)]
    exact norm_le_pi_norm v i
  rcases ha.eq_or_lt with rfl | ha
  · have : v i = 0 := by nlinarith only [k]
    rwa [this, mul_zero, mul_zero, add_zero, zero_add]
  · apply nonneg_of_mul_nonneg_left _ ha
    linarith only [sq_nonneg (a * t + v i), k]

lemma sq_of_test {v : V 4} {a b : ℝ}
    (h : ∀ i t, 0 ≤ (t * t) * a + (t + t) * (v i) + b) : ‖v‖ ^ 2 ≤ a * b := by
  obtain ⟨i, eq⟩ := norm_attains v
  have d : discrim a (2 * v i) b ≤ 0 := discrim_le_zero fun t => by linarith only [h i t]
  unfold discrim at d
  rw [eq, sq_abs]
  linarith only [d]

variable {g : Lor (flat 4)} {S : Set (V 4)} {x y : V 4}

def coord (i : Fin 4) : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i

lemma test (h : g.Causal S x y) (L : V 4 →L[ℝ] ℝ)
    (k : ∀ z ∈ S, ∀ v, g.causal z v → 0 ≤ L v) :
    0 ≤ L (y - x) := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := h
  rw [map_sub, sub_nonneg]
  refine hp.test_le L zero_le_one Subset.rfl ?_
  intro t ht
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr L.contDiff.contDiffAt, fun v hv => ?_⟩
  rw [jac_mulVec, L.fderiv]
  exact k _ (m ht) _ hv

/-- A quadratic bound of rotated-cone type on tangents carries over
to the coordinate displacement, by scalar linear tests. -/
lemma quadratic (h : g.Causal S x y) (s : V 4 →L[ℝ] V 4) (a b : V 4 →L[ℝ] ℝ)
    (k : ∀ z ∈ S, ∀ v, g.causal z v → 0 ≤ a v ∧ 0 ≤ b v ∧ ‖s v‖ ^ 2 ≤ a v * b v) :
    ‖s (y - x)‖ ^ 2 ≤ a (y - x) * b (y - x) := by
  refine sq_of_test fun i t =>
    test h ((t * t) • a + (t + t) • (coord i).comp s + b) ?_
  intro z hz v hv
  obtain ⟨ha, hb, bound⟩ := k _ hz _ hv
  exact test_nonneg ha hb bound i t

lemma restrict_strip (h : g.Causal S x y)
    (mono : ∀ {x y : V 4}, g.Causal S x y → y 1 ≤ x 1) :
    g.Causal (S ∩ {z | z 1 ∈ Icc (y 1) (x 1)}) x y :=
  h.restrict fun _ l r => ⟨l.right_mem, mono r, mono l⟩

end Dual

section Budget

lemma sq_triangle {x y : V 4} {a : ℝ} (h : ‖x - y‖ ≤ a) :
    ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * a ^ 2 := by
  have b : ‖x‖ ≤ a + ‖y‖ :=
    (norm_le_norm_sub_add x y).trans (by gcongr)
  refine (pow_le_pow_left₀ (norm_nonneg _) b 2).trans ?_
  linarith only [sq_nonneg (a - ‖y‖)]

/-- Angular budget per unit of initial height (a); b is change in u. -/
def budget (C a b : ℝ) := b * (2 * C + 2 * C ^ 2 * a * b)

/-- Slack condition for a timelike chord with added duration δ. -/
def slack (C δ a b : ℝ) :=
  C * (2 * budget C a b + 2 * (b + δ) ^ 2 * C ^ 2 * a) < b + δ

variable {C δ a b : ℝ}

lemma slack_eventually (q : V 4) (hq : q 1 = 0) (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 q, slack C δ (p 1) (q 0 - p 0) := by
  unfold slack budget
  apply (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds
  simp [hq, hδ]

lemma affordable (s t : V 4) (hc : 0 ≤ C) (ha : 0 < a)
    (hs : ‖s‖ ^ 2 ≤ budget C a b * a) (ht : ‖t - s‖ ≤ (b + δ) * (C * a))
    (h : slack C δ a b) :
    C * ‖t‖ ^ 2 < (b + δ) * a := by
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right h ha)
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    ‖t‖ ^ 2 ≤ 2 * ‖s‖ ^ 2 + 2 * ((b + δ) * (C * a)) ^ 2 := sq_triangle ht
    _ ≤ 2 * (budget C a b * a) + 2 * ((b + δ) * (C * a)) ^ 2 := by gcongr
    _ = _ := by ring

end Budget

variable {N : Mfd 4} {h : Lor N} {E : Edge h}
  {p q z v : V 4} {B : Set (V 4)} {C a : ℝ}

lemma mono_of_sign (h : E.k.Causal B p q)
    (s : ∀ z ∈ B, ∀ v, E.k.causal z v → 0 ≤ v 0 ∧ v 1 ≤ 0) :
    p 0 ≤ q 0 ∧ q 1 ≤ p 1 :=
  ⟨sub_nonneg.mp (test h (coord 0) fun z hz v hv => (s z hz v hv).1),
   sub_nonpos.mp (neg_nonneg.mp (test h (-coord 1)
     fun z hz v hv => neg_nonneg.mpr (s z hz v hv).2))⟩

lemma mono_of_control (h : E.k.Causal B p q) (c : ∀ z ∈ B, E.Control z C) :
    p 0 ≤ q 0 ∧ q 1 ≤ p 1 :=
  mono_of_sign h fun z hz _ hv => ((c z hz).causal hv).imp_right And.left

lemma mono_flat [EdgeAPI] (h : E.k.Causal E.chart.target p q) :
    p 0 ≤ q 0 ∧ q 1 ≤ p 1 := by
  refine mono_of_sign h fun z hz _ hv => ?_
  obtain ⟨C, c⟩ := EdgeAPI.control E z hz
  exact (c.self_of_nhds.causal hv).imp_right And.left

/-- Projection extracting angular displacement. -/
def angle : V 4 →L[ℝ] V 4 :=
  ContinuousLinearMap.id ℝ _ - (coord 0).smulRight U + (coord 1).smulRight L

lemma angle_apply (v : V 4) : angle v = v - v 0 • U + v 1 • L := rfl

lemma angle_error (hz : E.Control z C) (y : z 1 ∈ Icc 0 a) (hv : 0 ≤ v 0) :
    ‖angle v - E.screen z v‖ ≤ v 0 * (C * a) := by
  rw [angle_apply, screen, add_sub_add_right_eq_sub, sub_sub_sub_cancel_left,
    ← smul_sub, norm_smul, Real.norm_of_nonneg hv]
  refine mul_le_mul_of_nonneg_left (hz.shift.trans ?_) hv
  rw [abs_of_nonneg y.1]
  exact mul_le_mul_of_nonneg_left y.2 (zero_le_one.trans hz.one)

def allowance (C a : ℝ) : V 4 →L[ℝ] ℝ :=
  (2 * C) • (-coord 1) + (2 * (C * a) ^ 2) • coord 0

lemma allowance_apply (C a : ℝ) (v : V 4) :
    allowance C a v = 2 * C * (-v 1) + 2 * (C * a) ^ 2 * v 0 := rfl

lemma angle_tangent (hz : E.Control z C) (y : z 1 ∈ Icc 0 a) (hv : E.k.causal z v) :
    0 ≤ v 0 ∧ 0 ≤ allowance C a v ∧ ‖angle v‖ ^ 2 ≤ v 0 * allowance C a v := by
  have hc := zero_le_one.trans hz.one
  obtain ⟨hu, hy, sq⟩ := hz.causal hv
  have := neg_nonneg.mpr hy
  rw [allowance_apply]
  refine ⟨hu, by positivity, (sq_triangle (angle_error hz y hu)).trans ?_⟩
  linarith only [sq]

lemma angle_displacement (h : E.k.Causal B p q) (c : ∀ z ∈ B, E.Control z C)
    (hq : q 1 = 0) :
    ‖angle (q - p)‖ ^ 2 ≤ budget C (p 1) (q 0 - p 0) * p 1 := by
  have strip := restrict_strip h fun h => (mono_of_control h c).2
  rw [hq] at strip
  have quad := quadratic strip angle (coord 0) (allowance C (p 1))
    (fun z hz _ hv => angle_tangent (c z hz.1) hz.2 hv)
  refine quad.trans (le_of_eq ?_)
  rw [show coord 0 (q - p) = q 0 - p 0 from rfl, allowance_apply,
    Pi.sub_apply, Pi.sub_apply, hq, budget]
  ring

lemma angle_face (h : E.k.Causal B p q) (c : ∀ z ∈ B, E.Control z C)
    (hp : p 1 = 0) (hq : q 1 = 0) :
    p 2 = q 2 ∧ p 3 = q 3 := by
  have b := angle_displacement h c hq
  rw [hp, mul_zero] at b
  have e := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _)))
  rw [angle_apply, Pi.sub_apply, Pi.sub_apply, hp, hq, sub_self, zero_smul, add_zero,
    sub_eq_zero] at e
  have eq (i : Fin 4) (hi : i ≠ 0) : p i = q i := by
    symm
    apply sub_eq_zero.mp
    change (q - p) i = 0
    rw [e]
    simp [U, hi]
  exact ⟨eq _ (by decide), eq _ (by decide)⟩

/-- Chords ending at height zero stay in the strip. -/
lemma segment_height (hp : 0 ≤ p 1) (hq : q 1 = 0)
    (hz : z ∈ segment ℝ p q) : z 1 ∈ Icc 0 (p 1) :=
  ((convex_Icc 0 (p 1)).linear_preimage (coord 1).toLinearMap).segment_subset
    ⟨hp, le_rfl⟩ ⟨hq.ge, hq.le.trans hp⟩ hz

/-- Corner shortcut. For a sufficiently short arrival at q, one can
replace it by a timelike chord ending at r, later on the generator. -/
lemma shortcut (c : ∀ z ∈ B, E.Control z C) (cv : Convex ℝ B)
    (hq : q 1 = 0) {r : V 4} (hr : r ∈ B) {δ : ℝ} (hδ : 0 < δ) (d : r - q = δ • U) :
    ∀ᶠ p in 𝓝 q, 0 < p 1 → E.k.Causal B p q →
      ∀ z ∈ segment ℝ p r, z ∈ B ∧ 0 ≤ z 1 ∧ E.k.time z (r - p) := by
  have ar : angle (r - q) = 0 := by
    rw [d, map_smul, show angle U = 0 by simp [angle_apply, U], smul_zero]
  have yr : r 1 = 0 := by simpa [U, hq] using congrFun d 1
  have ur : r 0 - q 0 = δ := by simpa [U] using congrFun d 0
  filter_upwards [slack_eventually (C := C) q hq hδ] with p slack hp h z hz
  have here := cv.segment_subset h.left_mem hr hz
  have cy := segment_height hp.le yr hz
  have cz := c z here
  have u : (r - p) 0 = (q 0 - p 0) + δ := by
    rw [Pi.sub_apply, ← ur, add_comm, sub_add_sub_cancel]
  have hu : 0 < (r - p) 0 := by
    rw [u]; exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (mono_of_control h c).1) hδ
  refine ⟨here, cy.1, cz.time hu ?_⟩
  rw [u, Pi.sub_apply, yr, zero_sub, neg_neg]
  refine affordable _ _ (zero_le_one.trans cz.one) hp (angle_displacement h c hq) ?_ slack
  have same : angle (r - p) = angle (q - p) := by
    rw [← sub_add_sub_cancel r q p, map_add, ar, zero_add]
  rw [norm_sub_rev, ← u, ← same]
  exact angle_error cz cy hu.le

end Edge
end

/-!
## Rough causal theory at the round frame

Application of the two estimates in edge charts. We patch the local
push-up statements on an open widening and exploit past-closedness
of the completed region there. For the shortcut at a generator
corner, we use the local chord shortcut at **first hit** of the face
(and face order thereafter). In particular we do not need geodesic
transversality for this.
-/

section

open Lor Filter Set
open scoped Topology
variable {N : Mfd 4} {g h : Lor N} {x y : N}

namespace Edge
variable (E : Edge h)

lemma holder_edge (hx : x ∈ E.chart.source) : Sky.HolderHalf h x :=
  ⟨_, E.isChart, hx, E.holder_coord (E.chart.map_source hx)⟩

lemma chart_one : IsChart N 1 E.chart := E.isChart.of_le (by norm_num)

variable [PathTheory] {A : Set N}

lemma push_edge [EdgeAPI] : h.PushOn E.chart.source :=
  .of_direction E.goodOn fun _ hx =>
    ⟨_, E.chart_one, hx, fun _ => E.direction (E.chart.map_source hx)⟩

lemma causal_segment (hx : x ∈ E.chart.source) (hy : y ∈ E.chart.source)
    (k : ∀ z ∈ segment ℝ (E.chart x) (E.chart y),
      z ∈ E.chart.target ∧ E.chart.symm z ∈ A ∧
      E.k.causal z (E.chart y - E.chart x)) :
    h.Causal A x y := by
  have c : E.k.Causal (E.chart.target ∩ E.chart.symm ⁻¹' A) (E.chart x) (E.chart y) :=
    .of_segment (fun _ hz => ⟨(k _ hz).1, (k _ hz).2.1⟩) (fun _ hz => (k _ hz).2.2)
  rw [← E.chart.left_inv hx, ← E.chart.left_inv hy]
  exact c.of_inChart E.chart_one inter_subset_left (fun _ hz => hz.2)

lemma chron_segment (hx : x ∈ E.chart.source) (hy : y ∈ E.chart.source)
    (k : ∀ z ∈ segment ℝ (E.chart x) (E.chart y),
      z ∈ E.chart.target ∧ E.chart.symm z ∈ A ∧
      E.k.time z (E.chart y - E.chart x)) :
    h.Chron A x y := by
  have c : E.k.Chron (E.chart.target ∩ E.chart.symm ⁻¹' A) (E.chart x) (E.chart y) :=
    .of_segment (fun _ hz => ⟨(k _ hz).1, (k _ hz).2.1⟩) (fun _ hz => (k _ hz).2.2)
  rw [← E.chart.left_inv hx, ← E.chart.left_inv hy]
  exact c.of_inChart E.chart_one inter_subset_left (fun _ hz => hz.2)

lemma mono_edge [EdgeAPI] (hxy : h.Causal E.chart.source x y) :
    E.chart x 0 ≤ E.chart y 0 ∧ E.chart y 1 ≤ E.chart x 1 :=
  mono_flat (hxy.inChart E.chart_one Subset.rfl (fun _ => E.chart.map_source))

/-- Project to the face along L. -/
lemma project {q : N} (hq : q ∈ E.chart.source) (h0 : E.chart q 1 = 0)
    (hA : ∀ᶠ p in 𝓝 q, 0 ≤ E.chart p 1 → p ∈ A) :
    ∀ᶠ p in 𝓝 q, 0 ≤ E.chart p 1 →
      ∃ r ∈ E.chart.source, E.chart r 1 = 0 ∧ E.chart r 0 = E.chart p 0 ∧ h.Causal A p r := by
  have t : Tendsto E.chart.symm (𝓝 (E.chart q)) (𝓝 q) := by
    simpa only [ContinuousAt, E.chart.left_inv hq] using E.chart.continuousAt_symm
      (E.chart.map_source hq)
  obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (E.chart.open_target.mem_nhds (E.chart.map_source hq)) (t.eventually hA))
  have n := Metric.ball_mem_nhds (E.chart q) hδ
  have c := E.chart.continuousAt hq
  let f (v : V 4) := v + v 1 • L
  have cf : Continuous f := continuous_id.add ((continuous_apply 1).smul continuous_const)
  have tf : Tendsto f (𝓝 (E.chart q)) (𝓝 (E.chart q)) := by
    have e : f (E.chart q) = E.chart q := by simp [f, h0]
    simpa only [e] using cf.tendsto (E.chart q)
  filter_upwards [E.chart.open_source.mem_nhds hq, c n, c (tf n)] with p hp bp br hy
  let r := E.chart.symm (f (E.chart p))
  have hr : r ∈ E.chart.source := E.chart.map_target (sub br).1
  have eq : E.chart r = f (E.chart p) := E.chart.right_inv (sub br).1
  have yr : E.chart r 1 = 0 := by simp [eq, f, L]
  refine ⟨r, hr, yr, by simp [eq, f, L], E.causal_segment hp hr ?_⟩
  intro z hz
  have bz := (convex_ball _ _).segment_subset bp (by rw [eq]; exact br) hz
  obtain ⟨tz, az⟩ := sub bz
  refine ⟨tz, az ?_, ?_⟩
  · rw [E.chart.right_inv tz]
    exact (segment_height hy yr hz).1
  · rw [eq, show f _ - E.chart p = E.chart p 1 • L from add_sub_cancel_left _ _]
    exact (E.rules _ tz).causal_L.smul hy

end Edge

namespace Rough

variable {F : Sky N} {P D : Set N}

section Widening

lemma past_local {O R : Set N} (k : ∀ x ∈ O, ∃ S ∈ 𝓝 x, h.PastSet S R) :
    h.PastSet O R := by
  intro x y hxy
  refine hxy.of_local (fun x y => y ∈ R → x ∈ R) (fun f g t => f (g t)) ?_
  intro a ha
  obtain ⟨S, n, p⟩ := k a ha
  exact ⟨S, n, fun _ _ c => p (c.mono inter_subset_right)⟩

/-- Conditions for a widened patch. -/
structure Patch (g h : Lor N) (P D S : Set N) : Prop where
  isOpen : IsOpen S
  good : h.GoodOn S
  pastD : h.PastSet S D
  pastP : h.PastSet S P
  push : g.Regular 1 P → h.PushOn S

variable [PathTheory] [EdgeAPI] [PushAPI]

lemma patch_at (ok : F.Ok g h P D) (hx : x ∈ D) :
    ∃ S, x ∈ S ∧ Patch g h P D S := by
  by_cases hp : x ∈ P
  · refine ⟨P, hp, ok.isOpen, ok.good.mono ok.sub, ?_, ?_, ?_⟩
    · exact fun _ _ c _ => ok.sub c.left_mem
    · exact fun _ _ c _ => c.left_mem
    · intro reg; rw [← ok.same.pushOn]; exact reg.pushOn
  obtain ⟨E, ex, _, fit⟩ := ok.edge _ ⟨hx, hp⟩
  refine ⟨_, ex, E.chart.open_source, E.goodOn, ?_, ?_, fun _ => E.push_edge⟩
  · intro a b c
    rw [fit.mem_D _ c.left_mem, fit.mem_D _ c.right_mem]
    exact fun hb => hb.trans (E.mono_edge c).2
  · intro a b c
    rw [fit.mem_P _ c.left_mem, fit.mem_P _ c.right_mem]
    exact fun hb => hb.trans_le (E.mono_edge c).2

/-- The union gives a single widened region with the same properties. -/
lemma widen (ok : F.Ok g h P D) :
    ∃ O, D ⊆ O ∧ Patch g h P D O := by
  let O := {x | ∃ S, x ∈ S ∧ Patch g h P D S}
  have op : IsOpen O := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨S, hx, p⟩
    exact mem_of_superset (p.isOpen.mem_nhds hx) (fun _ hy => ⟨S, hy, p⟩)
  have good : h.GoodOn O := by
    apply goodOn_of_locally
    rintro x ⟨S, hx, p⟩
    exact ⟨S, nhdsWithin_le_nhds (p.isOpen.mem_nhds hx), p.good⟩
  refine ⟨O, fun _ hx => patch_at ok hx, op, good, past_local ?_, past_local ?_, ?_⟩
  · rintro x ⟨S, hx, p⟩
    exact ⟨S, p.isOpen.mem_nhds hx, p.pastD⟩
  · rintro x ⟨S, hx, p⟩
    exact ⟨S, p.isOpen.mem_nhds hx, p.pastP⟩
  · intro reg
    refine PushOn.of_locally good ?_
    rintro x ⟨S, hx, p⟩
    exact ⟨S, p.isOpen.mem_nhds hx, p.push reg⟩

lemma past (ok : F.Ok g h P D) : h.PastSet D P := by
  obtain ⟨_, s, w⟩ := widen ok
  exact fun _ _ c => w.pastP (c.mono s)

lemma initial (ok : F.Ok g h P D) (hxy : h.Chron D x y) : x ∈ P := by
  obtain ⟨_, s, w⟩ := widen ok
  have d : ∃ᶠ z in 𝓝 y, z ∈ P := mem_closure_iff_frequently.mp (ok.dense hxy.right_mem)
  obtain ⟨z, hz, c⟩ := (d.and_eventually ((hxy.mono s).eventually_right w.good w.isOpen)).exists
  exact w.pastP (c.causal w.good) hz

lemma open_chron (ok : F.Ok g h P D) (hxy : h.Chron D x y) :
    ∀ᶠ p in 𝓝[D ×ˢ D] (x, y), h.Chron D p.1 p.2 := by
  obtain ⟨_, s, w⟩ := widen ok
  have k := (hxy.mono s).eventually w.good w.isOpen
  refine eventually_nhdsWithin_iff.mpr (k.mono fun p hp m => ?_)
  exact w.pastD.chron w.good hp m.2

lemma push (ok : F.Ok g h P D) (reg : g.Regular 1 P) : h.PushUp D := by
  obtain ⟨_, s, w⟩ := widen ok
  exact w.pastD.pushUp s w.good ((w.push reg).pushUp w.isOpen)

end Widening

/-- A neighborhood given by a convex ball in a fitted chart,
with uniform cone bounds. -/
structure Cell (F : Sky N) (g h : Lor N) (P D : Set N) where
  ok : F.Ok g h P D
  E : Edge h
  fit : F.Fitted g P D E
  B : Set (V 4)
  openB : IsOpen B
  convex : Convex ℝ B
  C : ℝ
  control : ∀ z ∈ B, E.Control z C

variable {p q : ℝ × sph 2} {u v : ℝ} {θ : sph 2}

namespace Cell
variable (K : Cell F g h P D)

def S : Set N := K.E.chart.source ∩ K.E.chart ⁻¹' K.B

lemma isOpen : IsOpen K.S := K.E.chart.isOpen_inter_preimage K.openB

lemma zero (hp : p ∈ F.dom) (ps : F.e p ∈ K.S) :
    K.E.chart (F.e p) 1 = 0 :=
  (K.fit.mem_face ps.1).mp (K.ok.e_mem hp)

lemma displacement (hp : p ∈ F.dom) (hq : q ∈ F.dom)
    (ps : F.e p ∈ K.S) (qs : F.e q ∈ K.S) (ang : p.2 = q.2) :
    K.E.chart (F.e q) - K.E.chart (F.e p) = (q.1 - p.1) • Edge.U := by
  obtain ⟨a, b⟩ := (K.fit.angle _ hp ps.1 _ hq qs.1).mp ang
  funext i
  fin_cases i <;> simp [Edge.U, K.fit.u _ hp ps.1, K.fit.u _ hq qs.1,
    K.zero hp ps, K.zero hq qs, a, b]

lemma back {z : V 4} (hz : z ∈ K.E.chart.target) (y : 0 ≤ z 1) :
    K.E.chart.symm z ∈ D := by
  rwa [K.fit.mem_D _ (K.E.chart.map_target hz), K.E.chart.right_inv hz]

lemma nearby (hu : u < F.top) (us : F.e (u, θ) ∈ K.S) :
    ∀ᶠ t in 𝓝 u, F.e (t, θ) ∈ K.S := by
  have m : (u, θ) ∈ F.dom := hu
  have c := K.ok.cont_e.continuousAt (F.isOpen_dom.mem_nhds m)
  exact tendsto_id.prodMk_nhds tendsto_const_nhds (c (K.isOpen.mem_nhds us))

variable [PathTheory]

lemma generator (hp : p ∈ F.dom) (hq : q ∈ F.dom)
    (ps : F.e p ∈ K.S) (qs : F.e q ∈ K.S) (ang : p.2 = q.2) (le : p.1 ≤ q.1) :
    h.Causal D (F.e p) (F.e q) := by
  have yp := K.zero hp ps
  refine K.E.causal_segment ps.1 qs.1 ?_
  intro z hz
  have b := K.convex.segment_subset ps.2 qs.2 hz
  have t := (K.control _ b).target
  have y := Edge.segment_height yp.ge (K.zero hq qs) hz
  refine ⟨t, K.back t y.1, ?_⟩
  rw [K.displacement hp hq ps qs ang]
  have rule := K.E.rules z t
  rw [← rule.X_zero (le_antisymm (y.2.trans yp.le) y.1)]
  exact rule.causal_X.smul (sub_nonneg.mpr le)

lemma flat (hxy : h.Causal K.S x y) :
    K.E.k.Causal K.B (K.E.chart x) (K.E.chart y) :=
  hxy.inChart K.E.chart_one inter_subset_left fun _ m => m.2

lemma order [EdgeAPI] (hp : p ∈ F.dom) (hq : q ∈ F.dom)
    (c : h.Causal K.S (F.e p) (F.e q)) :
    p.2 = q.2 ∧ p.1 ≤ q.1 := by
  have ps := c.left_mem
  have qs := c.right_mem
  rw [K.fit.angle _ hp ps.1 _ hq qs.1, ← K.fit.u _ hp ps.1, ← K.fit.u _ hq qs.1]
  exact ⟨Edge.angle_face (K.flat c) K.control (K.zero hp ps) (K.zero hq qs),
    (K.E.mono_edge (c.mono inter_subset_left)).1⟩

lemma shortcut (hp : p ∈ F.dom) (hq : q ∈ F.dom)
    (ps : F.e p ∈ K.S) (qs : F.e q ∈ K.S) (ang : p.2 = q.2) (lt : p.1 < q.1) :
    ∀ᶠ x in 𝓝 (F.e p), x ∈ P → h.Causal K.S x (F.e p) → h.Chron D x (F.e q) := by
  have s := Edge.shortcut K.control K.convex (K.zero hp ps) qs.2
    (sub_pos.mpr lt) (K.displacement hp hq ps qs ang)
  filter_upwards [(K.E.chart.continuousAt ps.1).tendsto.eventually s] with x sx hx c
  have ex := c.left_mem.1
  refine K.E.chron_segment ex qs.1 (fun z hz => ?_)
  obtain ⟨b, y, d⟩ := sx ((K.fit.mem_P _ ex).mp hx) (K.flat c) z hz
  have t := (K.control _ b).target
  exact ⟨t, K.back t y, d⟩

end Cell

lemma cell [EdgeAPI] (ok : F.Ok g h P D) (hx : x ∈ D \ P) :
    ∃ K : Cell F g h P D, x ∈ K.S := by
  obtain ⟨E, ex, _, f⟩ := ok.edge _ hx
  obtain ⟨C, k⟩ := EdgeAPI.control E _ (E.chart.map_source ex)
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp k
  exact ⟨⟨ok, E, f, _, Metric.isOpen_ball, convex_ball _ _, C,
    fun _ hz => sub hz⟩, ex, Metric.mem_ball_self hr⟩

variable [PathTheory] [EdgeAPI]

lemma generator (ok : F.Ok g h P D) (huv : u ≤ v) (hv : v < F.top) (θ : sph 2) :
    h.Causal D (F.e (u, θ)) (F.e (v, θ)) := by
  rcases huv.eq_or_lt with rfl | lt
  · exact .refl (ok.e_mem hv).1
  have m {t} (ht : t ∈ Icc u v) : (t, θ) ∈ F.dom := ht.2.trans_lt hv
  refine chain_Icc (fun a b => h.Causal D (F.e (a, θ)) (F.e (b, θ))) lt Causal.trans ?_
  intro t ht
  obtain ⟨K, ts⟩ := cell ok (ok.e_mem (m ht))
  refine eventually_nhdsWithin_iff.mpr ((K.nearby (m ht) ts).mono ?_)
  intro s ss hs
  exact ⟨fun h => K.generator (m hs) (m ht) ss ts rfl h.le,
    fun h => K.generator (m ht) (m hs) ts ss rfl h.le⟩

variable [PushAPI]

lemma order (ok : F.Ok g h P D) (hp : p ∈ F.dom) (hq : q ∈ F.dom)
    (c : h.Causal D (F.e p) (F.e q)) :
    p.2 = q.2 ∧ p.1 ≤ q.1 := by
  let R (x y : N) := ∀ p ∈ F.dom, x = F.e p →
    ∃ q ∈ F.dom, y = F.e q ∧ p.2 = q.2 ∧ p.1 ≤ q.1
  suffices t : R (F.e p) (F.e q) by
    obtain ⟨r, hr, eq, b⟩ := t p hp rfl
    rwa [ok.inj_e hq hr eq]
  refine c.of_local R ?_ ?_
  · intro x y z h k a ha ea
    obtain ⟨b, hb, eb, i, j⟩ := h a ha ea
    obtain ⟨d, hd, ed, i', j'⟩ := k b hb eb
    exact ⟨d, hd, ed, i.trans i', j.trans j'⟩
  intro x hx
  by_cases m : x ∈ P
  · refine ⟨P, ok.isOpen.mem_nhds m, ?_⟩
    rintro _ _ k a ha rfl
    exact ((ok.e_mem ha).2 k.left_mem.2).elim
  obtain ⟨K, xs⟩ := cell ok ⟨hx, m⟩
  refine ⟨K.S, K.isOpen.mem_nhds xs, ?_⟩
  rintro _ y k a ha rfl
  have : y ∈ F.e '' F.dom := by
    rw [ok.image]
    exact ⟨k.right_mem.1, mt (past ok (k.mono inter_subset_left)) (ok.e_mem ha).2⟩
  obtain ⟨b, hb, rfl⟩ := this
  exact ⟨b, hb, rfl, K.order ha hb (k.mono inter_subset_right)⟩

omit [PathTheory] [EdgeAPI] [PushAPI] in
/-- At first exit, one can approach from inside with a final causal
leg in any given neighborhood. -/
lemma hit (o : IsOpen P) (hx : x ∈ P) (hy : y ∉ P) (c : h.Causal D x y) :
    ∃ z ∈ D \ P, h.Causal D z y ∧
      ∀ S ∈ 𝓝 z, ∃ r ∈ P, h.Causal D x r ∧ h.Causal S r z := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := c
  obtain ⟨t, ht, f, a⟩ := firstExit hp.continuousOn zero_le_one o hx hy
  have tm := Ioc_subset_Icc_self ht
  have sub := Icc_subset_Icc tm.1 (le_refl 1)
  rw [o.frontier_eq] at f
  refine ⟨p t, ⟨m tm, f.2⟩, (hp.mono sub).causal ht.2 (m.mono_left sub), fun S n => ?_⟩
  have k := hp.continuousOn _ tm n
  obtain ⟨⟨l, u⟩, ⟨lt, tu⟩, i⟩ :=
    ((nhds_basis_Ioo t).inf_principal (Icc 0 1)).mem_iff.mp k
  obtain ⟨s, hs, st⟩ := exists_between (max_lt lt ht.1)
  obtain ⟨ls, ps⟩ := max_lt_iff.mp hs
  have b := Icc_subset_Icc ps.le tm.2
  have d := Icc_subset_Icc (le_refl 0) (st.le.trans tm.2)
  exact ⟨_, a ⟨ps.le, st⟩, (hp.mono d).causal ps.le (m.mono_left d),
    (hp.mono b).causal st.le fun _ h => i ⟨⟨ls.trans_le h.1, h.2.trans_lt tu⟩, b h⟩⟩

lemma corner (ok : F.Ok g h P D) (reg : g.Regular 1 P)
    (huv : u < v) (hv : v < F.top) (hx : x ∈ P)
    (c : h.Causal D x (F.e (u, θ))) : h.Chron D x (F.e (v, θ)) := by
  have m : (u, θ) ∈ F.dom := huv.trans hv
  -- At first hit we're already on the correct generator, no later than u.
  obtain ⟨z, hz, k, anchor⟩ := hit ok.isOpen hx (ok.e_mem m).2 c
  rw [← ok.image] at hz
  obtain ⟨⟨w, φ⟩, mw, rfl⟩ := hz
  obtain ⟨e : φ = θ, wu⟩ := order ok mw m k
  subst φ
  -- Pick a slightly later label t in the same cell.
  obtain ⟨K, ws⟩ := cell ok (ok.e_mem mw)
  obtain ⟨t, ⟨wt, tv⟩, ts⟩ := Filter.nonempty_of_mem
    (inter_mem (Ioo_mem_nhdsGT (wu.trans_lt huv)) (nhdsWithin_le_nhds (K.nearby mw ws)))
  have mt : (t, θ) ∈ F.dom := tv.trans hv
  -- On final approach to the hit, turn for t instead.
  obtain ⟨r, hr, b, a⟩ := anchor _
    (inter_mem (K.isOpen.mem_nhds ws) (K.shortcut mw mt ws ts rfl wt))
  have d := a.left_mem.2 hr (a.mono inter_subset_left)
  have p := push ok reg
  exact p.left (p.right b d) (generator ok tv.le hv θ)

end Rough

public theorem makeRoughAPI [PathTheory] [PushAPI] [EdgeAPI] : RoughAPI where
  holder E := Edge.holder_edge E
  pushOn E := E.push_edge
  mono E := Edge.mono_edge E
  future_face E _ hq h0 _ hA := E.project hq h0 hA
  pastSet := Rough.past
  causal_face ok p q hp hq := by
    refine ⟨Rough.order ok hp hq, ?_⟩
    rcases p with ⟨u, θ⟩
    rcases q with ⟨v, φ⟩
    rintro ⟨e : θ = φ, le⟩
    subst φ
    exact Rough.generator ok le hq θ
  chron_initial ok := Rough.initial ok
  open_chron ok := Rough.open_chron ok
  pushUp := Rough.push
  corner ok reg := Rough.corner ok reg
  widen ok reg := by
    obtain ⟨O, s, w⟩ := Rough.widen ok
    exact ⟨O, w.isOpen, s, w.good, w.push reg, w.pastD⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.makeRoughAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau
