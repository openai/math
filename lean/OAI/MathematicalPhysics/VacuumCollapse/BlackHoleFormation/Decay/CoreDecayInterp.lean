module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay.CoreDecay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeInterpolation

/-! Exponential decay of jets by interpolation. -/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Metric Topology SmoothBranching.Ultra

variable {E F I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma interp_exp {l : Filter I} {t : I → ℝ} {f : I → E → F} {x : I → E} {k : ℕ}
    (ht : Tendsto t l atTop)
    (A B : ℝ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (h : ∀ᶠ i in l, ∀ y ∈ ball (x i) r,
      ‖f i y‖ ≤ A * Real.exp (-c * t i) ∧
      ContDiffAt ℝ (k+1:ℕ) (f i) y ∧ jnorm (k+1) (f i) y ≤ B) :
    ∃ C, ∀ᶠ i in l, jnorm k (f i) (x i) ≤
      C * Real.exp (-(c / ((k+1:ℕ) : ℝ)) * t i) := by
  let d := c / ((k+1:ℕ) : ℝ)
  have hd : 0 < d := div_pos hc (Nat.cast_pos.mpr (Nat.succ_pos _))
  have small : Tendsto (fun i => Real.exp (-d * t i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr hd))
  refine ⟨|interpC (k+1) * A + B|, ?_⟩
  filter_upwards [h, small.eventually (gt_mem_nhds hr),
    small.eventually (gt_mem_nhds zero_lt_one)] with i hi hs hv
  let z := Real.exp (-d * t i)
  have hz : 0 < z := Real.exp_pos _
  have hz' : z ^ (k+1) = Real.exp (-c * t i) := by
    rw [← Real.exp_nat_mul, ← mul_assoc, mul_neg]
    congr 3
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hsub : ball (x i) z ⊆ ball (x i) r := ball_subset_ball hs.le
  rw [jnorm_le_iff]
  intro j hj
  refine (norm_iteratedFDeriv_on_ball hz
    (fun y hy => (hi y (hsub hy)).1)
    (fun y hy => (iteratedFDeriv_le_jnorm le_rfl).trans (hi y (hsub hy)).2.2)
    (fun y hy => (hi y (hsub hy)).2.1.contDiffWithinAt)
    (Nat.le_succ_of_le hj)).trans ?_
  rw [← hz', ← mul_assoc, ← add_mul, div_le_iff₀ (pow_pos hz _)]
  change _ ≤ _ * z * z ^ j
  rw [mul_assoc _ z, ← pow_succ']
  exact mul_le_mul (le_abs_self _)
    (pow_le_pow_of_le_one hz.le hv.le (Nat.succ_le_succ hj))
    (pow_nonneg hz.le _) (abs_nonneg _)

lemma interp {l : Filter I} {t : I → ℝ} {f : I → E → F} {x : I → E} {k : ℕ}
    (ht : Tendsto (fun i => |t i|) l atTop)
    (A B : ℝ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (h : ∀ᶠ i in l, ∀ y ∈ ball (x i) r,
      ‖f i y‖ ≤ A * Real.exp (-c * |t i|) ∧
      ContDiffAt ℝ (k+1:ℕ) (f i) y ∧ jnorm (k+1) (f i) y ≤ B) :
    Decay l t (fun i => jnorm k (f i) (x i)) := by
  obtain ⟨_, h⟩ := interp_exp ht A B hc hr h
  exact mk (div_pos hc (Nat.cast_pos.mpr (Nat.succ_pos _)))
    (h.mono fun i hi => by rwa [Real.norm_of_nonneg (jnorm_nonneg ..)])

variable {f : E → F} {k : ℕ}

/-- Pass from a tube to centers at fixed positive distance from its boundary. -/
lemma interior {t : E → ℝ} {m : Filter E}
    (h : Decay m t f) (B : ℝ)
    (hb : ∀ᶠ x in m, ContDiffAt ℝ (k+1:ℕ) f x ∧ jnorm (k+1) f x ≤ B)
    {l : Filter I} {s : I → ℝ} {x : I → E}
    (hs : Tendsto (fun i => |s i|) l atTop)
    {r : ℝ} (hr : 0 < r) (d : ℝ)
    (hsub : ∀ p ∈ m, ∀ᶠ i in l, ∀ y ∈ ball (x i) r, y ∈ p ∧ |s i| ≤ |t y| + d) :
    Decay l s (fun i => jnorm k f (x i)) := by

  obtain ⟨c,hc,A,hA,h⟩ := h
  apply interp hs (A * Real.exp (c*d)) B hc hr
  refine (hsub _ (h.and hb)).mono fun i hi y hy => ?_
  obtain ⟨⟨hy,hy'⟩,hd⟩ := hi y hy
  refine ⟨hy.trans ?_, hy'⟩
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le
  rw [neg_mul,neg_mul, ← sub_eq_add_neg, le_sub_iff_add_le,
    neg_add_le_iff_le_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left hd hc.le

lemma jnorm_bot {t : E →L[ℝ] ℝ} (h : Decay (comap t atBot) t f)
    (B : ℝ)
    (hb : ∀ᶠ x in comap t atBot, ContDiffAt ℝ (k+1:ℕ) f x ∧ jnorm (k+1) f x ≤ B) :
    Decay (comap t atBot) t (jnorm k f) := by
  have ht : Tendsto t (comap t atBot) atBot := tendsto_comap
  apply h.interior (x := id) B hb (tendsto_abs_atBot_atTop.comp ht) zero_lt_one ‖t‖
  intro p hp
  obtain ⟨a,ha⟩ := eventually_atBot.mp (eventually_comap.mp hp)
  filter_upwards [ht.eventually (eventually_le_atBot (a - ‖t‖))] with x hx y hy
  have hdiff : |t y - t x| ≤ ‖t‖ := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact (t.le_opNorm ..).trans (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [← dist_eq_norm]; exact (mem_ball.mp hy).le))
  refine ⟨ha (t y) ?_ y rfl, ?_⟩
  · exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hdiff) |>.trans (le_sub_iff_add_le.mp hx)
  · exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub (t x) (t y)).trans (by rwa [abs_sub_comm]))

lemma jnorm_top {t : E →L[ℝ] ℝ} (h : Decay (comap t atTop) t f)
    (B : ℝ)
    (hb : ∀ᶠ x in comap t atTop, ContDiffAt ℝ (k+1:ℕ) f x ∧ jnorm (k+1) f x ≤ B) :
    Decay (comap t atTop) t (jnorm k f) := by
  have he : comap (-t) atBot = comap t atTop := by
    change comap (Neg.neg ∘ t) atBot = _
    rw [← comap_comap, comap_neg_atBot]
  simpa only [he, Decay, neg_apply, abs_neg] using
    jnorm_bot (t := -t) (f := f) (k := k)
      (by simpa only [he, Decay, neg_apply, abs_neg]) B (by rwa [he])

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay
