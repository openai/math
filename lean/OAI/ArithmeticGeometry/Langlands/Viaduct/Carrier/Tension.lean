module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Paid
public import OAI.NumberTheory.Langlands.Degree.OptInterval
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Capacity tension and derivative comparison
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {V T : R.Bundle}


/-- Descending force: supports a convex potential at every point. -/
def Force (f d : ℝ → ℝ) : Prop :=
  ∀ u v, f u - f v ≤ (v - u) * d u

namespace Force

variable {f g d e : ℝ → ℝ}

lemma smul (h : Force f d) {c : ℝ} (hc : 0 ≤ c) :
    Force (fun u => c * f u) (fun u => c * d u) := by
  intro u v
  linarith [mul_le_mul_of_nonneg_left (h u v) hc]

lemma sum {ι : Type*} [Fintype ι] {f d : ι → ℝ → ℝ} (h : ∀ i, Force (f i) (d i)) :
    Force (fun u => ∑ i, f i u) (fun u => ∑ i, d i u) := by
  intro u v
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i u v

lemma compare (hf : Force f d) (hg : Force g e) {r : ℝ} (h : ∀ u, d u ≤ e u + r)
    {u v : ℝ} (huv : u ≤ v) :
    f u - f v ≤ g u - g v + (v - u) * r := by
  have step {a δ : ℝ} (hp : 0 ≤ δ) :
      (f a - f (a + δ)) ≤ (g a - g (a + δ)) + δ * r + δ * (e a - e (a + δ)) := by
    linarith [hf a (a + δ), hg (a + δ) a, mul_le_mul_of_nonneg_left (h a) hp]

  have step' {δ : ℝ} (hp : 0 ≤ δ) (n : ℕ) :
      f u - f (u + n * δ) ≤ g u - g (u + n * δ) + (n * δ) * r +
        δ * (e u - e (u + n * δ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      linarith [step (a := u + n * δ) hp]
  have ht : Tendsto (fun n : ℕ => (v - u) / n * (e u - e v)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (a := v-u) tendsto_natCast_atTop_atTop).mul_const (e u - e v)
  rw [← add_zero (g u - g v + _)]
  refine ge_of_tendsto (tendsto_const_nhds.add ht) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by positivity
  have h' := step' (div_nonneg (sub_nonneg.mpr huv) hp.le) n
  rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel] at h'
  exact h'

end Force

variable [R.Coherent]

/-- Demand at strike t; interval tension, centered at left rank. -/
def demand (a b : V.Cut) (t : ℝ) : V.Cut := V.degree.topOpt a b (-t)
def lever (a b : V.Cut) (t : ℝ) : ℝ := rk (demand a b t) - rk a
def tension (a b : V.Cut) (t : ℝ) : ℝ := -fee (demand a b t) - t * lever a b t

variable {a b c x : V.Cut}

lemma demand_opts (hab : a ≤ b) (t : ℝ) :
    demand a b t ∈ V.degree.opts a b (-t) :=
  V.degree.topOpt_mem hab _

lemma demand_mem (hab : a ≤ b) (t : ℝ) : demand a b t ∈ Set.Icc a b :=
  (demand_opts hab t).1

lemma demand_mono (ha : Paid a) (hab : a ≤ b) (h : b ≤ c) (t : ℝ) :
    demand a b t ≤ demand a c t :=
  V.degree.topOpt_mono ha.d hab h _

lemma demand_paid (ha : Paid a) (hab : a ≤ b) (t : ℝ) : Paid (demand a b t) := by
  apply Bundle.d_ne_bot.mp
  rw [ne_eq, ← Bundle.degree_apply, ← Degree.reward_eq_bot (v := -t), (demand_opts hab t).2]
  exact V.degree.optVal_ne_bot ⟨le_rfl, hab⟩ ha.d _

lemma tension_ge (ha : Paid a) (hx : Paid x) (l : a ≤ x) (r : x ≤ b) (t : ℝ) :
    -fee x - t * (rk x - rk a) ≤ tension a b t := by
  have h := (V.degree.mem_opts.mp (demand_opts (l.trans r) t)).2 x ⟨l,r⟩
  rw [Degree.reward, Degree.reward, Bundle.degree_apply, Bundle.degree_apply,
    hx.eq, (demand_paid ha (l.trans r) _).eq, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  rw [tension, lever]
  linarith

lemma force_lever (ha : Paid a) (hab : a ≤ b) : Force (tension a b) (lever a b) := by
  intro u v
  rw [tension, lever]
  obtain ⟨l,r⟩ := demand_mem hab u
  linarith [tension_ge ha (demand_paid ha hab u) l r v]

lemma tension_diff_le (hv : V.Neutral) (ha : Paid a) (hab : a ≤ b) (t : ℝ) :
    tension a b 0 - tension a b t ≤ fee a := by
  have h : tension a b 0 ≤ 0 := by simpa [tension] using fee_nn hv (demand a b 0)
  linarith [tension_ge ha ha le_rfl hab t]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
