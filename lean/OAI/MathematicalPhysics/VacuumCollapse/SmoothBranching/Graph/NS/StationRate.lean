module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.StationDynamics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Gain

/-!
# Positive-order bunching at a station

Backward tangent growth, raised to any of the orders 1 through
`R`, times forward contact gain, tends uniformly to zero on
the sphere on long blocks. We also record a local two-point
consequence, for the passage-to-the-limit estimates.

Compare Ac2: block proof of strict bunching from seam
hypotheses, here using the pole test of `Weight`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS

set_option autoImplicit false

open Set Filter Topology SphereField

variable {d : ℕ} {B : ℝ × V d → V d} {P : ℝ} {src sink x : V d} {R : ℕ} {χ : ℝ}
  {a : ℝ × V d → ℝ}

public lemma Periodic.jac_backward (h : Periodic B P) (n : ℕ) :
    jacStep B (n * P) 0 = jacStep B 0 (-(n * P)) := by
  simpa only [zero_add, neg_add_cancel] using h.jac_shift (Steps.forward P) n 0 (-(n * P))

section
open Extensions

variable {E : Type*} [NormedAddCommGroup E]

lemma diagonal {K : Set E} {P : E → E → Prop} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (x, x), P z.1 z.2) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist x y ≤ δ → P x y := by
  have he : ∀ᶠ u in 𝓝 (0 : E), ∀ x ∈ K, P x (x - u) := by
    refine hK.eventually_all (fun x hx => ?_)
    have ht := (tendsto_snd (f := 𝓝 (0 : E)) (g := 𝓝 x)).prodMk_nhds
      (tendsto_snd.sub tendsto_fst)
    rw [sub_zero] at ht
    exact ht.eventually (h x hx)
  obtain ⟨δ, hδ, hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  refine ⟨δ, hδ, fun x hx y hxy => ?_⟩
  have hm : x - y ∈ Metric.closedBall 0 δ := by
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  simpa only [sub_sub_cancel] using hd hm x hx

lemma local_weight [NormedSpace ℝ E] {f : E → E} {w : E → ℝ} {x : E}
    (hc : ContDiffAt ℝ 1 f x) (hp : 0 < w x) (hw : ContinuousAt w x)
    (h : w x * ‖fderiv ℝ f x‖ < 1) :
    ∀ᶠ z in 𝓝 (x, x), w z.1 * dist (f z.1) (f z.2) ≤ dist z.1 z.2 := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_between ((lt_div_iff₀' hp).mpr h)
  obtain ⟨s, hs, hl⟩ := (hc.hasStrictFDerivAt one_ne_zero).exists_lipschitzOnWith_of_nnnorm_lt
    ⟨c, (norm_nonneg _).trans hc₁.le⟩ hc₁
  have ev : ∀ᶠ y in 𝓝 x, 0 < w y ∧ w y * c < 1 :=
    (hw.eventually (lt_mem_nhds hp)).and
      ((hw.mul_const c).eventually (gt_mem_nhds ((lt_div_iff₀' hp).mp hc₂)))
  filter_upwards [continuousAt_fst.eventually (ev.and hs), continuousAt_snd hs]
    with z hz hz'
  have hh : dist (f z.1) (f z.2) ≤ c * dist z.1 z.2 := hl.dist_le_mul _ hz.2 _ hz'
  refine (mul_le_mul_of_nonneg_left hh hz.1.1.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left dist_nonneg hz.1.2.le

end

namespace Dynamics

variable (h : Dynamics B P src sink R χ)
include h

lemma sink_power {j : ℕ} (hj : j ∈ Icc 1 R) :
    Tendsto (fun n : ℕ =>
      Real.exp (-χ * (n * P)) * ‖jacStep B 0 (-(n * P)) sink‖ ^ j) atTop (𝓝 0) := by
  have ht := h.sink_rate.pow j
  have hj' : 0 < j := hj.1
  rw [zero_pow hj'.ne'] at ht
  refine squeeze_zero (fun _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg (norm_nonneg _) _))
    (fun n => ?_) ht
  rw [mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg (norm_nonneg _) _)
  have he : -χ * (n * P) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr h.chi_pos.le) (mul_nonneg (Nat.cast_nonneg _) h.pos.le)
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr h.R_pos), mul_comm]
  exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hj.2) he

lemma weight_bunch {g : ℕ → V d → ℝ}
    (w : Weight {x | rad x = 1} (fun n => step B 0 (-(n * P))) g)
    (src_eq : ∀ n, g n src = 1)
    (sink_eq : ∀ n, g n sink = Real.exp (-χ * (n * P)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ Icc 1 R, ∀ x, rad x = 1 →
      g n x * ‖jacStep B 0 (-(n * P)) x‖ ^ j < ε := by
  rw [eventually_all_finite (finite_Icc ..)]
  intro j hj
  have wj := h.weight (Steps.backward P) (isCompact_rad_eq 1)
    subset_rfl (fun _ => ne_zero)
  refine (w.mul (wj.pow j)).poles (fun x hx => ?_) hε
  have eq (n : ℕ) : φ B (-(n * P), x) = step B 0 (-(n * P)) x :=
    (step_eq_flow _ _ hx).symm
  obtain rfl | hne := eq_or_ne x sink
  · exact ⟨x, hx, tendsto_const_nhds.congr (fun n => (h.backward_sink n).symm.trans (eq n)),
      by simpa only [sink_eq] using h.sink_power hj⟩
  · have hj' : 0 < j := hj.1
    exact ⟨src, h.rad_src, (h.src_basin hx hne).congr eq, by
      simpa only [src_eq, one_mul, zero_pow hj'.ne'] using h.src_jac.pow j⟩

lemma two_point (T : ℝ) (g : V d → ℝ)
    (gc : ∀ x, rad x = 1 → ContinuousAt g x)
    (gp : ∀ x, 0 < g x)
    (small : ∀ x, rad x = 1 → g x * ‖jacStep B T 0 x‖ ^ 2 < 1 / 64) :
    ∃ δ > 0, ∀ x y, rad x = 1 → rad y = 1 → dist x y ≤ δ →
      8 * √(g (φ B (T, x))) * dist x y ≤ dist (φ B (T, x)) (φ B (T, y)) := by
  let w x := 8 * √(g x)
  have wp x : 0 < w x := mul_pos (by norm_num) (Real.sqrt_pos.mpr (gp x))
  have ws x (hx : rad x = 1) : w x * ‖jacStep B T 0 x‖ < 1 := by
    apply (sq_lt_sq₀ (mul_nonneg (wp x).le (norm_nonneg _)) zero_le_one).mp
    unfold w
    rw [mul_pow, mul_pow, Real.sq_sqrt (gp x).le]
    linarith only [small x hx]
  let A x y := w x * dist (step B T 0 x) (step B T 0 y) ≤ dist x y
  have ev x (hx : rad x = 1) : ∀ᶠ z in 𝓝 (x, x), A z.1 z.2 :=
    local_weight (h.cd_step T 0 (ne_zero hx)) (wp x) ((gc x hx).sqrt.const_mul _) (ws x hx)
  let p x := φ B (T, x)
  have hp x (hx : rad x = 1) : ∀ᶠ z in 𝓝 (x, x), A (p z.1) (p z.2) := by
    have cp : ContinuousAt p x :=
      (h.field.cd_φ (t := T) trivial hx).continuousAt.comp (x := x)
        (f := fun x => (T, x)) (continuousAt_const.prodMk continuousAt_id)
    have c : ContinuousAt (Prod.map p p) (x, x) := cp.prodMap cp
    exact c.eventually (ev (p x) (h.field.rad_φ trivial hx))
  obtain ⟨δ, hδ, hd⟩ := diagonal (P := fun x y => A (p x) (p y)) (isCompact_rad_eq _) hp
  refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
  have back x (hx : rad x = 1) : step B T 0 (p x) = x :=
    (step_eq_flow _ _ (h.field.rad_φ trivial hx)).trans (h.field.flow_back trivial trivial hx)
  have hi := hd x hx y hxy
  unfold A at hi
  rwa [back x hx, back y hy] at hi

variable (ha : Rates B P src sink χ a)

public lemma gain_φ (T : ℝ) (hx : rad x = 1) :
    gain B a 0 T (φ B (T, x)) = Real.exp (∫ t in (0:ℝ)..T, a (t, φ B (t, x))) :=
  gain_flow (h.field.lives trivial trivial hx) (h.field.lives trivial trivial hx)

include ha

public lemma continuousAt_gain (T : ℝ) (hx : rad x = 1) :
    ContinuousAt (gain B a 0 T) x := by
  have hr u : rad ((odeC B).flow T x u) = 1 := h.field.rad_flow trivial trivial hx
  have hc := gain_contDiffAt (n := 0) (by decide) (s := 0) (t := T)
    (h.field.lives trivial trivial hx)
    (fun u _ => (h.field.cd trivial (hr u)).of_le zero_le_one)
    (fun u _ => ha.cd _ (hr u))
  exact hc.continuousAt.comp (f := fun y => (0, T, y)) (continuousAt_const.prodMk
    (continuousAt_const.prodMk continuousAt_id))

public lemma gain_add (n m : ℕ) (hx : rad x = 1) :
    gain B a 0 ((↑(n + m):ℝ) * P) x =
      gain B a 0 (n * P) x * gain B a 0 (m * P) (φ B (-(n * P), x)) := by
  have e := gain_mul (a := a) (r := 0) (s := m * P) (t := n * P + m * P)
    (h.field.lives trivial trivial hx) (h.field.lives trivial trivial hx)
    (fun u _ => (ha.cd u (h.field.rad_flow trivial trivial hx)).continuousAt)
  have shift := h.flow_shift (Steps.forward P) (n + m) 0 x (-(n * P))
  rw [zero_add, Nat.cast_add, add_mul, neg_add_cancel_left] at shift
  rw [Nat.cast_add, add_mul, ← e, shift, mul_comm]
  have g : gain B a (0 + m * P) (n * P + m * P) x = gain B a 0 (n * P) x :=
    gain_periodic
      (fun t y => (Steps.forward P).period (f := fun t => B (t, y))
        (fun _ => h.period ..) m t)
      (fun t y => (Steps.forward P).period (f := fun t => a (t, y))
        (fun _ => ha.period ..) m t) _ _ _
  rw [zero_add] at g
  rw [g]
  rfl

lemma gain_power (hx : rad x = 1) (hf : φ B (P, x) = x) (n : ℕ) :
    gain B a 0 (n * P) x = Real.exp (↑n * ∫ t in (0:ℝ)..P, a (t, φ B (t, x))) := by
  rw [Real.exp_nat_mul, ← h.gain_φ P hx, hf]
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, gain_self, pow_zero]
  | succ n ih =>
    rw [h.gain_add ha n 1 hx, h.fixed (Steps.backward P) n hx hf, ih,
      Nat.cast_one, one_mul, pow_succ]

public lemma gain_src (n : ℕ) : gain B a 0 (n * P) src = 1 := by
  rw [h.gain_power ha h.rad_src h.src_fixed, ha.int_src, mul_zero, Real.exp_zero]

public lemma gain_sink (n : ℕ) :
    gain B a 0 (n * P) sink = Real.exp (-χ * (n * P)) := by
  rw [h.gain_power ha h.rad_sink h.sink_fixed, ha.int_sink, mul_left_comm]

public lemma weight_gain :
    Weight {x | rad x = 1} (fun n => step B 0 (-(n * P))) (fun n => gain B a 0 (n * P)) where
  compact := isCompact_rad_eq _
  maps n _ hx := h.rad_step _ _ (ne_zero hx)
  cont n x hx := (h.continuousAt_gain ha _ hx).continuousWithinAt
  nonneg _ _ _ := (gain_pos ..).le
  submultiplicative n m x hx := by
    rw [step_eq_flow _ _ hx]
    exact (h.gain_add ha n m hx).le

public theorem bunch {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, rad x = 1 → ∀ j ∈ Icc 1 R,
      gain B a 0 (n * P) x * ‖jacStep B (n * P) 0 x‖ ^ j < ε := by
  filter_upwards [h.weight_bunch (h.weight_gain ha) (h.gain_src ha) (h.gain_sink ha) hε]
    with n hn x hx j hj
  rw [h.jac_backward]
  exact hn j hj x hx

public theorem local_bunch (hR : 2 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∃ δ > 0, ∀ x y, rad x = 1 → rad y = 1 → dist x y ≤ δ →
      8 * Real.exp ((∫ t in (0:ℝ)..n * P, a (t, φ B (t, x))) / 2) * dist x y ≤
        dist (φ B (n * P, x)) (φ B (n * P, y)) := by
  filter_upwards [h.bunch ha (ε := 1 / 64) (by norm_num)] with n hn
  obtain ⟨δ, hδ, hd⟩ := h.two_point (n * P) (gain B a 0 (n * P))
    (fun _ => h.continuousAt_gain ha _) (fun _ => gain_pos ..)
    (fun x hx => hn x hx 2 ⟨by decide, hR⟩)
  refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
  rw [Real.exp_half, ← h.gain_φ _ hx]
  exact hd x y hx hy hxy

end Dynamics

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS
