module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Profile polynomials

Constant + linear + multiple of the Minkowski quadratic form.
Germ rigidity from a pure-trace Hessian. Also positivity facts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

abbrev Coeff := ℝ × X × ℝ

def Q (q : Coeff) (x : X) := q.1 + q.2.1 ⬝ᵥ x + q.2.2 * bil (eta 4) x x

variable (p q : Coeff) (x : X) (i j : Fin 4)

lemma Q_zero : Q 0 x = 0 := by simp [Q]

lemma Q_add : Q (p + q) x = Q p x + Q q x := by
  simp only [Q, Prod.fst_add, Prod.snd_add, add_dotProduct]
  rarith

lemma Q_smul (r : ℝ) : Q (r • q) x = r * Q q x := by
  simp only [Q, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
  rarith

lemma Q_contDiff (k : ℕ∞ω) : ContDiff ℝ k (Q q) :=
  (contDiff_const.add (contDiff_const.dotProduct contDiff_id)).add
    (contDiff_const.mul (contDiff_const.bil contDiff_id contDiff_id))

lemma Q_continuous : Continuous (Q q) := (Q_contDiff q 0).continuous

lemma Q_tendsto {ι : Type} {l : Filter ι} {r : ι → Coeff} {y : ι → X}
    (hq : Tendsto r l (𝓝 q)) (hx : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => Q (r i) (y i)) l (𝓝 (Q q x)) :=
  (hq.fst_nhds.add (hq.snd_nhds.fst_nhds.dotProduct hx)).add
    (hq.snd_nhds.snd_nhds.mul (tendsto_const_nhds.bil hx hx))

private lemma pd_self : pd i (fun y => y) x = Pi.single i 1 := pd_id

private lemma pd_linear (b : X) : pd i (fun y => b ⬝ᵥ y) x = b i := by
  rw [pd_dotProduct, pd_const, pd_self, zero_dotProduct, zero_add, dotProduct_single, mul_one]
  exacts [differentiableAt_const _, differentiableAt_id]

lemma Q_pd : pd i (Q q) x = q.2.1 i + 2 * q.2.2 * (eta 4 *ᵥ x) i := by
  unfold Q
  rw [pd_fun_add]
  · rw [pd_const_add, pd_linear, pd_const_mul, pd_bil, pd_const, pd_self, zero_bil,
      bil_comm (isSymm_eta _) x, bil_single_left]
    · rarith
    exacts [differentiableAt_const _, differentiableAt_id, differentiableAt_id]
  · exact (differentiableAt_const _).add ((differentiableAt_const _).dotProduct differentiableAt_id)
  · exact (differentiableAt_const _).mul
      ((differentiableAt_const _).bil differentiableAt_id differentiableAt_id)

lemma Q_pd_pd : pd i (pd j (Q q)) x = 2 * q.2.2 * eta 4 i j := by
  rw [funext (fun y => Q_pd q y j), pd_const_add, pd_const_mul]
  rw [show (fun y => (eta 4 *ᵥ y) j) = (fun y => eta 4 j ⬝ᵥ y) from rfl,
    pd_linear, (isSymm_eta _).apply]

variable {p q x}

lemma coeff_eq (h : Q p =ᶠ[𝓝 x] Q q) : p = q := by
  have hc : p.2.2 = q.2.2 := by
    have e := (h.pd 0).pd_eq (i := 0)
    rw [Q_pd_pd, Q_pd_pd, eta_zero] at e
    rarith [e]
  have hb : p.2.1 = q.2.1 := funext fun i => by
    have e := h.pd_eq (i := i)
    rw [Q_pd, Q_pd, hc] at e
    exact add_right_cancel e
  refine Prod.ext ?_ (Prod.ext hb hc)
  have e := h.self_of_nhds
  rw [Q, Q, hb, hc] at e
  exact add_right_cancel (add_right_cancel e)

variable {f g : X → ℝ}

private lemma germ_of_pd (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (h : f x = g x) (d : ∀ i, pd i f =ᶠ[𝓝 x] pd i g) : f =ᶠ[𝓝 x] g := by
  obtain ⟨r, hr, k⟩ := Metric.mem_nhds_iff.mp
    ((hf.eventually (by decide)).and ((hg.eventually (by decide)).and (eventually_all.mpr d)))
  refine eventuallyEq_of_mem (Metric.ball_mem_nhds x hr)
    (Metric.isOpen_ball.eqOn_of_fderiv_eq (𝕜 := ℝ) (convex_ball x r).isPreconnected
      (fun _ hy => ((k hy).1.differentiableAt one_ne_zero).differentiableWithinAt)
      (fun _ hy => ((k hy).2.1.differentiableAt one_ne_zero).differentiableWithinAt)
      ?_ (Metric.mem_ball_self hr) h)
  intro y hy
  apply ContinuousLinearMap.ext; intro v
  rw [fderiv_apply_eq_sum_pd, fderiv_apply_eq_sum_pd]
  exact Finset.sum_congr rfl fun i _ => by rw [(k hy).2.2 i]

/-- Integrating a pure-trace Hessian. -/
lemma polynomial (hf : ContDiffAt ℝ 3 f x)
    (h : ∀ᶠ y in 𝓝 x, ∃ r : ℝ, ∀ i j, pd i (pd j f) y = r * eta 4 i j) :
    ∃ q, f =ᶠ[𝓝 x] Q q := by
  let r := pd 1 (pd 1 f)
  have k : ∀ᶠ y in 𝓝 x, ∀ i j, pd i (pd j f) y = r y * eta 4 i j := by
    filter_upwards [h] with y hy
    obtain ⟨s, e⟩ := hy
    have : r y = s := by simpa [r, eta_apply] using e 1 1
    rw [this]
    exact e
  have hr : r =ᶠ[𝓝 x] fun _ => r x := by
    have d := (hf.pd 1 (m := 2) (by decide)).pd 1 (m := 1) (by decide)
    refine germ_of_pd d contDiffAt_const rfl fun i => ?_
    obtain ⟨j, hj, hij⟩ : ∃ j : Fin 4, j ≠ 0 ∧ i ≠ j :=
      (by decide : ∀ i : Fin 4, ∃ j, j ≠ 0 ∧ i ≠ j) i
    have e : pd j (pd j f) =ᶠ[𝓝 x] r := k.mono fun _ hy => by
      simpa [eta_apply, hj] using hy j j
    have z : pd i (pd j f) =ᶠ[𝓝 x] (fun _ => 0) := k.mono fun _ hy => by
      simpa [eta_apply, hij] using hy i j
    filter_upwards [e.pd i, z.pd j, hf.eventually (by decide)] with y hy zy dy
    rw [← hy, pd_comm (dy.pd j (by decide)), zy, pd_const, pd_const]
  let c := r x / 2
  let b : X := fun i => pd i f x - 2 * c * (eta 4 *ᵥ x) i
  let q : Coeff := (f x - (b ⬝ᵥ x + c * bil (eta 4) x x), b, c)
  have hq := (Q_contDiff q 3).contDiffAt (x := x)
  refine ⟨q, germ_of_pd (hf.of_le (by decide)) (hq.of_le (by decide)) ?_ fun j =>
    germ_of_pd (hf.pd j (by decide)) (hq.pd j (by decide)) ?_ fun i => ?_⟩
  · simp [Q, q, add_assoc]
  · rw [Q_pd]
    exact (sub_add_cancel ..).symm
  · have : 2 * q.2.2 = r x := by change 2 * (r x / 2) = _; rarith
    filter_upwards [k, hr] with y hy he
    rw [hy, he, Q_pd_pd, this]

/-! Positivity -/

private lemma mixed_sign {c : ℝ} (h : ∀ v, 0 ≤ c * bil (eta 4) v v) : c = 0 :=
  le_antisymm (by simpa [bil_single, eta_apply] using h (Pi.single 0 1))
    (by simpa [bil_single, eta_apply] using h (Pi.single 1 1))

lemma Q_pos (hq : q ≠ 0) (h : ∀ᶠ y in 𝓝 x, 0 ≤ Q q y) : 0 < Q q x := by
  refine lt_of_le_of_ne h.self_of_nhds fun he => hq ?_
  have k : Tendsto (fun y => x + y) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (continuous_id.tendsto (0 : X))
  have m : Tendsto (fun y => x - y) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (continuous_id.tendsto (0 : X))
  have hc : q.2.2 = 0 := mixed_sign fun v => by
    have t : Tendsto (fun r : ℝ => r • v) (𝓝[>] 0) (𝓝 0) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa using ((continuous_id.tendsto (0 : ℝ)).smul (tendsto_const_nhds (x := v)))
    obtain ⟨r, hr, h₁, h₂⟩ := (eventually_mem_nhdsWithin.and
      (t.eventually ((k.eventually h).and (m.eventually h)))).exists
    unfold Q at he h₁ h₂
    rw [bil_add_self (isSymm_eta 4), dotProduct_add, bil_smul_smul] at h₁
    rw [bil_sub_self (isSymm_eta 4), dotProduct_sub, bil_smul_smul] at h₂
    exact nonneg_of_mul_nonneg_left (by rarith [h₁, h₂, he]) (pow_pos (show 0 < r from hr) 2)
  apply coeff_eq (x := x)
  have l : Tendsto (fun y => x - (y - x)) (𝓝 x) (𝓝 x) := by
    exact m.comp (show Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) by
      simpa using (continuous_id.tendsto x).sub (tendsto_const_nhds (x := x)))
  filter_upwards [h, l.eventually h] with y h₁ h₂
  rw [Q_zero]
  simp only [Q, hc, zero_mul, dotProduct_sub] at he h₁ h₂ ⊢
  rarith [he, h₁, h₂]

def Constant (q : Coeff) := q.2 = 0

lemma Constant.value (h : Constant q) (x : X) : Q q x = q.1 := by
  unfold Constant at h
  simp [Q, h]

lemma constant_of_univ (h : ∀ x, 0 < Q q x) : Constant q := by
  have ha : 0 < q.1 := by simpa [Q, bil_zero_left] using h 0
  have hc : q.2.2 = 0 := mixed_sign fun v => by
    by_contra! hn
    -- cancel quadratic part against the constant term
    let r := √(q.1 / -(q.2.2 * bil (eta 4) v v))
    have he : r ^ 2 * -(q.2.2 * bil (eta 4) v v) = q.1 := by
      have hp := neg_pos.mpr hn
      exact (eq_div_iff hp.ne').mp (Real.sq_sqrt (div_pos ha hp).le)
    have h₁ := h (r • v)
    have h₂ := h (-(r • v))
    simp only [Q, bil_neg_neg, bil_smul_smul, dotProduct_neg] at h₁ h₂
    rarith [he, h₁, h₂]
  refine Prod.ext (funext fun i => ?_) hc
  change q.2.1 i = 0
  by_contra hn
  have k := h (Pi.single i (-(q.1 / q.2.1 i)))
  rw [Q, hc, zero_mul, dotProduct_single, mul_neg, mul_div_cancel₀ _ hn] at k
  rarith [k]

def LinearQ (q : Coeff) := q.1 = 0 ∧ q.2.2 = 0

lemma LinearQ.value (h : LinearQ q) (x : X) : Q q x = q.2.1 ⬝ᵥ x := by
  simp [Q, h.1, h.2]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
