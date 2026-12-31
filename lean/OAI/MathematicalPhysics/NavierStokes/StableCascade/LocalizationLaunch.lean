module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.LocalizationStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Jump.Statement
import Mathlib.Order.Interval.Set.Union
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CriticalStability
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Jump.Detection
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Jump.CancellingJumpsWithHeatFlows
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SobolevComparison
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Symmetries
import OAI.Analysis.Fourier.WeightedSobolev.JetBounds
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.VectorCalculus.Solenoidal


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.WeightedSobolev
open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.BoundedMild

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set _root_.MeasureTheory Filter
open scoped Topology Real ContDiff

namespace StableCascade

open scoped FastNormed FastVector FastLp FastSob

/-! ## Geometry of a cascade -/

section

public section

namespace Steps

variable {p : PhysicalRecovery.Param} {life : EReal} {v : ℝ → R3 → R3} {e : ℕ → Epoch}
variable (h : Steps p life v e)

private lemma nested {X : Type} [MetricSpace X] [CompleteSpace X] [Nonempty X] (x : ℕ → X)
    (r : ℕ → ℝ) (lim : Tendsto r atTop (𝓝 0)) (nn : ∀ n, 0 ≤ r n)
    (step : ∀ n, r (n + 1) + dist (x (n + 1)) (x n) ≤ r n) :
    Tendsto x atTop (𝓝 (limUnder atTop x)) ∧ ∀ n, dist (limUnder atTop x) (x n) ≤ r n := by
  have inc : Antitone fun n => Metric.closedBall (x n) (r n) :=
    antitone_nat_of_succ_le fun n => Metric.closedBall_subset_closedBall' (step n)
  have bound n m (le : n ≤ m) : dist (x m) (x n) ≤ r n :=
    inc le (Metric.mem_closedBall_self (nn _))
  have t := (cauchySeq_of_le_tendsto_0' r
    (fun n m h => (dist_comm ..).trans_le (bound n m h)) lim).tendsto_limUnder
  exact ⟨t, fun n => le_of_tendsto (t.dist tendsto_const_nhds)
    ((eventually_ge_atTop n).mono fun m => bound n m)⟩

include h

lemma len_limit : Tendsto (fun q => (e q).f.l) atTop (𝓝 0) := by
  refine (summable_of_ratio_norm_eventually_le (show 1 / 2 < (1 : ℝ) by norm_num)
    (.of_forall fun q => ?_)).tendsto_atTop_zero
  rw [Real.norm_of_nonneg (e (q + 1)).f.pos.le, Real.norm_of_nonneg (e q).f.pos.le,
    mul_comm, ← div_eq_mul_one_div]
  exact (h.step q).shrinks

lemma strict : StrictMono fun q => (e q).t := strictMono_nat_of_lt_succ fun q =>
  sub_pos.mp ((half_pos (sq_pos_of_pos (e q).f.pos)).trans_le (h.step q).time.1)

local notation "T" => (limUnder atTop (fun q => Epoch.t (e q)) : ℝ)
local notation "z" => limUnder atTop (fun q => Frame.c (Epoch.f (e q)))

lemma center :
    Tendsto (fun q => (e q).f.c) atTop (𝓝 z) ∧
      ∀ q, dist z (e q).f.c ≤ 2 * p.B ^ 3 * (e q).f.l := by
  refine nested _ _ (by simpa using h.len_limit.const_mul (2 * p.B ^ 3))
    (fun q => by pay [p.B_pos, (e q).f.pos]) (fun q => ?_)
  pay [p.B_pos, (e (q+1)).f.pos, (h.step q).shrinks, (h.step q).center]

lemma endpoint :
    Tendsto (fun q => (e q).t) atTop (𝓝 T) ∧ ∀ q, T - (e q).t ≤ 3 * (e q).f.l ^ 2 := by
  have nest := nested (fun q => (e q).t) (fun q => 3 * (e q).f.l ^ 2)
    (by simpa using (h.len_limit.pow 2).const_mul 3) (fun _ => by positivity) (fun q => by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (h.strict (Nat.lt_succ_self _)))]
      linarith only [(h.step q).time.2, sq_nonneg (e q).f.l,
        pow_le_pow_left₀ (e (q + 1)).f.pos.le (h.step q).shrinks 2])
  exact ⟨nest.1, fun q => (le_abs_self _).trans (nest.2 q)⟩

lemma before (q) : (e q).t < T :=
  (h.strict (Nat.lt_succ_self q)).trans_le (ge_of_tendsto h.endpoint.1
    ((eventually_ge_atTop _).mono fun _ le => h.strict.monotone le))

lemma remaining (q) :
    T - (e q).t ∈ Icc ((e q).f.l ^ 2 / 2) (3 * (e q).f.l ^ 2) :=
  ⟨(h.step q).time.1.trans (sub_le_sub_right (h.before _).le _), h.endpoint.2 q⟩

lemma cover (t) (ht : t ∈ Ico 0 T) : ∃ q, t ∈ Ico (e q).t (e (q + 1)).t := by
  obtain ⟨k, hk⟩ := (h.endpoint.1.eventually (lt_mem_nhds ht.2)).exists
  obtain ⟨q, _, ht⟩ := mem_iUnion₂.mp (Ico_subset_biUnion_Ico k (fun q => (e q).t)
    (show t ∈ Ico _ _ from ⟨by rw [h.initial]; exact ht.1, hk⟩))
  exact ⟨q, ht⟩

lemma unbounded (B) : ∃ t ∈ Ioo 0 T, ∃ x, B < ‖v t x‖ := by
  have lim : Tendsto (fun q => B * (p.Q * (e q).f.l)) atTop (𝓝 0) := by
    simpa using (h.len_limit.const_mul p.Q).const_mul B
  obtain ⟨q, hq, qpos⟩ := ((lim.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨t, ht, x, hx⟩ := (h.step q).lower
  have gap := (h.step 0).nonneg.trans_lt (h.strict qpos)
  exact ⟨t, ⟨gap.trans_le ht.1, ht.2.trans_lt (h.before _)⟩, x,
    ((lt_div_iff₀ (mul_pos p.Q_pos (e q).f.pos)).mpr hq).trans_le hx⟩

/-- No breakdown before T since all the epochs were reached; no going
beyond T since there's a speed peak within each epoch. -/
lemma endpoint_eq {k σ w} (g : DriftRegular p.ν k σ life v w) :
    life = T := by
  have le : (T : EReal) ≤ life :=
    le_of_tendsto (EReal.tendsto_coe.mpr h.endpoint.1) (.of_forall fun q =>
      (EReal.coe_le_coe_iff.mpr (h.strict (Nat.lt_succ_self q)).le).trans (h.step q).reached.le)
  refine le.antisymm' (le_of_not_gt ?_)
  intro gt
  obtain ⟨M, hM⟩ := (g.reg _ ((h.step 0).nonneg.trans (h.before 0).le) gt).bc
  obtain ⟨t, ht, x, hx⟩ := h.unbounded M
  exact hx.not_ge (hM t (Ioo_subset_Icc_self ht) x trivial).norm_le

lemma radius (q x) :
    min p.R (2 * (e q).f.l + dist x z) ≤ p.weightRadius (e q) x := by
  rw [PhysicalRecovery.Param.weight_eq, ← dist_eq_norm]
  apply min_le_min le_rfl
  calc
    _ ≤ 2 * (e q).f.l + (dist x (e q).f.c + dist z (e q).f.c) :=
      add_le_add le_rfl (dist_triangle_right ..)
    _ ≤ _ := by
      rw [add_comm (dist x _), ← add_assoc, add_le_add_iff_right]
      pay [h.center.2 q, (e q).f.pos, p.B_lb]

lemma speed (t : ℝ) (ht : t ∈ Ico 0 T) (x) :
    ‖v t x‖ ≤ p.Q * (1 + 1 / (√(T - t) + ‖x - z‖)) := by
  obtain ⟨q, hq⟩ := h.cover t ht
  have time : √(T - t) ≤ 2 * (e q).f.l := by
    pay [(sub_le_sub_left hq.1 _).trans (h.remaining q).2, (e q).f.pos]
  apply ((h.step q).speed t ⟨hq.1, hq.2.le⟩ x).trans
  rw [← dist_eq_norm]
  have den := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)) (dist_nonneg (x := x) (y := z))
  have le := (min_le_min le_rfl (add_le_add time le_rfl)).trans (h.radius q x)
  exact (div_le_div_of_nonneg_left p.Q_pos.le
    (lt_min (zero_lt_one.trans_le p.one_le_R) den) le).trans
      (by pay [p.Q_pos, p.one_le_R, den])

lemma envelope : Envelope p.Q T z v := by
  have dur : T ∈ Icc (1 / 2) 3 := by
    simpa [h.initial, Epoch.initial] using h.remaining 0
  refine ⟨p.Q_pos, by pay [dur.1, p.Q_lb], by pay [dur.2, p.Q_lb], ?_, ?_⟩
  · have : ‖z‖ ≤ 2 * p.B ^ 3 := by simpa [h.initial, Epoch.initial] using h.center.2 0
    pay [this, p.B_lb, p.pow_le_Q (m := 4) (by omega)]
  exact fun t ht => h.speed t ⟨ht.1.le, ht.2⟩

end Steps
end

end

/-! ## A ball where we get envelopes -/

/-- Absorb an additive unit perturbation of the flow into the envelope. -/
theorem Envelope.disturb {C T z u} (h : Envelope C T z u)
    {v : ℝ → R3 → R3} (hv : ∀ t ∈ Ioo 0 T, ∀ x, ‖v t x - u t x‖ ≤ 1) :
    Envelope (C + 1) T z v := by
  have h' := h.mono (lt_add_one _).le
  refine ⟨h'.pos, h'.lower, h'.upper, h'.loc, fun t ht x => ?_⟩
  rw [add_mul, one_mul, add_comm]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add ((hv t ht x).trans (le_add_of_nonneg_right (by positivity))) (h.speed t ht x))

section

local notation "X" => Leb ⊤ R3

namespace Jump

/-- Uniform envelopes for incoming velocities. -/
def Raw (ν : ℝ) (a : X) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ ∃ δ > 0, ∃ C > 0, ∀ p : History ν, p.Eligible a k δ → ∃ e, p.Around C e

variable {ν : ℝ} {a : X}

namespace History

variable {p : History ν} {k : ℕ} {δ : ℝ}

lemma add_right {C D e} (hν : 0 < ν)
    (h : p.Around C e) (cost : p.cost ≤ 1)
    (budget : p.Budget k δ) (hD : C + 1 ≤ D) :
    Envelope D e.1 e.2 p.velOut := by
  refine (h.2.disturb ?_).mono hD
  intro t ht x
  have hl : t < p.life := by rw [h.1]; exact EReal.coe_lt_coe ht.2
  rw [(budget.outgoing hν ht.1 hl).1, Pi.add_apply, add_sub_cancel_left]
  exact (norm_contRep_apply_le ..).trans ((p.cost_at t).trans cost)

lemma Eligible.start_bound (hp : p.Eligible a k δ) (low : δ ≤ 1) :
    ‖p.u 0‖ ≤ 1 + ‖a‖ :=
  (norm_le_norm_sub_add _ _).trans (add_le_add (hp.2.1.le.trans low) le_rfl)

end History

lemma Raw.open (h : Raw ν a) : ∀ᶠ b in 𝓝 a, Raw ν b := by
  obtain ⟨k, hk, δ, hd, C, hc, ball⟩ := h
  filter_upwards [Metric.ball_mem_nhds a (half_pos hd)] with b hb
  rw [Metric.mem_ball, dist_eq_norm] at hb
  refine ⟨k, hk, _, half_pos hd, C, hc, fun p hp => ?_⟩
  refine ball p ⟨hp.1, ?_, hp.2.2.raise (half_le_self hd.le)⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hp.2.1 hb).trans_eq (add_halves δ))

/-- Upgrade to stability (singular site and Hölder estimate). -/
lemma Raw.stable (h : Raw ν a) (hν : 0 < ν) :
    Stable ν a := by
  obtain ⟨k, hk, δ, hd, C, hc, ball⟩ := h
  let D := max (C + 1) (1 + ‖a‖ + 1)
  have hD : C + 1 ≤ D := le_max_left ..
  have hD' : C ≤ D := (lt_add_one C).le.trans hD
  have cost {p : History ν} (hp : p.Eligible a k (min δ 1)) : p.cost ≤ 1 :=
    hp.2.2.cost_le.trans (min_le_right ..)
  refine ⟨k, hk, min δ 1, lt_min hd zero_lt_one, D, hc.trans_le hD', ?_, ?_⟩
  · intro p hp
    obtain ⟨e, he⟩ := ball p ⟨hp.1, (lt_min_iff.mp hp.2.1).1, hp.2.2.raise (min_le_left ..)⟩
    have hb : ‖p.u 0‖ + 1 ≤ D :=
      le_max_of_le_right (add_le_add (hp.start_bound (min_le_right ..)) le_rfl)
    exact ⟨e, ⟨he.1, Comparison.unique_site hν p he, he.2.mono hD'⟩,
      History.add_right hν he (cost hp) hp.2.2 hD, (lt_add_one _).le.trans hb,
      (norm_add_le ..).trans ((add_le_add le_rfl ((p.cost_at 0).trans (cost hp))).trans hb)⟩
  · obtain ⟨K, hK, γ, hγ, late⟩ := Comparison.late ν D hν (hc.trans_le hD')
    refine ⟨K, hK, γ, hγ, fun p q e e' hp he hq he' => ?_⟩
    exact late p q e e' ⟨he.1.lifespan, he.1.envelope⟩ ⟨he'.1.lifespan, he'.1.envelope⟩
      (cost hp) (cost hq)

/-- Specialize to the no-jump case. -/
public lemma Stable.noJump (h : Stable ν a) (hν : 0 < ν) : ∃ C > 0, StableInSup ν C a := by
  obtain ⟨k, _, δ, hd, C, hc, hit, _⟩ := h
  have ex (f : X) (hf : Solenoidal f) (lt : ‖f - a‖ < δ) :
      ∃ e, FirstSingularity C (BoundedMild.lifespan ν f) (BoundedMild.velocity ν f) e := by
    obtain ⟨e, he⟩ := hit _ (History.plain_eligible hν hf lt)
    exact ⟨e, he.1⟩
  choose! e he using ex
  have := proveEvent
  obtain ⟨α, hα, K, hK, holder⟩ := EventTheory.event_holder ν C hν
  refine ⟨C, hc, δ, hd, e, he, α, hα, K, hK, fun f g hf hg lf lg => ?_⟩
  exact holder f g _ _ (he f hf lf).lifespan (he f hf lf).envelope
    (he g hg lg).lifespan (he g hg lg).envelope

/-! ## Change of viscosity -/

section
variable {f : X} {r : ℝ}

public lemma scale_max (hν : 0 < ν) (hr : 0 < r) {T : ℝ} (ht : ↑(r * T : ℝ) < lifespan ν f) :
    T < lifespan (ν * r) (r • f) ∧ EqOn (fun t => r • solution ν f (r * t))
      (solution (ν * r) (r • f)) (Icc 0 T) :=
  BoundedMild.scale_max hν hr ht

end

variable {r : ℝ}

lemma scale_lt (hr : 0 < r) {T : EReal} {t : ℝ} :
    t < (r : EReal) * T ↔ ↑(r⁻¹ * t : ℝ) < T := by
  induction T using EReal.rec
  · simp [EReal.coe_mul_bot_of_pos hr]
  · rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, inv_mul_lt_iff₀ hr]
  · simp only [EReal.coe_mul_top_of_pos hr, EReal.coe_lt_top]

/-- Rescale a history at the new viscosity back to the old. -/
def back (hν : 0 < ν) (hr : 0 < r) (q : History (ν * r)) : History ν where
  times := q.times.image (r * ·)
  jump t := r⁻¹ • q.jump (r⁻¹ * t)
  nonneg t ht := by
    obtain ⟨_, hs, rfl⟩ := Finset.mem_image.mp ht
    exact mul_nonneg hr.le (q.nonneg _ hs)
  off t ht := by
    rw [q.off, smul_zero]
    exact fun h => ht (Finset.mem_image.mpr ⟨_, h, mul_inv_cancel_left₀ hr.ne' _⟩)
  life := (r : EReal) * q.life
  pos := EReal.mul_pos (EReal.coe_pos.mpr hr) q.pos
  u t := r⁻¹ • q.u (r⁻¹ * t)
  restart s t hs hl lt clear := by
    have hi := inv_pos.mpr hr
    obtain ⟨life, sol⟩ := q.restart _ _ (mul_nonneg hi.le hs) ((scale_lt hr).mp hl)
      (mul_lt_mul_of_pos_left lt hi)
      (fun x hx hm => clear (r * x) ⟨(inv_mul_lt_iff₀ hr).mp hx.1, (lt_inv_mul_iff₀ hr).mp hx.2⟩
        (Finset.mem_image_of_mem _ hm))
    rw [← mul_sub] at life sol
    rw [← smul_add, scale_lt hr]
    have hv : ν * r * r⁻¹ = ν := mul_inv_cancel_right₀ hr.ne' ν
    constructor
    · rw [life]
      have h := life_scale (mul_pos hν hr) hi (q.out (r⁻¹ * s)) (t - s)
      rw [hv] at h
      exact h.symm
    · intro h
      rw [sol h]
      have e := (scale_max (mul_pos hν hr) hi (life.mp h)).2
        (right_mem_Icc.mpr (sub_nonneg.mpr lt.le))
      rw [hv] at e
      exact e

lemma scale_rep (f : X) (hf : contRep f =ᵐ[volume] f) (r : ℝ) :
    contRep (r • f) =ᵐ[volume] (r • f : X) ∧
    ⇑(contRep (r • f)) = r • (contRep f : R3 → R3) := by
  have ae := (Lp.coeFn_smul r f).trans (hf.symm.const_smul r)
  have eq := coe_contRep_eq ae (continuous_const.smul (contRep f).continuous)
  exact ⟨eq.symm ▸ ae.symm, eq⟩

lemma back_eligible (hν : 0 < ν) (hr : 0 < r) {k : ℕ} {δ : ℝ} {q : History (ν * r)}
    (hq : q.Eligible (r • a) k (r * δ)) :
    (back hν hr q).Eligible a k δ := by
  obtain ⟨⟨hs, hj⟩, near, ae, c, jet, total⟩ := hq
  have hi := inv_pos.mpr hr
  have hnorm := Real.norm_of_nonneg hi.le
  have hz : (back hν hr q).u 0 = r⁻¹ • q.u 0 := by simp only [back, mul_zero]
  refine ⟨⟨hz.symm ▸ ?_, fun t => ?_⟩, ?_,
    fun t => (scale_rep _ (ae _) _).1, fun t => r⁻¹ * c (r⁻¹ * t), ?_, ?_⟩
  · exact (hs.smul _).congr (Lp.coeFn_smul ..).symm
  · exact ((hj _).smul _).congr (Lp.coeFn_smul ..).symm
  · rw [hz, ← inv_smul_smul₀ hr.ne' a, ← smul_sub, norm_smul, hnorm]
    exact (inv_mul_lt_iff₀ hr).mpr near
  · intro t
    dsimp only [back]
    rw [(scale_rep _ (ae _) _).2]
    simpa only [hnorm] using! (jet (r⁻¹ * t)).const_smul r⁻¹
  · dsimp only [back]
    rw [Finset.sum_image (fun _ _ _ _ => mul_left_cancel₀ hr.ne'), ← Finset.mul_sum,
      inv_mul_le_iff₀ hr]
    simpa only [inv_mul_cancel_left₀ hr.ne']

/-- Viscosity change. Pull histories back to the old viscosity,
including budgets. Then push envelopes forward. -/
lemma Raw.scale (h : Raw ν a) (hν : 0 < ν) (hr : 0 < r) :
    Raw (ν * r) (r • a) := by
  obtain ⟨k, hk, δ, hd, C, hc, ball⟩ := h
  obtain ⟨D, hd', scale⟩ := Envelope.rescale r hr C hc
  refine ⟨k, hk, _, mul_pos hr hd, D, hd', fun q hq => ?_⟩
  obtain ⟨e, life, env⟩ := ball (back hν hr q) (back_eligible hν hr hq)
  have hl : q.life = ↑(e.1 / r : ℝ) := by
    rw [div_eq_inv_mul, EReal.coe_mul, ← life]
    dsimp only [back]
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
  refine ⟨(e.1 / r, e.2), hl, (scale _ _ _ env).congr ?_⟩
  intro t ht
  have ae := q.vel_ae (mul_pos hν hr) ht.1 (by rw [hl]; exact EReal.coe_lt_coe ht.2)
  dsimp only [History.vel, back]
  rw [inv_mul_cancel_left₀ hr.ne', (scale_rep _ ae _).2, smul_inv_smul₀ hr.ne']

/-! ## Short-time smoothing -/

variable (hν : 0 < ν) {k : ℕ}

include hν

/-- At any sufficiently early positive time, for histories sufficiently
close to a plain datum and with sufficiently small jump budget, `v` is
close in jets to the plain velocity.

Use short-time stability in `L∞`. Once the time `τ` is fixed we have
a uniform jet bound at that slice for all these histories (and the
plain one), so by interpolation it suffices to show closeness in
sup norm there. We do not compare with the datum directly in this
interpolation: the bound may grow as `τ` gets closer to 0. -/
lemma smooth_close
    (k : ℕ) {g : X} (hg : Solenoidal g) {ρ σ : ℝ} (hr : 0 < ρ) (hs : 0 < σ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ δ > 0, ∃ B,
      ∀ p : History ν, p.Eligible g (2 * k) δ →
      p.Through 0 τ B ∧
      (∀ t, JetBoundOn k 1 1 (p.w t) univ (min σ 1)) ∧
      JetBoundOn k 1 1 (p.v τ - BoundedMild.velocity ν g τ) univ ρ := by
  obtain ⟨κ, sh⟩ := Comparison.short hν
  let B := 1 + ‖g‖ + 1
  have hB : 0 < B := by unfold B; positivity
  filter_upwards [Comparison.tiny (6 * B) sh.pos, self_mem_nhdsWithin] with τ h ht
  change 0 < τ at ht
  have small : √(τ - 0) * (6 * B) ≤ κ := by simpa using h.le
  obtain ⟨C, _, jets⟩ := smoothing hν ht (2 * k) (6 * B)
  -- Choose jump uniformity threshold after getting C (which depends on τ).
  let fee d := interpCost 1 ^ (2 * k) * √(2 * (d + d) * (C + C))
  have c : Continuous (fun d => fee d + d) := by unfold fee; fun_prop
  obtain ⟨δ, ⟨hd, le⟩, cheap⟩ := ((eventually_mem_set.mpr
      (Ioc_mem_nhdsGT (lt_min hs zero_lt_one))).and
    (c.continuousWithinAt.eventually (gt_mem_nhds (by simpa [fee] using hr)))).exists
  have low := le.trans (min_le_right ..)
  have bound (p : History ν) (hp : p.Eligible g (2 * k) δ) :
      p.Through 0 τ (6 * B) ∧ JetBoundOn (2 * k) 1 1 (p.vel τ) univ C :=
    let s := sh.speed p le_rfl (by simpa using p.pos) ht.le
      (add_le_add (hp.start_bound low) (hp.2.2.cost_le.trans low)) small
    ⟨s, jets p τ le_rfl s.reached (fun _ => (p.w_small hν hp.2.2 _).weaken low) s.speed⟩
  refine ⟨δ, hd, 6 * B, fun p hp => ?_⟩
  let q := plain hν g
  obtain ⟨sp, jp⟩ := bound p hp
  obtain ⟨sq, jq⟩ := bound q (History.plain_eligible hν hg (by simpa))
  have w t := (p.w_small hν hp.2.2 t).order (show k ≤ 2 * k by omega)
  refine ⟨sp, fun t => (w t).weaken le, ?_⟩
  rw [History.v, sub_right_comm]
  refine JetBoundOn.weaken (JetBoundOn.sub ?_ (w τ)) cheap.le
  -- Interpolate. It suffices that velocities are close upon comparison at τ.
  intro x _
  refine ((jp.sub jq).subset (subset_univ _)).interp_half zero_lt_one (fun y _ => ?_)
  apply (p.vel_gap hν q ht sp.reached sq.reached y).trans
  apply (sh.diff p q le_rfl ht.le sp sq (by positivity) small).trans
  refine mul_le_mul_of_nonneg_left ((p.diffCost_le q _).trans ?_) zero_le_two
  rw [plain_cost, add_zero, plain_start]
  exact add_le_add hp.2.1.le hp.2.2.cost_le

/-! ## Entering the test -/

/-- At a positive time, the continuous trajectory `v` can be used as the
input to GH. The small heat drift permits transferring even the
continuation criterion from the actual evolution to this path. -/
lemma regular (p : History ν) (hp : p.Sol)
    {τ σ : ℝ} (hτ : 0 < τ) (hl : τ < p.life)
    (small : ∀ t, JetBoundOn k 1 1 (p.w t) univ (min σ 1)) :
    DriftRegular ν k σ (p.life - τ) (fun t => p.v (τ + t)) (fun t => p.w (τ + t)) := by
  have lt {t : ℝ} : t < p.life - τ ↔ ↑(τ + t : ℝ) < p.life := by
    rw [add_comm τ t, EReal.coe_add]
    exact EReal.lt_sub_iff_add_lt (by simp) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · simpa using (lt (t := 0)).mpr (by simpa using hl)
  · exact fun _ hT h => p.regularOn hν hp hτ hT (lt.mp h) small
  · intro T C hT bound
    refine lt.mpr (Comparison.extend p hν hτ.le hl
      (B := C + 1) (fun t ht hlf => ?_))
    obtain ⟨s, rfl⟩ := exists_add_of_le ht.1
    have bc := bound s ⟨nonneg_of_le_add_right ht.1, le_of_add_le_add_left ht.2.le⟩ (lt.mpr hlf)
    apply p.speed_le hν (hτ.trans_le ht.1) hlf
    intro x
    exact (norm_le_norm_sub_add ..).trans
      (add_le_add (bc x) (((small _).everywhere x).norm_le.trans (min_le_right ..)))

end Jump

namespace Launch

/-! ## The cascade test -/

open Jump (Raw)

variable {ν : ℝ}

lemma strong_start {w : Weight} (hw : 2 ≤ w.order) (hν : 0 < ν) (a : HartleySpace w R3) :
    Tendsto (SobolevSolution.solution ν 1 a) (𝓝[>] 0) (𝓝 a) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, t < SobolevSolution.lifespan ν 1 a := by
  have hl := SobolevSolution.lwp ℝ hw hν 1
  obtain ⟨T, hT, hT'⟩ := EReal.exists_between_coe_real (hl.lifespan_pos a)
  have h : 0 < T := EReal.coe_pos.mp hT
  constructor
  · have lim := (hl.continuous hT' 0 ⟨le_rfl, h.le⟩).tendsto
    rw [hl.solution_zero] at lim
    exact lim.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT h))
  · filter_upwards [Icc_mem_nhdsGT h] with t ht using
      (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hT'

variable {k : ℕ}

/-- The plain seed solution is close to the seed at short time,
in jets, simply by strong solution continuity. -/
lemma jet_center (hν : 0 < ν) (a : Sobolev (k + 2) R3) {ρ : ℝ} (hp : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), JetBoundOn k 1 1
      (BoundedMild.velocity ν (a.toLp ⊤) t - (a : R3 → R3)) univ ρ := by
  have hw : SobolevSolution.Good (.polynomial (k + 2)) := SobolevSolution.good_polynomial (by omega)
  obtain ⟨C, _, hC⟩ := HartleySpace.jetOn_bound R3 (k := k) (w := .polynomial (k + 2)) le_rfl
  obtain ⟨lim, life⟩ := strong_start hw.1 hν a
  have small : Tendsto (fun t => C * ‖SobolevSolution.solution ν 1 a t - a‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (lim.sub_const a).norm.const_mul C
  filter_upwards [small.eventually (gt_mem_nhds hp), life, self_mem_nhdsWithin] with t lt hl ht
  have ht' : 0 < t := ht
  have eq : BoundedMild.velocity ν (a.toLp ⊤) t - (a : R3 → R3) =
    (SobolevSolution.solution ν 1 a t - a : Sobolev (k + 2) R3) := by
    rw [velocity_toLp hw hν ht'.le hl]
    exact (funext (HartleySpace.sub_apply hw.1 _ _)).symm
  rw [eq]
  exact (hC _).weaken lt.le

/-- Running the cascade on v from the smoothed launch. -/
lemma raw_of_steps {g : PhysicalRecovery.Param} (a : Sobolev (g.k + 2) R3)
    (hg : Solenoidal (a.toLp ⊤)) {ρ σ : ℝ} (hr : 0 < ρ) (hs : 0 < σ)
    (test : ∀ life v w, DriftRegular g.ν g.k σ life v w →
      JetBoundOn g.k 1 1 (v 0 - (a : R3 → R3)) univ ρ → ∃ e, Steps g life v e) :
    Jump.Raw g.ν (a.toLp ⊤) := by
  have hν := g.ν_pos
  have hk := g.k_lb
  have hc := g.Q_pos
  have pos : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  obtain ⟨τ, center, ht, δ, hd, B, near⟩ := ((jet_center hν a (half_pos hr)).and
    (pos.and (Jump.smooth_close hν g.k hg (half_pos hr) hs))).exists
  refine ⟨2 * g.k, by omega, δ, hd, max (τ + (g.Q + 1)) B, lt_max_of_lt_left (by positivity),
    fun p hp => ?_⟩
  obtain ⟨early, small, jet⟩ := near p hp
  have reg := Jump.regular hν p hp.1 ht early.reached small
  have cascade := test _ _ _ reg (by
    rw [add_zero, ← sub_add_sub_cancel (p.v τ) (BoundedMild.velocity g.ν (a.toLp ⊤) τ), ← add_halves ρ]
    exact jet.add center)
  -- Localize. Then add back the heat response and prepend [0,τ].
  obtain ⟨e, steps⟩ := cascade
  let T := limUnder atTop (fun q => (e q).t)
  let z := limUnder atTop (fun q => (e q).f.c)
  have life : _ = (T : EReal) := steps.endpoint_eq reg
  have env := steps.envelope
  refine ⟨(τ + T, z), ?_, ?_⟩
  · change p.life = ↑(τ + T : ℝ)
    rw [add_comm, EReal.coe_add, ← life, EReal.sub_add_cancel]
  · refine Envelope.prepend ht.le (env.disturb ?_) (le_max_left ..)
      (fun t ht x => le_max_of_le_right ((p.vel_le ..).trans (early.speed t ht)))
    intro t _ x
    rw [Jump.History.v, Pi.sub_apply, sub_sub_cancel]
    exact ((small _).everywhere x).norm_le.trans (min_le_right ..)

lemma decay (B : ℝ) : MemLp (fun x => B / PhysicalRecovery.d x ^ 2) 2 volume := by
  have h := KernelOperators.memLp_weight (d := 3) (p := 2) (n := 2) (by norm_num)
  have eq : KernelOperators.weight 2 = fun x => (PhysicalRecovery.d x ^ 2)⁻¹ := funext fun x => by
    change PhysicalRecovery.d x ^ (-(2 : ℝ)) = _
    rw [Real.rpow_neg (PhysicalRecovery.d_pos x).le, Real.rpow_two]
  rw [eq] at h
  simpa only [div_eq_mul_inv] using h.const_mul B

public lemma memSob_seed {p : PhysicalRecovery.Param} {s : Certificate.Seed} (hs : s.Good p) (j) :
    MemSob (.polynomial j) s.a := by
  obtain ⟨B, hB⟩ := hs.decay j
  exact HartleySpace.memSob_of_jetNorm (fun x => (hB x).shrink (PhysicalRecovery.one_le_d x)) (decay B)

/-- Realize the certificate seed in Sobolev space, using its decay. -/
public lemma sob_seed {p : PhysicalRecovery.Param} {s : Certificate.Seed} (hs : s.Good p) :
    ∃ a : Sobolev (p.k + 2) R3, (a : R3 → R3) = s.a ∧ Solenoidal a := by
  have sm : ContDiff ℝ 1 s.a := hs.decay.smooth.of_le (by simp)
  have eq := HartleySpace.coe_ofFn (memSob_seed hs (p.k + 2)) sm.continuous
  refine ⟨_, eq, ?_⟩
  rw [eq]
  exact (solenoidal_iff_coordDivergence sm).mpr (funext hs.sol)

/-! ## Finishing -/

local notation "H" => Sobolev 3 R3

lemma hw3 : SobolevSolution.Good (.polynomial 3) := SobolevSolution.good_polynomial (by decide)

lemma sol_top {f : H} (hf : Solenoidal f) : Solenoidal (f.toLp ⊤) :=
  hf.congr (HartleySpace.toLp_ae hw3.1 le_top f).symm

/-- Lower to order three. Also for reading `Jump.StableFirstSingularities` with high Sobolev jumps. -/
public lemma lower_to_three {m : ℕ} (hm : 3 ≤ m) (b : Sobolev m R3) :
    ∃ c : H, (c : R3 → R3) = b ∧ c.toLp ⊤ = b.toLp ⊤ := by
  let c : H := HartleySpace.toWeight (.polynomial 3) b
  have eq : (c : R3 → R3) = b := HartleySpace.coe_toWeight (Weight.polynomial_le hm) _
  refine ⟨c, eq, Lp.ext ((HartleySpace.toLp_ae hw3.1 le_top c).trans ?_)⟩
  rw [eq]
  exact (HartleySpace.toLp_ae (Nat.le_trans (by decide) hm) le_top b).symm

/-- Choose the H³ launch radius, also when allowing jumps. -/
public theorem radius (a : H) {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, ∀ {f : H}, ‖f - a‖ < d → ‖f.toLp ⊤ - a.toLp ⊤‖ < r := by
  simp only [← dist_eq_norm]
  exact Metric.continuousAt_iff.mp ((HartleySpace.toLp ⊤).continuous.continuousAt (x := a)) r hr

lemma lift_first (hν : 0 < ν) {C : ℝ} {f : H} {e : Event}
    (h : FirstSingularity C (lifespan ν (f.toLp ⊤)) (BoundedMild.velocity ν (f.toLp ⊤)) e) :
    FirstSingularity C (SobolevSolution.lifespan ν 1 f)
      (fun t => SobolevSolution.solution ν 1 f t) e := by
  have life := (lifespan_toLp hw3 hν f).symm.trans h.lifespan
  have eq : EqOn (BoundedMild.velocity ν (f.toLp ⊤))
    (fun t => SobolevSolution.solution ν 1 f t) (Ioo 0 e.1) :=
    fun _ ht => velocity_toLp hw3 hν ht.1.le ((EReal.coe_lt_coe_iff.mpr ht.2).trans_eq life.symm)
  refine ⟨life, fun x => ?_, h.envelope.congr eq⟩
  rw [← h.unique x]
  exact ⟨(·.congr eq.symm), (·.congr eq)⟩

/-- Lift sup stability to H³ at the same center. -/
public theorem stable_h3 (hν : 0 < ν) {C : ℝ} {a : H} (h : StableInSup ν C (a.toLp ⊤)) :
    StableInH3 ν C a := by
  obtain ⟨r, hr, e, first, α, hα, K, hK, holder⟩ := h
  obtain ⟨d, hd, lt⟩ := radius a hr
  refine ⟨d, hd, fun f => e (f.toLp ⊤), ?_, α, hα, K, hK, ?_⟩
  · exact fun f hf lf => lift_first hν (first _ (sol_top hf) (lt lf))
  · intro f g hf hg lf lg
    rw [← map_sub, ← HartleySpace.norm_toLp_top hw3.1, map_sub]
    exact holder _ _ (sol_top hf) (sol_top hg) (lt lf) (lt lg)

/-- Recover the three stable neighborhoods at a center with jump stability. -/
lemma stable_balls (hν : 0 < ν) {a : H} (stable : Jump.Stable ν (a.toLp ⊤)) :
    ∃ C > 0, StableInH3 ν C a ∧ StableInSup ν C (a.toLp ⊤) ∧
      StableInL3 ν (a.toLp 3) := by
  obtain ⟨C, hc, sup⟩ := stable.noJump hν
  have top := HartleySpace.toLp_ae hw3.1 le_top a
  have three := HartleySpace.toLp_ae hw3.1 (p := 3) (by norm_num) a
  refine ⟨C, hc,
    stable_h3 hν sup, sup, stableInL3_of_stableInSup hν (three.trans top.symm) ?_ sup⟩
  obtain ⟨lim, life⟩ := strong_start hw3.1 hν a
  refine (((HartleySpace.toLp ⊤).continuous.tendsto _).comp lim).congr' ?_
  filter_upwards [life, self_mem_nhdsWithin] with t hl ht
  exact (BoundedMild.solution_toLp hw3 hν (le_of_lt ht) hl).symm

/-- Choose the compact §24 center inside a prescribed launch neighborhood.
The datum is in target-viscosity units. Dividing it by the viscosity ratio
returns data accepted by the same physical controller. -/
public theorem compact_in_launch {p : PhysicalRecovery.Param} {s : Certificate.Seed}
    (hs : s.Good p) {σ : ℝ} (hσ : 0 < σ)
    (test : ∀ life v w, DriftRegular p.ν p.k σ life v w →
      s.Accepts p.k (v 0) → ∃ e, Steps p life v e)
    {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ a : H, Solenoidal a ∧ ContDiff ℝ ∞ a ∧ HasCompactSupport (a : R3 → R3) ∧
      HasVanishingMoments N a ∧ s.Accepts p.k (r⁻¹ • (a : R3 → R3)) ∧
      Jump.Stable (p.ν * r) (a.toLp ⊤) ∧
      ∃ C > 0, StableInH3 (p.ν * r) C a ∧ StableInSup (p.ν * r) C (a.toLp ⊤) ∧
        StableInL3 (p.ν * r) (a.toLp 3) := by
  obtain ⟨b, hb, sol⟩ := sob_seed hs
  have hw : 2 ≤ (Weight.polynomial (p.k + 2)).order := Nat.le_add_left ..
  have hg := sol.congr (HartleySpace.toLp_ae hw le_top b).symm
  have raw : Raw p.ν (b.toLp ⊤) :=
    raw_of_steps (g := p) b hg hs.pos hσ fun L v w reg h =>
      test L v w reg (by rw [hb] at h; exact h)
  have scaled : Raw (p.ν * r) ((r • b).toLp ⊤) := by
    rw [map_smul]
    exact raw.scale p.ν_pos hr
  have sols : Solenoidal (r • b) := by
    rw [show ((r • b : Sobolev (p.k + 2) R3) : R3 → R3) = r • (b : R3 → R3) from
      funext (HartleySpace.smul_apply hw _ _)]
    exact sol.smul _
  obtain ⟨C, _, hC⟩ := HartleySpace.jetOn_bound R3
    (k := p.k) (w := .polynomial (p.k + 2)) le_rfl
  have near : ∀ᶠ a : Sobolev (p.k + 2) R3 in 𝓝 (r • b),
      Raw (p.ν * r) (a.toLp ⊤) ∧ C * ‖r⁻¹ • a - b‖ < s.ρ := by
    refine (((HartleySpace.toLp ⊤).continuous.tendsto _).eventually scaled.open).and ?_
    have cont : Continuous (fun a : Sobolev (p.k + 2) R3 => C * ‖r⁻¹ • a - b‖) := by fun_prop
    exact cont.continuousAt.eventually (gt_mem_nhds (by simpa [smul_smul, hr.ne'] using hs.pos))
  obtain ⟨a, ⟨ha, hsmall⟩, sola, smooth, compact, moments⟩ :=
    mem_closure_iff_nhds.mp (HartleySpace.mem_closure_solenoidal N sols) _ near
  obtain ⟨c, eq, same⟩ := lower_to_three (p.k_lb.trans (Nat.le_add_right ..)) a
  have accept : s.Accepts p.k (r⁻¹ • (a : R3 → R3)) := by
    have jet := (hC _).weaken hsmall.le
    rw [show ((r⁻¹ • a - b : Sobolev (p.k + 2) R3) : R3 → R3) = r⁻¹ • (a : R3 → R3) - s.a by
      ext x : 1
      rw [HartleySpace.sub_apply hw, HartleySpace.smul_apply hw, hb]; rfl] at jet
    exact jet
  have stable : Jump.Stable (p.ν * r) (c.toLp ⊤) := same.symm ▸ ha.stable (mul_pos p.ν_pos hr)
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, stable, stable_balls (mul_pos p.ν_pos hr) stable⟩
  all_goals rwa [eq]

/-- All three balls and jump stability from the single cascade test,
allowing any viscosity and any number of vanishing moments. -/
public theorem compact_balls (hyp : Transfers) : Jump.StableFirstSingularities := by
  intro ν hν N
  obtain ⟨p, s, hs, σ, hσ, test⟩ := hyp
  have center := compact_in_launch hs hσ test (div_pos hν p.ν_pos) N
  rw [mul_div_cancel₀ ν p.ν_pos.ne'] at center
  obtain ⟨a, sol, smooth, compact, moments, _, stable, balls⟩ := center
  exact ⟨a, a.toLp ⊤, a.toLp 3, sol, smooth, compact, moments,
    HartleySpace.toLp_ae hw3.1 le_top a, HartleySpace.toLp_ae hw3.1 (by norm_num) a, stable, balls⟩

end Launch
end
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
