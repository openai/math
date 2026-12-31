module

public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Kepler invariants

Energy, angular momentum, eccentricity vector; compactness of negative-energy
families away from zero angular momentum. Global elliptic periodicity.

The periodicity result, `exists_periodic`, includes the circular case. We use
energy and angular momentum to get global existence directly; then Kepler's
equation (expressed using the dilation moment) gives the eccentric anomaly,
and we check that the centered position and scaled momentum just rotate.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Kepler

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {d : ℕ}

private theorem radicand_pos {e : ℝ} (he : e < 0) : 0 < -2 * e := by est [he]

section analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {k e : E → ℝ} {q p : E → V d} {u : E → V d × V d}

theorem analyticAt_energy (hk : AnalyticAt ℝ k x) (hq : AnalyticAt ℝ q x)
    (hp : AnalyticAt ℝ p x) (h : q x ≠ 0) :
    AnalyticAt ℝ (fun x => energy (k x) (q x) (p x)) x := by
  unfold energy
  cd [hk, hq, hp] <;> simp [h]

theorem analyticAt_force (hk : AnalyticAt ℝ k x) (hq : AnalyticAt ℝ q x) (h : q x ≠ 0) :
    AnalyticAt ℝ (fun x => force (k x) (q x)) x := by
  unfold force
  cd [hk, hq] <;> simp [h]

theorem analyticAt_vec (hk : AnalyticAt ℝ k x) (hu : AnalyticAt ℝ u x) (h : (u x).1 ≠ 0) :
    AnalyticAt ℝ (fun x => vec (k x) (u x)) x := by
  unfold vec
  exact AnalyticAt.prod (by cd [hu]) (analyticAt_force hk (by cd [hu]) h)

theorem analyticAt_ecc (hk : AnalyticAt ℝ k x) (hq : AnalyticAt ℝ q x) (hp : AnalyticAt ℝ p x)
    (h₁ : k x ≠ 0) (h₂ : q x ≠ 0) :
    AnalyticAt ℝ (fun x => ecc (k x) (q x) (p x)) x := by
  unfold ecc
  cd [hk, hq, hp] <;> simp [h₁, h₂]

theorem analyticAt_axis (hk : AnalyticAt ℝ k x) (hq : AnalyticAt ℝ q x)
    (hp : AnalyticAt ℝ p x) (h₁ : k x ≠ 0) (h₂ : q x ≠ 0) (h₃ : ecc (k x) (q x) (p x) ≠ 0) :
    AnalyticAt ℝ (fun x => axis (k x) (q x) (p x)) x := by
  have ha := analyticAt_ecc hk hq hp h₁ h₂
  unfold axis
  cd [ha] <;> simp [h₃]

theorem analyticAt_action (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x) (h : e x < 0) :
    AnalyticAt ℝ (fun x => action (k x) (e x)) x := by
  unfold action
  cd [hk, he] <;> est [h]

theorem analyticAt_freq (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x) (h₁ : k x ≠ 0)
    (h₂ : e x < 0) :
    AnalyticAt ℝ (fun x => freq (k x) (e x)) x := by
  unfold freq
  cd [hk, he]
  · est [h₂]
  · exact h₁

theorem analyticAt_period (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x) (h₁ : k x ≠ 0)
    (h₂ : e x < 0) :
    AnalyticAt ℝ (fun x => period (k x) (e x)) x := by
  unfold period
  refine analyticAt_const.div (analyticAt_freq hk he h₁ h₂) ?_
  unfold freq
  est [h₁, h₂]

end analytic

variable {k e : ℝ} {q p : V d} {x : V d × V d}

/-! ## Hamiltonian and invariants -/

theorem hasFDerivAt_energy (k : ℝ) (hx : x.1 ≠ 0) :
    HasFDerivAt (fun y => energy k y.1 y.2) (canon (V d) (vec k x)) x := by
  unfold energy
  cd
  · exact hx
  · exact norm_ne_zero_iff.mpr hx
  · intro y
    rw [canon_apply]
    unfold vec force
    vector [norm_ne_zero_iff.mpr hx]

theorem fderiv_energy_vec (k : ℝ) (hx : x.1 ≠ 0) :
    fderiv ℝ (fun y : V d × V d => energy k y.1 y.2) x (vec k x) = 0 := by
  rw [(hasFDerivAt_energy k hx).fderiv, canon_apply]
  vector

theorem fderiv_wedge_vec (k : ℝ) (x : V d × V d) :
    fderiv ℝ (fun y : V d × V d => wedge y.1 y.2) x (vec k x) = 0 := by
  unfold vec force
  fd
  vector [@wedge_swap d]

theorem fderiv_ecc_vec (k : ℝ) (hx : x.1 ≠ 0) :
    fderiv ℝ (fun y : V d × V d => ecc k y.1 y.2) x (vec k x) = 0 := by
  unfold ecc vec force
  fd
  · vector [norm_ne_zero_iff.mpr hx, real_inner_self_eq_norm_sq x.1,
      real_inner_self_eq_norm_sq x.2]
  · exact hx
  · exact norm_ne_zero_iff.mpr hx

theorem fderiv_ecc_p (k : ℝ) (hx : x.1 ≠ 0) (v : V d) :
    fderiv ℝ (fun y : V d × V d => ecc k y.1 y.2) x (0, v) =
      k⁻¹ • ((2 * ⟪x.2, v⟫) • x.1 - ⟪x.1, v⟫ • x.2 - ⟪x.1, x.2⟫ • v) := by
  unfold ecc
  fd
  · vector
  · exact hx
  · exact norm_ne_zero_iff.mpr hx

theorem norm_ecc_sq (hk : k ≠ 0) (hq : q ≠ 0) (p : V d) :
    ‖ecc k q p‖ ^ 2 = 1 + 2 * energy k q p * ‖wedge q p‖ ^ 2 / k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, norm_wedge_sq]
  unfold ecc energy
  vector [hk, norm_ne_zero_iff.mpr hq, real_inner_self_eq_norm_sq q,
    real_inner_self_eq_norm_sq p]

theorem inner_ecc (hk : k ≠ 0) (q p : V d) :
    ⟪ecc k q p, q⟫ = ‖wedge q p‖ ^ 2 / k - ‖q‖ := by
  rw [norm_wedge_sq]
  unfold ecc
  vector [hk, real_inner_self_eq_norm_sq q]

theorem norm_axis (he : ecc k q p ≠ 0) : ‖axis k q p‖ = 1 := by
  unfold axis
  rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)

/-! ## Bounds for negative-energy pairs -/

theorem ne_zero_of_energy_neg (he : energy k q p < 0) : q ≠ 0 := by
  rintro rfl
  simp [energy] at he
  est [he]

/-- Elliptic angular momentum is bounded by the action. -/
theorem norm_wedge_le_action (hk : 0 < k) (he : energy k q p < 0) :
    ‖wedge q p‖ ≤ action k (energy k q p) := by
  unfold action
  have ha := radicand_pos he
  rw [le_div_iff₀ (Real.sqrt_pos.2 ha), ← sq_le_sq₀ (by positivity) hk.le,
    mul_pow, Real.sq_sqrt ha.le]
  est [hk, norm_ecc_sq hk.ne' (ne_zero_of_energy_neg he) p]

theorem norm_q_le {c : ℝ} (hc : 0 < c) (he : energy k q p ≤ -c) :
    ‖q‖ ≤ k / c := by
  unfold energy at he
  est [hc, he]

theorem le_norm_q (hk : 0 < k) (he : energy k q p ≤ 0) :
    ‖wedge q p‖ ^ 2 / (2 * k) ≤ ‖q‖ := by
  unfold energy at he
  est [hk, he, norm_wedge_le q p]

theorem norm_p_le (hk : 0 < k) {b : ℝ} (hb : 0 < b) (hJ : b ≤ ‖wedge q p‖)
    (he : energy k q p ≤ 0) :
    ‖p‖ ≤ 2 * k / b := by
  unfold energy at he
  est [hk, hb, hJ, he, norm_wedge_le q p]

theorem isCompact_ellipses (d : ℕ) (hk : 0 < k) {b c : ℝ}
    (hc : 0 < c) (hb : 0 < b) :
    IsCompact {x : V d × V d | energy k x.1 x.2 ≤ -c ∧ b ≤ ‖wedge x.1 x.2‖} := by
  have h : IsClosed {x : V d × V d | b ≤ ‖wedge x.1 x.2‖} :=
    isClosed_le continuous_const
      ((wedge.continuous.comp continuous_fst).clm_apply continuous_snd).norm
  refine ((isCompact_closedBall 0 (k / c)).prod
    (isCompact_closedBall 0 (2 * k / b))).of_isClosed_subset ?_ ?_
  · conv => enter [1, 1, x]; rw [and_comm]
    refine h.isClosed_le ?_ continuousOn_const
    intro x hx
    refine (hasFDerivAt_energy k ?_).continuousAt.continuousWithinAt
    change b ≤ ‖wedge x.1 x.2‖ at hx
    intro h0
    simp [h0] at hx
    exact hb.not_ge hx
  · rintro x ⟨he, hJ⟩
    rw [mem_prod, Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_zero_right]
    exact ⟨norm_q_le hc he, norm_p_le hk hb hJ (he.trans (neg_nonpos.mpr hc.le))⟩

/-! ## Period -/

theorem action_pos (hk : 0 < k) (he : e < 0) : 0 < action k e :=
  div_pos hk (Real.sqrt_pos.2 (radicand_pos he))

theorem freq_pos (hk : 0 < k) (he : e < 0) : 0 < freq k e :=
  div_pos (pow_pos (Real.sqrt_pos.2 (radicand_pos he)) _) hk

theorem period_pos (hk : 0 < k) (he : e < 0) : 0 < period k e :=
  div_pos Real.two_pi_pos (freq_pos hk he)

theorem hasDerivAt_action (k : ℝ) (he : e < 0) :
    HasDerivAt (action k) (freq k e)⁻¹ e := by
  have ha := radicand_pos he
  unfold action freq
  cd
  · exact ha.ne'
  · exact (Real.sqrt_pos.2 ha).ne'
  · vector

theorem period_eq (k e : ℝ) : period k e = 2 * Real.pi * k / Real.sqrt (-2 * e) ^ 3 := by
  unfold period freq
  vector

private lemma invariant {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : VF E) (f : E → F)
    (hd : ∀ x ∈ X.dom, DifferentiableAt ℝ f x)
    (h : ∀ x ∈ X.dom, fderiv ℝ f x (X.vec x) = 0)
    {x : E} {t : ℝ} (ht : t ∈ X.times x) :
    f (X.flow t x) = f x := by
  have hd' (s) (hs : s ∈ X.times x) : HasDerivAt (fun r => f (X.flow r x)) 0 s := by
    have hm := X.flow_mem hs
    rw [← h _ hm]
    exact (hd _ hm).hasFDerivAt.comp_hasDerivAt s (X.hasDerivAt_flow hs)
  calc
    _ = f (X.flow 0 x) :=
      (X.isOpen_times x).is_const_of_deriv_eq_zero (X.ordConnected_times x).isPreconnected
        (fun s hs => (hd' s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hd' s hs).deriv) ht (X.zero_mem_times.2 (X.mem_dom ht))
    _ = _ := by rw [X.flow_zero]

private lemma cycle {α β : ℝ → ℝ} (hβ : ∀ t, HasDerivAt β (α t) t) (h0 : β 0 = 0)
    {c : ℝ} (hc : 0 < c) (hcα : ∀ t, c ≤ α t)
    {Q W : ℝ → V d}
    (hQ : ∀ t, HasDerivAt Q (-α t • W t) t)
    (hW : ∀ t, HasDerivAt W (α t • Q t) t) :
    ∃ t, β t = 2 * Real.pi ∧ Q t = Q 0 ∧ W t = W 0 := by
  have hd : Differentiable ℝ β := fun t => (hβ t).differentiableAt
  have hα (t) : c ≤ deriv β t := (hβ t).deriv.symm ▸ hcα t
  have hT := div_pos Real.two_pi_pos hc
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hT.le hd.continuous.continuousOn
    (show 2 * Real.pi ∈ Icc _ _ from ⟨by rw [h0]; exact Real.two_pi_pos.le,
     by est [mul_sub_le_image_sub_of_le_deriv hd hα hT.le, h0, hc]⟩)
  have h (s) : HasDerivAt (fun r =>
      (Real.cos (β r) • Q r + Real.sin (β r) • W r,
       Real.cos (β r) • W r - Real.sin (β r) • Q r)) 0 s := by
    cd [hβ s, hQ s, hW s]
    vector
  refine ⟨t, ht, ?_⟩
  simpa [ht, h0] using is_const_of_deriv_eq_zero
    (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

-- Global orbit, constant invariants. Rotate Q and W at the
-- eccentric anomaly rate α = a/‖q‖. For β use Kepler's equation.
private lemma returns {f : ℝ → V d × V d} (hk : 0 < k)
    (hf : ∀ t, HasDerivAt f (vec k (f t)) t)
    (he : e < 0) (hen : ∀ t, energy k (f t).1 (f t).2 = e)
    {E : V d} (hecc : ∀ t, ecc k (f t).1 (f t).2 = E) :
    f (period k e) = f 0 := by
  let a := Real.sqrt (-2 * e)
  have ha : 0 < a := Real.sqrt_pos.2 (radicand_pos he)
  have ha2 : a ^ 2 = -2 * e := Real.sq_sqrt (radicand_pos he).le
  have hne t := ne_zero_of_energy_neg ((hen t).trans_lt he)
  have hr t := norm_pos_iff.2 (hne t)
  unfold vec force at hf
  let D (t) := ⟪(f t).1, (f t).2⟫
  let α (t) := a / ‖(f t).1‖
  let β (t) := a / k * (D t - D 0 - 2 * e * t)
  have hβ (t) : HasDerivAt β (α t) t := by
    unfold β D α
    cd [hf t]
    unfold energy at hen
    vector [hen t, hk, hr t, real_inner_self_eq_norm_sq (f t).1,
      real_inner_self_eq_norm_sq (f t).2]
  have h0 : β 0 = 0 := by simp [β]
  have hc : 0 < a / (k / -e) := div_pos ha (div_pos hk (neg_pos.2 he))
  have hcα (t) : a / (k / -e) ≤ α t :=
    div_le_div_of_nonneg_left ha.le (hr t)
      (norm_q_le (neg_pos.2 he) (by rw [neg_neg]; exact (hen t).le))
  let Q (t) := (2 * e) • (f t).1 - k • E
  let W (t) := (a * ‖(f t).1‖) • (f t).2
  have hQ (t) : HasDerivAt Q (-α t • W t) t := by
    unfold α Q W
    cd [hf t]
    vector [ha2, hr t]
  have hW (t) : HasDerivAt W (α t • Q t) t := by
    unfold α Q W
    cd [hf t]
    · exact hne t
    · unfold energy at hen
      unfold ecc at hecc
      vector [hen t, hk, hr t, hecc t]
  obtain ⟨t, ht, hq, hw⟩ := cycle hβ h0 hc hcα hQ hW
  unfold Q at hq
  unfold W at hw
  have eq : (f t).1 = (f 0).1 := by vector [hq, he]
  rw [eq] at hw
  have ef : f t = f 0 := Prod.ext eq (by vector [hw, ha, hr 0])
  suffices period k e = t by rwa [this]
  unfold β D at ht
  rw [ef] at ht
  rw [period_eq]
  change 2 * Real.pi * k / a ^ 3 = t
  vector [ht, ha2, ha, hk]

/-- Global periodic elliptic orbits (ordinary). -/
theorem exists_periodic (hk : 0 < k) (hJ : wedge q p ≠ 0) (he : energy k q p < 0) :
    ∃ f : ℝ → V d × V d, f 0 = (q, p) ∧
      Function.Periodic f (period k (energy k q p)) ∧
      ∀ t, (f t).1 ≠ 0 ∧ HasDerivAt f (vec k (f t)) t := by
  let X : VF (V d × V d) := {
    dom := {x | x.1 ≠ 0}
    vec := vec k
    isOpen := isOpen_ne_fun continuous_fst continuous_const
    contDiff := fun _ hx => (analyticAt_vec analyticAt_const analyticAt_id
      hx).contDiffAt.contDiffWithinAt }
  let f (t) := X.flow t (q, p)
  have en {t} (ht : t ∈ X.times (q, p)) : energy k (f t).1 (f t).2 = energy k q p :=
    invariant X (fun x => energy k x.1 x.2)
      (fun _ hx => (hasFDerivAt_energy k hx).differentiableAt)
      (fun _ hx => fderiv_energy_vec k hx) ht
  -- Global by the compactness criterion, using the two first integrals.
  have hm (t) : t ∈ X.times (q, p) := by
    have hK := isCompact_ellipses d hk (neg_pos.2 he) (norm_pos_iff.2 hJ)
    rw [neg_neg] at hK
    refine X.mem_times_of_compact (ne_zero_of_energy_neg he) hK
      (fun _ hx => ne_zero_of_energy_neg (hx.1.trans_lt he)) ?_
    intro s _ hs
    have ang := invariant X (fun x => wedge x.1 x.2)
      (fun _ _ => by cd) (fun x _ => fderiv_wedge_vec k x) hs
    exact ⟨(en hs).le, (congrArg norm ang).ge⟩
  have ecc' (t) : ecc k (f t).1 (f t).2 = ecc k q p :=
    invariant X (fun x => ecc k x.1 x.2)
      (fun _ hx => (analyticAt_ecc analyticAt_const (by cd) (by cd)
        hk.ne' hx).differentiableAt)
      (fun _ hx => fderiv_ecc_vec k hx) (hm t)
  have hf0 : f 0 = (q, p) := X.flow_zero _
  have hf (t) : HasDerivAt f (vec k (f t)) t := X.hasDerivAt_flow (hm t)
  have hret := (returns hk hf he (fun t => en (hm t)) ecc').trans hf0
  exact ⟨f, hf0,
    fun t => (X.flow_add (hm _) (hm _)).trans (congrArg (X.flow t) hret),
    fun t => ⟨X.flow_mem (hm t), hf t⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.Kepler
