module

public import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Stumpff
public import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Compactification
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Kepler

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {d : ℕ}

variable {k e s : ℝ} {g l : V d}

/-! ## Distance -/

theorem gamma_nonneg (k e : ℝ) (l : V d) : 0 ≤ gamma k e l :=
  Real.sqrt_nonneg _

theorem gamma_sq (hg : 0 < gamma k e l) :
    gamma k e l ^ 2 = 1 + 2 * e * ‖l‖ ^ 2 / k ^ 2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp hg).le

private theorem peri_denom_pos (hk : 0 < k) (e : ℝ) (l : V d) :
    0 < k * (1 + gamma k e l) :=
  mul_pos hk (by est [gamma_nonneg k e l])

theorem peri_nonneg (hk : 0 < k) (e : ℝ) (l : V d) : 0 ≤ peri k e l :=
  div_nonneg (sq_nonneg _) (peri_denom_pos hk e l).le

theorem peri_pos_iff (hk : 0 < k) : 0 < peri k e l ↔ l ≠ 0 := by
  rw [peri, div_pos_iff_of_pos_right (peri_denom_pos hk e l), sq_pos_iff, norm_ne_zero_iff]

theorem mul_peri (hk : 0 < k) (hg : 0 < gamma k e l) :
    2 * e * peri k e l = k * (gamma k e l - 1) := by
  unfold peri
  vector [gamma_sq hg, hk, peri_denom_pos hk e l]

theorem rad_zero (k e : ℝ) (l : V d) : rad k e l 0 = peri k e l := by
  simp [rad, C_zero]

theorem peri_le_rad (hk : 0 < k) (e : ℝ) (l : V d) (s : ℝ) :
    peri k e l ≤ rad k e l s := by
  unfold rad
  est [hk, gamma_nonneg k e l, C2_nonneg e s]

theorem rad_nonneg (hk : 0 < k) (e : ℝ) (l : V d) (s : ℝ) :
    0 ≤ rad k e l s :=
  (peri_nonneg hk e l).trans (peri_le_rad hk e l s)

private theorem mul_rad (hk : 0 < k) (hg : 0 < gamma k e l) (s : ℝ) :
    2 * e * rad k e l s + k = k * gamma k e l * C 0 e s := by
  rw [rad, C0_eq]
  vector [mul_peri hk hg]

theorem rad_le_apo (hk : 0 < k) (hg : 0 < gamma k e l) (he : e < 0) (s : ℝ) :
    rad k e l s ≤ apo k e l := by
  have hC : -1 ≤ C 0 e s := by rw [C0_of_neg he]; exact Real.neg_one_le_cos _
  rw [apo, le_div_iff₀ (by est [he])]
  est [hk, hg, hC, mul_rad hk hg s]

theorem drad_zero (k e : ℝ) (l : V d) : drad k e l 0 = 0 := by
  simp [drad, C_zero]

theorem hasDerivAt_rad (k e : ℝ) (l : V d) (s : ℝ) :
    HasDerivAt (rad k e l) (drad k e l s) s := by
  exact ((hasDerivAt_C 1 e s).const_mul _).const_add _

theorem hasDerivAt_drad (hk : 0 < k) (hg : 0 < gamma k e l) (s : ℝ) :
    HasDerivAt (drad k e l) (2 * e * rad k e l s + k) s := by
  rw [mul_rad hk hg]
  exact (hasDerivAt_C 0 e s).const_mul _

-- Positivity of the denominator in the Moser parametrization.
theorem point_denom_pos (hk : 0 < k) (hg : 0 < gamma k e l) (s : ℝ) :
    0 < k + (e + 1 / 2) * rad k e l s := by
  rcases le_or_gt 0 e with he | he
  · est [he, hk, rad_nonneg hk e l s]
  · have h1 : gamma k e l ≤ 1 := by est [gamma_sq hg, he, hk]
    have h := rad_le_apo hk hg he s
    rw [apo, le_div_iff₀ (by est [he])] at h
    est [hk, he, h1, h, rad_nonneg hk e l s]

/-! ## Analyticity -/

section analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {k e s : E → ℝ} {g l : E → V d}

theorem analyticAt_gamma (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x)
    (hl : AnalyticAt ℝ l x) (h₁ : 0 < k x) (h₂ : 0 < gamma (k x) (e x) (l x)) :
    AnalyticAt ℝ (fun x => gamma (k x) (e x) (l x)) x := by
  unfold gamma
  cd [hk, he, hl]
  · positivity
  · exact (Real.sqrt_pos.mp h₂).ne'

theorem analyticAt_peri (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x)
    (hl : AnalyticAt ℝ l x) (h₁ : 0 < k x) (h₂ : 0 < gamma (k x) (e x) (l x)) :
    AnalyticAt ℝ (fun x => peri (k x) (e x) (l x)) x := by
  unfold peri
  cd [hk, hl, analyticAt_gamma hk he hl h₁ h₂]
  exact (peri_denom_pos h₁ _ _).ne'

theorem analyticAt_apo (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x) (hl : AnalyticAt ℝ l x)
    (h₁ : 0 < k x) (h₂ : 0 < gamma (k x) (e x) (l x)) (h₃ : e x < 0) :
    AnalyticAt ℝ (fun x => apo (k x) (e x) (l x)) x := by
  unfold apo
  cd [hk, he, analyticAt_gamma hk he hl h₁ h₂]
  est [h₃]

theorem analyticAt_pos (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x) (hg : AnalyticAt ℝ g x)
    (hl : AnalyticAt ℝ l x) (hs : AnalyticAt ℝ s x) (h₁ : 0 < k x)
    (h₂ : 0 < gamma (k x) (e x) (l x)) :
    AnalyticAt ℝ (fun x => pos (k x) (e x) (g x) (l x) (s x)) x := by
  unfold pos
  cd [hk, hg, hl, analyticAt_peri hk he hl h₁ h₂, fun i => analyticAt_C i he hs]

theorem analyticAt_rad (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x) (hl : AnalyticAt ℝ l x)
    (hs : AnalyticAt ℝ s x) (h₁ : 0 < k x) (h₂ : 0 < gamma (k x) (e x) (l x)) :
    AnalyticAt ℝ (fun x => rad (k x) (e x) (l x) (s x)) x := by
  unfold rad
  cd [hk, analyticAt_peri hk he hl h₁ h₂, analyticAt_gamma hk he hl h₁ h₂, analyticAt_C 2 he hs]

theorem analyticAt_time (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x)
    (hl : AnalyticAt ℝ l x) (hs : AnalyticAt ℝ s x) (h₁ : 0 < k x)
    (h₂ : 0 < gamma (k x) (e x) (l x)) :
    AnalyticAt ℝ (fun x => time (k x) (e x) (l x) (s x)) x := by
  unfold time
  cd [hk, hs, analyticAt_peri hk he hl h₁ h₂, analyticAt_gamma hk he hl h₁ h₂,
    analyticAt_C 3 he hs]

theorem analyticAt_dpos (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x)
    (hg : AnalyticAt ℝ g x) (hl : AnalyticAt ℝ l x) (hs : AnalyticAt ℝ s x) :
    AnalyticAt ℝ (fun x => dpos (k x) (e x) (g x) (l x) (s x)) x := by
  unfold dpos
  cd [hk, hg, hl, fun i => analyticAt_C i he hs]

theorem analyticAt_drad (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x)
    (hl : AnalyticAt ℝ l x) (hs : AnalyticAt ℝ s x) (h₁ : 0 < k x)
    (h₂ : 0 < gamma (k x) (e x) (l x)) :
    AnalyticAt ℝ (fun x => drad (k x) (e x) (l x) (s x)) x := by
  unfold drad
  cd [hk, analyticAt_gamma hk he hl h₁ h₂, analyticAt_C 1 he hs]

theorem analyticAt_vel (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x) (hg : AnalyticAt ℝ g x)
    (hl : AnalyticAt ℝ l x) (hs : AnalyticAt ℝ s x) (h₁ : 0 < k x)
    (h₂ : 0 < gamma (k x) (e x) (l x)) (h₃ : 0 < rad (k x) (e x) (l x) (s x)) :
    AnalyticAt ℝ (fun x => vel (k x) (e x) (g x) (l x) (s x)) x := by
  unfold vel
  cd [analyticAt_rad hk he hl hs h₁ h₂, analyticAt_dpos hk he hg hl hs]
  exact h₃.ne'

theorem analyticAt_point (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x)
    (hg : AnalyticAt ℝ g x) (hl : AnalyticAt ℝ l x) (hs : AnalyticAt ℝ s x) (h₁ : 0 < k x)
    (h₂ : 0 < gamma (k x) (e x) (l x)) :
    AnalyticAt ℝ (fun x => point (k x) (e x) (g x) (l x) (s x)) x := by
  unfold point
  cd [hk, he, hg, analyticAt_rad hk he hl hs h₁ h₂, analyticAt_dpos hk he hg hl hs,
    analyticAt_drad hk he hl hs h₁ h₂, analyticAt_pos hk he hg hl hs h₁ h₂,
    analyticAt_gamma hk he hl h₁ h₂]
  exact (point_denom_pos h₁ h₂ _).ne'

end analytic

theorem eventually_rad_pos (hk : 0 < k) (hg : 0 < gamma k e l) (s : ℝ) :
    ∀ᶠ s' in 𝓝[≠] s, 0 < rad k e l s' := by
  rcases (rad_nonneg hk e l s).eq_or_lt with h | h
  · have hd := hasDerivAt_drad hk hg s
    rw [← h, mul_zero, zero_add] at hd
    filter_upwards [hd.eventually_ne (c := 0) hk.ne'] with t ht
    refine (rad_nonneg hk e l t).lt_of_ne fun he => ht ?_
    have hm : IsLocalMin (rad k e l) t :=
      Eventually.of_forall fun u => he ▸ rad_nonneg hk e l u
    exact hm.hasDerivAt_eq_zero (hasDerivAt_rad k e l t)
  · exact nhdsWithin_le_nhds ((hasDerivAt_rad k e l s).continuousAt (lt_mem_nhds h))

/-! ## Time and period -/

theorem time_zero (k e : ℝ) (l : V d) : time k e l 0 = 0 := by
  simp [time, C_zero]

theorem hasDerivAt_time (k e : ℝ) (l : V d) (s : ℝ) :
    HasDerivAt (time k e l) (rad k e l s) s := by
  unfold time rad
  cd [hasDerivAt_C 2 e s]
  vector

theorem strictMono_time (hk : 0 < k) (hg : 0 < gamma k e l) :
    StrictMono (time k e l) := by
  have hm := monotone_of_deriv_nonneg
    (fun s => (hasDerivAt_time k e l s).differentiableAt)
    (fun s => (hasDerivAt_time k e l s).deriv.symm ▸ rad_nonneg hk e l s)
  intro a b hab
  obtain ⟨s, hs, hs'⟩ :=
    (((eventually_rad_pos hk hg a).filter_mono (nhdsGT_le_nhdsNE a)).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT hab))).exists
  by_contra! h
  have hmin : IsLocalMin (time k e l) s := by
    filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with t ht
    exact (hm hs'.2.le).trans (h.trans (hm ht.1.le))
  exact hs.ne' (hmin.hasDerivAt_eq_zero (hasDerivAt_time k e l s))

theorem mul_time (hk : 0 < k) (hg : 0 < gamma k e l) (s : ℝ) :
    2 * e * time k e l s = drad k e l s - k * s := by
  unfold time drad
  vector [mul_peri hk hg, C1_eq e s]

private theorem periodic_C (he : e < 0) (s : ℝ) :
    let t := s + 2 * Real.pi / Real.sqrt (-2 * e)
    C 0 e t = C 0 e s ∧ C 1 e t = C 1 e s ∧ C 2 e t = C 2 e s := by
  intro t
  have ht : Real.sqrt (-2 * e) * t = Real.sqrt (-2 * e) * s + 2 * Real.pi := by
    unfold t
    vector [show 0 < Real.sqrt (-2 * e) by est [he]]
  have h0 : C 0 e t = C 0 e s := by
    rw [C0_of_neg he, C0_of_neg he, ht, Real.cos_add_two_pi]
  refine ⟨h0, ?_, ?_⟩
  · rw [C1_of_neg he, C1_of_neg he, ht, Real.sin_add_two_pi]
  · vector [he, C0_eq e s, C0_eq e t, h0]

theorem time_period (hk : 0 < k) (hg : 0 < gamma k e l) (he : e < 0) (s : ℝ) :
    time k e l (s + 2 * Real.pi / Real.sqrt (-2 * e)) = time k e l s + period k e := by
  have ht := mul_time hk hg (s + 2 * Real.pi / Real.sqrt (-2 * e))
  have hs := mul_time hk hg s
  unfold drad at ht hs
  rw [(periodic_C he s).2.1] at ht
  unfold period freq
  vector [hs, ht, he, Real.sq_sqrt (show 0 ≤ -2 * e by est [he])]

theorem periodic_point (k : ℝ) (he : e < 0) (g l : V d) :
    Function.Periodic (point k e g l) (2 * Real.pi / Real.sqrt (-2 * e)) := by
  intro s
  obtain ⟨h0, h1, h2⟩ := periodic_C he s
  simp only [point, rad, dpos, drad, pos, h0, h1, h2]

/-! ## Motion and invariants -/

theorem pos_zero (k e : ℝ) (g l : V d) :
    pos k e g l 0 = (-peri k e l) • g := by
  simp [pos, C_zero]

theorem dpos_zero (k e : ℝ) (g l : V d) :
    dpos k e g l 0 = -l := by
  simp [dpos, C_zero]

theorem hasDerivAt_pos (k e : ℝ) (g l : V d) (s : ℝ) :
    HasDerivAt (pos k e g l) (dpos k e g l s) s := by
  unfold pos dpos
  cd [hasDerivAt_C 0 e s, hasDerivAt_C 1 e s]
  vector

theorem hasDerivAt_dpos (hk : 0 < k) (g : V d) (hg : 0 < gamma k e l) (s : ℝ) :
    HasDerivAt (dpos k e g l)
      ((2 * e) • pos k e g l s + (k * gamma k e l) • g) s := by
  unfold dpos pos
  cd [hasDerivAt_C 0 e s, hasDerivAt_C0 e s]
  vector [C0_eq e s, mul_peri hk hg]

namespace Elem

variable (h : Elem k e g l)
include h

private theorem unit_inner : ⟪g, g⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.unit, one_pow]

private theorem inner_l : ⟪l, l⟫ = peri k e l * (k * (1 + gamma k e l)) := by
  rw [peri, div_mul_cancel₀ _ (peri_denom_pos h.k_pos e l).ne', real_inner_self_eq_norm_sq]

private theorem peri_relation : 2 * e * peri k e l = k * (gamma k e l - 1) :=
  mul_peri h.k_pos h.gamma_pos

private theorem denom (s : ℝ) : 0 < k + (e + 1 / 2) * rad k e l s :=
  point_denom_pos h.k_pos h.gamma_pos s

private theorem inner_dpos (s : ℝ) :
    ⟪dpos k e g l s, dpos k e g l s⟫ = 2 * rad k e l s * (k + e * rad k e l s) := by
  unfold dpos rad
  vector [h.orth, h.unit_inner, h.inner_l, h.peri_relation, C1_sq e s, C0_eq e s]

theorem norm_dpos_sq (s : ℝ) :
    ‖dpos k e g l s‖ ^ 2 = 2 * rad k e l s * (k + e * rad k e l s) := by
  rw [← real_inner_self_eq_norm_sq, h.inner_dpos]

theorem L_point (s : ℝ) :
    (point k e g l s).L = k + (e + 1 / 2) * rad k e l s := by
  refine Point.L_eq (h.denom s).le ?_
  dsimp only [point, pos, drad, rad]
  vector [h.orth, h.unit_inner, h.inner_l, h.peri_relation, C1_sq e s]

theorem valid_point (s : ℝ) : (point k e g l s).Valid := by
  constructor
  · rw [← real_inner_self_eq_norm_sq]
    dsimp only [point]
    vector [h.denom s, h.inner_dpos s]
  · dsimp only [point]
    have ho :
        ⟪dpos k e g l s, (e - 1 / 2) • pos k e g l s + (k * gamma k e l) • g⟫ =
        (k + (e - 1 / 2) * rad k e l s) * drad k e l s := by
      unfold dpos pos rad drad
      vector [h.orth, h.unit_inner, h.inner_l, h.peri_relation, C1_sq e s, C0_eq e s]
    vector [ho, h.denom s]
  · rw [h.L_point]
    exact h.denom s

theorem radius_point (s : ℝ) : (point k e g l s).radius = rad k e l s := by
  rw [Point.radius, h.L_point]
  dsimp only [point]
  vector [h.denom s]

theorem K_point (s : ℝ) : (point k e g l s).K k e = 0 := by
  rw [Point.K, h.radius_point, h.L_point]
  vector

private theorem lenz (s : ℝ) :
    drad k e l s • dpos k e g l s = (k + 2 * e * rad k e l s) • pos k e g l s +
      (k * gamma k e l * rad k e l s) • g := by
  unfold drad dpos rad pos
  vector [h.peri_relation, C1_sq e s, C0_eq e s]

theorem q_point (s : ℝ) : (point k e g l s).q = pos k e g l s := by
  dsimp only [Point.q, point]
  vector [h.denom s, h.lenz s]

theorem p_point (s : ℝ) : (point k e g l s).p = vel k e g l s := by
  dsimp only [Point.p, point, vel]
  rw [sub_sub_cancel, inv_div]
  vector [h.denom s]

theorem norm_pos (s : ℝ) : ‖pos k e g l s‖ = rad k e l s := by
  rw [← h.q_point, (h.valid_point s).norm_q, h.radius_point]

theorem wedge_pos_vel (s : ℝ) :
    wedge (pos k e g l s) (vel k e g l s) = wedge g l := by
  rw [← h.q_point, ← h.p_point, (h.valid_point s).wedge_q_p]
  dsimp only [Point.J, point]
  rw [map_smul, smul_apply]
  refine inv_smul_eq_iff₀ (h.denom s).ne' |>.2 ?_
  unfold dpos pos rad
  vector [@wedge_swap d, h.peri_relation, C1_sq e s, C0_eq e s]

theorem inner_pos_vel (s : ℝ) :
    ⟪pos k e g l s, vel k e g l s⟫ = drad k e l s := by
  rw [← h.q_point, ← h.p_point, (h.valid_point s).inner_q_p]
  simp [point, Point.D]

theorem energy_pos_vel (hr : 0 < rad k e l s) :
    energy k (pos k e g l s) (vel k e g l s) = e := by
  have hp : 0 < (point k e g l s).radius := by rwa [h.radius_point]
  have hK := h.K_point s
  rw [(h.valid_point s).K_eq hp, h.q_point, h.p_point] at hK
  exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero hp.ne' hK)

theorem ecc_pos_vel (hr : 0 < rad k e l s) :
    ecc k (pos k e g l s) (vel k e g l s) = (-gamma k e l) • g := by
  have hp : 0 < (point k e g l s).radius := by rwa [h.radius_point]
  rw [← h.q_point, ← h.p_point, (h.valid_point s).ecc_eq hp (h.K_point s), h.q_point]
  dsimp only [point]
  vector [h.k_pos]

theorem smul_vel (s : ℝ) :
    rad k e l s • vel k e g l s = dpos k e g l s := by
  by_cases hr : rad k e l s = 0
  · have hd := h.norm_dpos_sq s
    simp [hr] at hd
    rw [hr, zero_smul, hd]
  · exact smul_inv_smul₀ hr _

theorem hasDerivAt_vel (hr : 0 < rad k e l s) :
    HasDerivAt (vel k e g l) (rad k e l s • force k (pos k e g l s)) s := by
  rw [force, h.norm_pos]
  unfold vel
  cd [hasDerivAt_rad k e l s, hasDerivAt_dpos h.k_pos g h.gamma_pos s]
  · exact hr.ne'
  · vector [hr, h.lenz s]

end Elem

/-! ## Scaling -/

theorem gamma_scale (k e : ℝ) (l : V d) (a : ℝ) :
    gamma k e (a • l) = gamma k (a ^ 2 * e) l := by
  unfold gamma
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  vector

theorem peri_scale (k e : ℝ) (l : V d) (a : ℝ) :
    peri k e (a • l) = a ^ 2 * peri k (a ^ 2 * e) l := by
  unfold peri
  rw [gamma_scale, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  vector

theorem pos_scale (k e : ℝ) (g l : V d) (a s : ℝ) :
    pos k e g (a • l) (a * s) = a ^ 2 • pos k (a ^ 2 * e) g l s := by
  rw [pos, pos, peri_scale, C_scale, C_scale]
  vector

theorem rad_scale (k e : ℝ) (l : V d) (a s : ℝ) :
    rad k e (a • l) (a * s) = a ^ 2 * rad k (a ^ 2 * e) l s := by
  rw [rad, rad, peri_scale, gamma_scale, C_scale]
  vector

theorem time_scale (k e : ℝ) (l : V d) (a s : ℝ) :
    time k e (a • l) (a * s) = a ^ 3 * time k (a ^ 2 * e) l s := by
  rw [time, time, peri_scale, gamma_scale, C_scale]
  vector

theorem dpos_scale (k e : ℝ) (g l : V d) (a s : ℝ) :
    dpos k e g (a • l) (a * s) = a • dpos k (a ^ 2 * e) g l s := by
  rw [dpos, dpos, C_scale, C_scale]
  vector

theorem drad_scale (k e : ℝ) (l : V d) (a s : ℝ) :
    drad k e (a • l) (a * s) = a * drad k (a ^ 2 * e) l s := by
  rw [drad, drad, gamma_scale, C_scale]
  vector

theorem vel_scale (k e : ℝ) (g l : V d) (a s : ℝ) :
    vel k e g (a • l) (a * s) = a⁻¹ • vel k (a ^ 2 * e) g l s := by
  rw [vel, vel, rad_scale, dpos_scale]
  vector

end OAI.MathematicalPhysics.NewtonianGravity.Kepler
