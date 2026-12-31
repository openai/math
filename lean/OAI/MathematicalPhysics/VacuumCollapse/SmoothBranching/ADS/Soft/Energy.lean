module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.EnergyFlux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Semigroup

/-!
# Weighted evolution: energy argument

Sections: Low, High, Solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Energy

set_option autoImplicit false

-- Carry common hypotheses through this internal argument

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped RM.Wprice

/-!
## Low: Low coordinates of the driven wave

Measure using the corrected boundary form against approximate Jacobi
columns (`choir`). This avoids differentiating the low-frequency
projector applied to the solution. The coordinates track low modes
on the heart and evolve approximately by the secular equation.
-/

section
open Ultra RM Micro Years Wave.WStable Action MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped Years.TimePrice Bay Action.KitPrice

open scoped Bank

private theorem form_smul_left [Request] [Design] [Moment] [KitPt]
    (c : ℂ) (x y : Wave) (t : ℝ) :
    form t (c • x) y = conj c * form t x y := by
  have he : leak (c • x) y = conj c • leak x y := by
    funext
    simp only [leak, clink, map_smul, Pi.smul_apply, pair_smul_left, smul_eq_mul, mul_sub]
  rw [form_apply, form_apply, flux, flux, he, map_smul, smul_eq_mul]
  rw [clink, map_smul, Pi.smul_apply, pair_smul_left, mul_add]
  rfl

variable [Request] [Design]

/-- Sharp low projection for the energy argument. -/
def shelf [Moment] := mid ^ (0.2 : ℝ)

def β [Moment] : Tune.Op := Tune.cut shelf

variable [Scene] [Sparse] [Pace] [Timing] [Kit] [Dial] [Rack] [Angel]
variable [Span] [GoodSpan] [Trial]

section
variable [UIdx]

/-- Low coefficients. The `-J` recovers ordinary amplitudes. -/
def amp (t : ℝ) : Tune :=
  -Tune.J (WithLp.toLp 2 fun i => form t (angel i) q)

/-- Low coefficients in retained range. -/
def bass (t : ℝ) := β (amp t)

theorem amp_test (y : Tune) (t : ℝ) :
    ⟪y, Tune.J (amp t)⟫_ℂ = form t (choir y) q := by
  rw [amp, map_neg, Tune.J_J, neg_neg, PiLp.inner_apply, choir, player_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [RCLike.inner_apply, form_smul_left, mul_comm]

theorem bass_low (t : ℝ) : β (bass t) = bass t := by
  unfold bass β
  rw [Tune.cut_cut, min_self]

theorem bass_test (y : Tune) (t : ℝ) :
    ⟪y, Tune.J (bass t)⟫_ℂ = form t (choir (β y)) q := by
  rw [bass, β, Tune.J_cut, ← Tune.cut_inner, amp_test]

end

variable [Plays] [JointAPI] [BaseAPI] [TimeAPI] [PaneAPI] [GalaxyAPI] [BrightSky] [RoughAPI]
variable [Stage] [KitCost] [KitBasic] [Harness.Path] [GraphAPI] [Front.EnergyAPI] [KitCross]
variable [AngelOK] [ModeAPI] [RackOK] {t s : Hy ℝ}

theorem cone_q : Ev (InCone 0.8 q) :=
  drives.score.musical.mono fun h => h.cone.mono (by norm_num)

theorem cone_song (y : HTune) : Ev (InCone 0.8 (choir y)) :=
  cone_choir.mono fun h => (h y).mono (by norm_num)

private theorem d_test : Ev (∀ (y : Tune) t,
    HasDerivAt (fun s => ⟪y, Tune.J (bass s)⟫_ℂ)
      (clink (choir (β y)) (opPi q) t - clink (opPi (choir (β y))) q t) t) := by
  simp only [bass_test]
  exact ev_forall'.mpr fun y => form_deriv (full_choir (β y)) drives.score.full (cone_song _) cone_q

theorem bass_diff : Ev (Differentiable ℝ bass) := by
  filter_upwards [d_test] with _ h
  have d (i : Cal) : Differentiable ℝ (fun t => bass t i) := by
    simp only [← Tune.inner_one_left]
    have h := h (Tune.J (Tune.one i))
    simp only [Tune.J_inner, Tune.J_J, inner_neg_right, neg_neg] at h
    exact fun t => (h t).differentiableAt
  rw [show bass = fun t => ∑ i, bass t i • Tune.one i from funext fun t => (Tune.sum_one _).symm]
  exact Differentiable.fun_sum fun i _ => (d i).smul (differentiable_const _)

theorem bass_deriv : Ev (∀ (y : Tune) t, ⟪y, Tune.J (deriv bass t)⟫_ℂ =
      clink (choir (β y)) (opPi q) t - clink (opPi (choir (β y))) q t) := by
  filter_upwards [d_test, bass_diff] with _ h hd
  intro y t
  let p := ((innerSL ℂ y).comp Tune.J).restrictScalars ℝ
  exact (p.hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt).unique (h y t)

theorem bass_deriv_low : Ev (∀ t, β (deriv bass t) = deriv bass t) := by
  filter_upwards [bass_diff] with _ hd
  intro t
  have h : HasDerivAt (fun s => β (bass s)) (β (deriv bass t)) t :=
    (β.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt
  simpa only [bass_low] using h.deriv.symm

theorem pair_audible [UIdx] (t : ℝ) (x : Wave) (y : Tune) :
    pair (mixAt t y) (atTime x t) = ⟪y, audible t x⟫_ℂ :=
  pair_mixAt ..

theorem audible_J [UIdx] (t : ℝ) (x : Wave) :
    audible t (cJ x) = Tune.J (audible t x) :=
  audible_csp t (fun s _ => Complex.I * s.val) x

theorem audible_q (t : Hy ℝ) : Ev (‖audible t q‖ ≤ Z t) := by
  filter_upwards [temp_q.fits, q_bill t] with _ h b
  exact (norm_audible_le h t).trans b.wnorm_le

theorem Z_near (h : Ev (|s - t| ≤ halo)) : Ev (Z s ≤ 2 * Z t) :=
  Z_drift ((show Ev (|t-s| ≤ d ^ (-4 : ℝ)) from by
    price [h, show Ev (|t-s| = |s-t|) from .of_forall (abs_sub_comm ..)]).mono
    fun h => (arc_le ..).trans h)

theorem collar_q (t : Hy ℝ) : Collar anchor t q (8 * Z t) := by
  refine ⟨by price [], ?_, ?_⟩
  · have h : OBall coarse (full 1) q 1 := by
      obtain ⟨c, h, g⟩ := drives.score.bound
      exact ⟨c, h.mono fun h => h.wmono (full.mono (by norm_num)), g⟩
    wprice [h, Z_floor t]
  · rintro s (ha | ht)
    · wprice [q_bill s, Z_near ha, Z_anchor t]
    · wprice [q_bill s, Z_near ht]

theorem collar_choir (t : Hy ℝ) {y : HTune} {A : Hy ℝ}
    (hp : Ev (0 < A)) (hy : Ev (‖y‖ ≤ A)) :
    Collar anchor t (choir y) (2*A) := by
  have h : OBall coarse (full 1) (choir y) ‖y‖ := by
    obtain ⟨c, h, g⟩ := price_choir y
    exact ⟨c, h.mono fun h => h.wmono (full.mono (by norm_num)), g⟩
  refine .of_all (by price [hp]) (by wprice [h, hy]) fun s => ?_
  wprice [bound_choir.mono fun h => h y s, hy]

theorem dual_listen {x : HTune} {A : Hy ℝ}
    (h : ∀ y : HTune, Ev (‖y‖ ≤ 1) → Ev (‖⟪y, Tune.J x⟫_ℂ‖ ≤ A)) :
    Ev (‖x‖ ≤ A) := by
  have he : Ev (∃ y, ‖y‖ ≤ 1 ∧ ‖⟪y, Tune.J x⟫_ℂ‖ = ‖Tune.J x‖) :=
    .of_forall (exists_listen_test _)
  obtain ⟨y, hy⟩ := ev_exists'.mp he
  filter_upwards [hy, h y (hy.mono fun h => h.1)] with _ hy h
  rwa [← Tune.norm_J, ← hy.2]

theorem track (ht : Ev (t ∈ heart')) :
    Ev (‖amp t - audible t q‖ ≤ M ^ (0.39 : ℝ) * Z t) := by
  refine dual_listen fun y hy => ?_
  have hc := collar_choir t (by price []) hy
  have hq := collar_q t
  have f := edge hc hq ht
  simp only [map_sub, inner_sub_right, amp_test, form_apply, ← audible_J, ← pair_audible,
    clink, add_sub_right_comm, ← pair_sub_left]
  wprice [close_one_choir.mono fun h => h y t, hq.J.slice, f, hy]

theorem amp_norm (ht : Ev (t ∈ heart')) : Ev (‖amp t‖ ≤ 2 * Z t) := by
  have e : Ev (‖amp t‖ ≤ ‖amp t - audible t q‖ + ‖audible t q‖) :=
    .of_forall (norm_le_norm_sub_add ..)
  have hs : Ev (‖amp t - audible t q‖ ≤ Z t) := by price [track ht]
  filter_upwards [hs, audible_q t, e] with _ hs hg e
  exact (e.trans (add_le_add hs hg)).trans (two_mul _).ge

theorem bass_norm (ht : Ev (t ∈ heart')) : Ev (‖bass t‖ ≤ 2 * Z t) :=
  (amp_norm ht).mono fun h => (Tune.norm_cut_le ..).trans h

theorem bass_anchor : Ev (‖bass anchor‖ ≤ M ^ (0.38 : ℝ) * Z anchor) := by
  have e : Ev (‖bass anchor‖ ≤ ‖amp anchor - audible anchor q‖ +
      wnorm 1 (atTime q anchor)) :=
    temp_q.fits.mono fun h => (Tune.norm_cut_le ..).trans
      ((norm_le_norm_sub_add ..).trans (add_le_add le_rfl (norm_audible_le h anchor)))
  price [e, q_anchor, track (heart_ext anchor_mem)]

/-! ### Low evolution -/

theorem beta_op : Ev (‖β‖ ≤ 1) :=
  .of_forall (β.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact Tune.norm_cut_le _ x)

theorem J_op : Ev (‖Tune.J‖ ≤ 1) :=
  .of_forall (Tune.J.opNorm_le_bound zero_le_one fun x => by rw [one_mul, Tune.norm_J])

theorem inner_price (x y : HTune) : Ev (‖⟪x, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖) :=
  .of_forall (norm_inner_le_norm ..)

theorem B_norm (ht : Ev (t ∈ heart')) : Ev (‖spool.B t‖ ≤ M ^ (0.99 : ℝ)) :=
  (fits ht).mono fun h => h.norm_B

theorem image_low {y : HTune} (hy : Ev (β y = y)) (ht : Ev (t ∈ heart')) :
    Ev (Ball 1 (atTime (opPi (choir y)) t - mixAt t (spool.B t y))
      (M ^ (1.19 : ℝ) * ‖y‖)) := by
  have hm : Ev (shelf ≤ mid / 2) := by unfold shelf; price []
  filter_upwards [hy, heart_size ht, image_choir, hm] with _ hy ht h hm
  refine h y t ?_ ht
  rw [← hy, β, Tune.cut_cut, min_eq_right hm]

def thrust [UIdx] (t : ℝ) : Tune := spool.rhs t (amp t)

def shove [UIdx] (t : ℝ) : Tune := -Tune.J (audible t G)

def error [UIdx] (t : ℝ) : Tune :=
  deriv bass t - β (thrust t + shove t)

theorem error_test (ht : Ev (t ∈ heart')) (y : HTune) :
    Ev (⟪y, Tune.J (error t)⟫_ℂ =
      pair (atTime (choir (β y)) t) (atTime E t) +
      pair (atTime (choir (β y)) t - mixAt t (β y)) (atTime G t) -
      pair (atTime (opPi (choir (β y))) t - mixAt t (spool.B t (β y))) (atTime q t) +
      ⟪spool.B t (β y), amp t - audible t q⟫_ℂ) := by
  filter_upwards [fits ht, bass_deriv] with _ hf hd
  rw [error, map_sub, inner_sub_right, hd]
  unfold β
  rw [Tune.J_cut, ← Tune.cut_inner, map_add, thrust, Spool.rhs, shove,
    map_neg, Tune.J_J, Tune.J_J, neg_neg, inner_add_right, inner_neg_right, ← hf.proper_B.symm]
  rw [inner_sub_right, pair_sub_left, pair_sub_left, pair_audible, pair_audible, E,
    map_sub, Pi.sub_apply, pair_sub_right, clink, clink]
  abel

/-- Error in the low equation including its direct forcing. -/
theorem error_bound (ht : Ev (t ∈ heart')) :
    Ev (‖error t‖ ≤ M ^ (0.15 : ℝ) * tax t * Z t) := by
  refine dual_listen fun y hy => ?_
  have idm : Ev (β (β y) = β y) :=
    .of_forall (by intro; rw [β, Tune.cut_cut, min_self])
  wprice [hy, beta_op, (error_test ht y).mono fun h => congrArg norm h,
    E_bill t, bound_sob_choir.mono fun h => h (β y) t, tax_ge t, food_bill t,
    close_one_choir.mono fun h => h (β y) t, image_low idm ht, q_bill t,
    inner_price (spool.B t (β y)) (amp t - audible t q), B_norm ht, track ht]

theorem shove_bound (t : Hy ℝ) : Ev (‖shove t‖ ≤ tax t * Z t / cost ^ 99) := by
  filter_upwards [temp_G.fits, food_bill t] with _ h b
  rw [shove, norm_neg, Tune.norm_J]
  exact (norm_audible_le h t).trans b.wnorm_le

theorem gap_bound (ht : Ev (t ∈ heart')) :
    Ev (‖deriv bass t - β (thrust t)‖ ≤ tax t * Z t / cost ^ 98) := by
  have h : Ev (‖deriv bass t - β (thrust t)‖ = ‖error t + β (shove t)‖) := by
    simp only [error, map_add, ← sub_sub, sub_add_cancel]
    exact .of_forall trivial
  wprice [h, error_bound ht, beta_op, shove_bound t, tax_ge t]

theorem bass_speed (ht : Ev (t ∈ heart')) :
    Ev (‖deriv bass t‖ ≤ M ^ (-0.02 : ℝ) * Z t * tax t) := by
  have h : Ev (‖deriv bass t‖ ≤ ‖deriv bass t - β (thrust t)‖ + ‖β (thrust t)‖) :=
    .of_forall (norm_le_norm_sub_add ..)
  have e := gap_bound ht
  unfold thrust Spool.rhs at h e
  wprice [h, e, amp_norm ht, tax_ge t, B_norm ht, J_op, beta_op]

private theorem bass_move_ordered (ht : Ev (t ∈ heart)) {a b : Hy ℝ}
    (ha : Ev (t-halo ≤ a)) (hb : Ev (b ≤ t+halo)) (hab : Ev (a ≤ b)) :
    Ev (‖bass b - bass a‖ ≤ M ^ (-0.03 : ℝ) * Z t * toll t) := by
  let r : Hy ℝ := M ^ (-0.03 : ℝ) * Z t
  have h : Ev (∀ u ∈ Set.Icc a b, ‖deriv bass u‖ ≤ r * tax u) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    have h : Ev (|u-t| ≤ halo) := by price [ha, hb, hu.mono fun h => h.1, hu.mono fun h => h.2]
    unfold r
    price [bass_speed (halo_heart ht h), tax_ge u, Z_near h]
  filter_upwards [h, bass_diff, hab, toll_window ha hb hab, tax_cont,
    show Ev (0 ≤ r) from by unfold r; price []] with _ h d hab hi hc hp
  exact (movement hc hab fun u hu => ⟨d u, h u hu⟩).trans (mul_le_mul_of_nonneg_left hi hp)

theorem bass_move (ht : Ev (t ∈ heart)) (hs : Ev (|s-t| ≤ halo)) :
    Ev (‖bass s - bass t‖ ≤ M ^ (-0.03 : ℝ) * Z t * toll t) := by
  by_cases h : Ev (t ≤ s)
  · exact bass_move_ordered ht (by price []) (by price [hs]) h
  · have h' : Ev (s ≤ t) := by price [h]
    exact (bass_move_ordered ht (by price [hs]) (by price []) h').mono
      fun e => (norm_sub_rev ..).le.trans e

/-! ### Crossing the shelf

The low equation has a term from above the shelf. By the band
property this is invisible to `L`, and when taking the energy
derivative it contributes exactly the cross-term needed
for cancellation with the high estimate.
-/

section
variable [UIdx]

def cross (t : ℝ) : ℝ :=
  (⟪spool.B t (bass t), Tune.J (amp t - bass t)⟫_ℂ).re

def credit (t : ℝ) : ℝ :=
  spool.energy t (bass t)

/-- Expanding coordinate. -/
def crest (t : ℝ) : Dial.V :=
  spool.L t (bass t)

private theorem entries (F : Tune.Op) (x : Tune) (i : Cal) :
    F x i = ∑ j, x j * (F (Tune.one j) i) :=
  calc
    _ = F (∑ j, x j • Tune.one j) i := by rw [Tune.sum_one]
    _ = _ := by simp

private theorem spill (t : ℝ) (hf : spool.FitsAt t) (hr : low ≤ shelf) (hs : 2*low ≤ shelf)
    (x : Tune) (hx : β x = 0) :
    Tune.cut low (spool.rhs t x) = 0 ∧ spool.rhs t x = spool.B t (Tune.J x) := by
  have h {i j : Cal} (hj : x j ≠ 0) (hi : spool.B t (Tune.one j) i ≠ 0) :
      low < i.vol ∧ i.sign = j.sign := by
    have hh : shelf < j.vol := by
      by_contra! hh
      apply hj
      rw [← ite_eq_left hh (t := x j) (e := 0), ← Tune.cut_apply]
      change β x j = 0
      rw [hx]; rfl
    have he := le_of_not_gt (mt (hf.band_B i j) hi)
    rw [Cal.freq_real, Cal.freq_real, abs_le] at he
    revert he
    cases i.sign <;> cases j.sign <;> simp only [Sense.val] <;> intro he
    · exact ⟨by linarith only [he.1, hh, hs], trivial⟩
    · exfalso; linarith only [he.2, hh, hr, Nat.cast_nonneg (α := ℝ) i.vol]
    · exfalso; linarith only [he.1, hh, hr, Nat.cast_nonneg (α := ℝ) i.vol]
    · exact ⟨by linarith only [he.2, hh, hs], trivial⟩
  constructor
  · ext i
    rw [Tune.cut_apply, PiLp.zero_apply]
    split_ifs with hi
    · rw [Spool.rhs, Tune.J_apply, entries]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
      by_cases hj : x j = 0
      · rw [hj, zero_mul]
      · rw [not_not.mp (fun h' => hi.not_gt (h hj h').1), mul_zero]
    · rfl
  · ext i
    rw [Spool.rhs, Tune.J_apply, entries, entries (spool.B t) (Tune.J x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Tune.J_apply]
    by_cases hj : x j = 0
    · simp [hj]
    by_cases hi : spool.B t (Tune.one j) i = 0
    · simp [hi]
    rw [(h hj hi).2, ←mul_assoc]

private theorem L_beta (t : ℝ) (hf : spool.FitsAt t) (hr : low ≤ shelf) (x : Tune) :
    spool.L t (β x) = spool.L t x := by
  rw [← hf.low_L, β, Tune.cut_cut, min_eq_left hr, hf.low_L]

private theorem bridge (t : ℝ) (hf : spool.FitsAt t) (hr : low ≤ shelf) (hs : 2*low ≤ shelf) :
    spool.L t (β (thrust t)) = spool.L t (spool.rhs t (bass t)) ∧
    (⟪spool.G t (bass t), β (thrust t)⟫_ℂ).re =
      (⟪spool.G t (bass t), spool.rhs t (bass t)⟫_ℂ).re + cross t := by
  let x := amp t - bass t
  have hx : β x = 0 := by unfold x; rw [map_sub, bass_low, bass, sub_self]
  have he : thrust t = spool.rhs t (bass t) + spool.rhs t x := by
    simp only [thrust, x, Spool.rhs, map_sub, add_sub_cancel]
  obtain ⟨hz, hj⟩ := spill t hf hr hs x hx
  constructor
  · rw [L_beta t hf hr, he, map_add, ←hf.low_L (spool.rhs t x), hz, map_zero, add_zero]
  have hg := hf.low_G (bass t)
  have hi : β (spool.G t (bass t)) = spool.G t (bass t) := by
    suffices h : β (spool.G t (bass t)) - bass t = spool.G t (bass t) - bass t from sub_left_inj.mp h
    conv_lhs => rhs; rw [←bass_low t]
    rw [←map_sub, ←hg, β, Tune.cut_cut, min_eq_right hr]
  have e : ⟪spool.G t (bass t), spool.rhs t x⟫_ℂ = ⟪bass t, spool.rhs t x⟫_ℂ := by
    rw [← sub_eq_zero, ← inner_sub_left, ← hg, Tune.cut_inner, hz, inner_zero_right]
  unfold β at hi ⊢
  rw [← Tune.cut_inner, hi, he, inner_add_right, e, hj, ← hf.proper_B.symm]
  rfl

private theorem credit_D (t : ℝ) (hf : spool.FitsAt t) (g : DifferentiableAt ℝ spool.G t)
    (b : DifferentiableAt ℝ bass t) (hr : low ≤ shelf) (hs : 2*low ≤ shelf) :
    DifferentiableAt ℝ credit t ∧
    deriv credit t - 2*Tempo.g*sigma*credit t - 2*cross t ≤
      sigma*Spool.leak*‖bass t‖^2 +
      2 * (⟪spool.G t (bass t), deriv bass t - β (thrust t)⟫_ℂ).re := by
  have d : HasDerivAt (fun t => spool.G t (bass t))
      ((deriv spool.G t) (bass t) + spool.G t (deriv bass t)) t :=
    ((ContinuousLinearMap.restrictScalarsL ℂ Tune Tune ℝ ℝ).hasFDerivAt.comp_hasDerivAt
      t g.hasDerivAt).clm_apply b.hasDerivAt
  have l : HasDerivAt credit _ t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (b.hasDerivAt.inner ℂ d)
  refine ⟨l.differentiableAt, ?_⟩
  rw [l.deriv, Complex.reCLM_apply, inner_add_right, Complex.add_re, Complex.add_re,
    ← hf.proper_G.symm (bass t) (deriv bass t)]
  have e : (⟪deriv bass t, spool.G t (bass t)⟫_ℂ).re =
      (⟪spool.G t (bass t), deriv bass t⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) (deriv bass t) (spool.G t (bass t))
  rw [e, inner_sub_right, Complex.sub_re, (bridge t hf hr hs).2, credit]
  linarith only [hf.growth_G (bass t)]

private theorem crest_D (t : ℝ) (hf : spool.FitsAt t) (l : DifferentiableAt ℝ spool.L t)
    (b : DifferentiableAt ℝ bass t) (hr : low ≤ shelf) (hs : 2*low ≤ shelf) :
    DifferentiableAt ℝ crest t ∧
    ‖deriv crest t - sigma • spool.A (crest t) - pipe t G‖ ≤
      sigma * Spool.leak * ‖bass t‖ + ‖spool.L t (error t)‖ := by
  have d : HasDerivAt crest _ t := l.hasDerivAt.clm_apply b.hasDerivAt
  have e : deriv bass t = β (thrust t + shove t) + error t := by rw [error, add_sub_cancel]
  have f : spool.L t (β (shove t)) = pipe t G := L_beta t hf hr _
  refine ⟨d.differentiableAt, ?_⟩
  rw [d.deriv, e, map_add, map_add, map_add, (bridge t hf hr hs).1, f, crest]
  -- cancel pipe
  rw [show ∀ a b c d e : Dial.V, a + ((b+c)+d) - e - c = (a+b-e)+d from by intros; abel]
  exact (norm_add_le ..).trans (add_le_add (hf.growth_L (bass t)) le_rfl)

end

theorem G_norm (ht : Ev (t ∈ heart')) : Ev (‖spool.G t‖ ≤ cost) :=
  (fits ht).mono fun h => h.norm_G

theorem L_norm (ht : Ev (t ∈ heart')) : Ev (‖spool.L t‖ ≤ cost) :=
  (fits ht).mono fun h => h.norm_L

theorem shelf_ok : Ev (low ≤ shelf ∧ 2*low ≤ shelf) := by unfold shelf; price []

theorem credit_pos (ht : Ev (t ∈ heart')) : Ev (0 ≤ credit t) :=
  (fits ht).mono fun h => h.psd _

theorem credit_anchor : Ev (credit anchor ≤ M ^ (0.7 : ℝ) * Z anchor ^ 2) := by
  unfold credit Spool.energy
  wprice [bass_anchor, inner_price (bass anchor) (spool.G anchor (bass anchor)),
    G_norm (heart_ext anchor_mem)]

theorem credit_rate (ht : Ev (t ∈ heart')) :
    Ev (DifferentiableAt ℝ credit t ∧
    deriv credit t - 2*g*sigma*credit t - 2*cross t ≤
      Z t ^ 2 * tax t / cost ^ 96) := by
  have h : Ev (sigma*Spool.leak*‖bass t‖^2 +
      2 * (⟪spool.G t (bass t), deriv bass t - β (thrust t)⟫_ℂ).re ≤
      Z t ^ 2 * tax t / cost ^ 96) := by
    unfold Spool.leak
    wprice [bass_norm ht, G_norm ht, tax_ge t, gap_bound ht,
      inner_price (spool.G t (bass t)) (deriv bass t - β (thrust t))]
  filter_upwards [fits ht, RackOK.fits, bass_diff, shelf_ok, h] with _ hf hs d r h
  obtain ⟨p, e⟩ := credit_D t hf (hs.smooth_G.differentiable (by simp) t) (d t) r.1 r.2
  exact ⟨p, e.trans h⟩

theorem crest_track (ht : Ev (t ∈ heart')) :
    Ev (‖crest t - peak t q‖ ≤ M ^ (0.38 : ℝ) * Z t) := by
  have h : Ev (‖spool.L t (amp t - audible t q)‖ ≤ M ^ (0.38 : ℝ) * Z t) := by
    wprice [L_norm ht, track ht]
  filter_upwards [fits ht, shelf_ok, h] with _ hf r h
  rwa [crest, peak, bass, L_beta t hf r.1, ← map_sub]

theorem crest_anchor : Ev (‖crest anchor‖ ≤ M ^ (0.37 : ℝ) * Z anchor) := by
  unfold crest
  wprice [bass_anchor, L_norm (heart_ext anchor_mem)]

theorem crest_rate (ht : Ev (t ∈ heart')) :
    Ev (DifferentiableAt ℝ crest t ∧
    ‖deriv crest t - sigma • spool.A (crest t) - pipe t G‖ ≤
      Z t * tax t / cost ^ 99999) := by
  have h : Ev (sigma * Spool.leak * ‖bass t‖ + ‖spool.L t (error t)‖ ≤
      Z t * tax t / cost ^ 99999) := by
    unfold Spool.leak
    wprice [bass_norm ht, L_norm ht, tax_ge t, error_bound ht]
  filter_upwards [fits ht, RackOK.fits, bass_diff, shelf_ok, h] with _ hf hs d r h
  obtain ⟨p, e⟩ := crest_D t hf (hs.smooth_L.differentiable (by simp) t) (d t) r.1 r.2
  exact ⟨p, e.trans h⟩

theorem pipe_bill (ht : Ev (t ∈ heart')) :
    Ev (‖pipe t G‖ ≤ Z t * tax t / cost ^ 97) := by
  change Ev (‖spool.L t (shove t)‖ ≤ _)
  wprice [shove_bound t, L_norm ht, tax_ge t]

/-! ### Coercivity in near-real directions -/

private theorem credit_transfer (ht : Ev (t ∈ heart')) {x : HTune}
    (hx : Ev (‖x‖ ≤ Z t)) (h : Ev (‖x - bass t‖ ≤ M ^ (0.39 : ℝ) * Z t)) :
    Ev (spool.energy t x - credit t ≤ M ^ (0.38 : ℝ) * Z t ^ 2) := by
  have e : Ev (spool.energy t x - credit t =
      (⟪x, spool.G t (x - bass t)⟫_ℂ).re + (⟪x - bass t, spool.G t (bass t)⟫_ℂ).re) :=
    .of_forall (by
      intro
      simp [credit, Spool.energy, map_sub, inner_sub_left, inner_sub_right])
  wprice [e, h, hx, bass_norm ht, G_norm ht, inner_price x (spool.G t (x - bass t)),
    inner_price (x - bass t) (spool.G t (bass t))]

theorem bass_recover (ht : Ev (t ∈ heart'))
    (hc : Ev (credit t ≤ Z t ^ 2 / cost ^ 60))
    (hu : Ev (‖crest t‖ ≤ Z t / cost ^ 60)) :
    Ev (‖bass t‖ ≤ Z t / cost ^ 20) := by
  let x : HTune := β (audible t q)
  have hx : Ev (‖x‖ ≤ Z t) :=
    (audible_q t).mono fun h => (Tune.norm_cut_le ..).trans h
  have he : Ev (‖x - bass t‖ ≤ M ^ (0.39 : ℝ) * Z t) := by
    filter_upwards [track ht] with _ h
    rw [norm_sub_rev, bass, show x = β (audible t q) from rfl, ← map_sub]
    exact (Tune.norm_cut_le ..).trans h
  have hL : Ev (‖spool.L t x‖ ≤ Z t / cost ^ 59) := by
    have e : Ev (‖spool.L t x‖ = ‖crest t + spool.L t (x - bass t)‖) :=
      .of_forall (by intro; rw [map_sub, crest, add_sub_cancel])
    wprice [e, L_norm ht, he, hu]
  have hl : Ev (cost⁻¹ * ‖x‖ ^ 2 ≤ spool.energy t x + ‖spool.L t x‖ ^ 2) := by
    filter_upwards [fits ht, (oone temp_q).fits, drives.score.musical] with _ hf hq hm
    apply hf.lower
    unfold x Tune.real β
    rw [Tune.rev_cut, ← audible_cbar _ hq, hm.real]
  have hm : Ev (‖x‖ ≤ Z t / cost ^ 28) := by
    price [hl, hL, hc, credit_transfer ht hx he]
  have e : Ev (‖bass t‖ = ‖x - (x - bass t)‖) :=
    .of_forall (by intro; rw [sub_sub_cancel])
  wprice [e, he, hm]

end

/-!
## High: Frozen high remainder of the driven wave

Remove a combination of the approximate columns — the combination
is kept constant as a field, with coefficients frozen at an instant.
The resulting remainder has small low modes near that instant.

We estimate the sign-change term on such a remainder; the
estimate will be needed in differentiating the energy. The commutator
with `J` is smoothing. To gain enough we exploit low-mode smallness on
*both* factors of the commutator pairing, localizing deep operators.
Then we carry out the total energy estimate, combining the low and
high identities with the weak primitive.
-/

section
open Ultra RM Micro Years Wave.WStable Action MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped Years.TimePrice Bay Action.KitPrice

open scoped Bank
variable [Request] [Design] [Scene] [Sparse] [Pace] [Kit] [Span] [GoodSpan]
variable [Timing] [Dial] [Rack] [Trial] [Plays]
variable [JointAPI] [BaseAPI] [TimeAPI] [PaneAPI] [GalaxyAPI] [BrightSky] [RoughAPI]
variable [Stage] [KitCost] [KitBasic] [Harness.Path] [GraphAPI] [Front.EnergyAPI] [KitCross]
variable [Angel] [AngelOK] [ModeAPI] [RackOK] {t s : Hy ℝ}

def rem [UIdx] (x : Tune) : Wave :=
  q - choir x

/-- Frozen remainder. -/
def ice [UIdx] (t : ℝ) := rem (bass t)

theorem full_rem (x : HTune) : Full (rem x) :=
  drives.score.full.sub (full_choir x)

theorem cone_rem (x : HTune) : Ev (InCone 0.8 (rem x)) :=
  (cone_q.and (cone_song x)).mono fun h => h.1.sub h.2

theorem collar_ice (ht : Ev (t ∈ heart')) : Collar anchor t (ice t) (12 * Z t) :=
  (collar_q t).sub (collar_choir t (by price []) (bass_norm ht))
    (.of_forall (by intro; exact le_of_eq (by ring)))

theorem ice_bill (ht : Ev (t ∈ heart')) :
    Ev (Ball 1 (atTime (ice t) t) (12 * Z t)) :=
  (collar_ice ht).slice

theorem rem_hear :
    Ev (∀ x t, ‖audible t (rem x) - (audible t q - x)‖ ≤ M ^ (0.40 : ℝ) * ‖x‖) := by
  filter_upwards [close_one_choir] with _ h
  intro x t
  have g := h x t
  have e := (Mode.norm_hear_le t g.fits).trans g.wnorm_le
  rw [map_sub, Mode.hear_mixAt] at e
  rw [rem, map_sub, sub_sub_sub_cancel_left, norm_sub_rev]
  exact e

theorem ice_amp (ht : Ev (t ∈ heart')) :
    Ev (‖audible t (ice t) - (amp t - bass t)‖ ≤ M ^ (0.38 : ℝ) * Z t) := by
  have h := rem_hear.mono fun h => h (bass t) t
  have e : Ev (‖audible t (ice t) - (amp t - bass t)‖ =
      ‖(audible t (rem (bass t)) - (audible t q - bass t)) - (amp t - audible t q)‖) :=
    .of_forall (by intro; unfold ice; congr 1; abel)
  wprice [e, h, track ht, bass_norm ht]

theorem ice_low (ht : Ev (t ∈ heart')) :
    Ev (‖β (audible t (ice t))‖ ≤ M ^ (0.38 : ℝ) * Z t) := by
  filter_upwards [ice_amp ht] with _ h
  have hz : β (amp t - bass t) = 0 := by rw [map_sub, bass_low, bass, sub_self]
  rw [← sub_zero (β _), ← hz, ← map_sub]
  exact (Tune.norm_cut_le ..).trans h

/-- Number of derivatives for suppressing frequencies above the shelf. -/
def depth : ℝ := 5 / Years.chi

theorem depth_pos : 0 < depth := div_pos (by norm_num) Years.chi_pos

private theorem depth_shelf : Ev ((3 / shelf) ^ depth ≤ M ^ (0.9 : ℝ)) := by
  unfold shelf depth
  price []

section
variable [UIdx]

private def under : SOp WaveIx WaveIx :=
  RM.sp fun _ n => if n ≤ shelf then 1 else 0

private theorem mix_under (hm : shelf ≤ mid) (x : Wave) (hx : IsTT x)
    (hmir : reflectWave .wall x = x) (t : ℝ) :
    mixAt t (β (audible t x)) = under (atTime x t) := by
  have he : under ⊚ RM.sp (fun _ n => if n ≤ mid then 1 else 0) = under := by
    rw [under, sp_eq, sp_eq, jointDegree_mul]
    apply jointDegree_congr
    intro _ m k _
    by_cases h : waveFreq m k ≤ shelf
    · rw [ite_eq_left h, ite_eq_left (h.trans hm), mul_one]
    · rw [ite_eq_right h, zero_mul]
  have hr : under.RowFin := by rw [under, sp_eq]; exact rowFin_jointDegree _
  change mixAt t ((Tune.diag (fun i => (fun (_ : Sense) (n : ℕ) =>
    if n ≤ shelf then 1 else 0) i.sign i.vol)) (hear t (atTime x t))) = _
  rw [← Mode.sp_mixAt (fun _ n => if n ≤ shelf then 1 else 0), Mode.mixAt_hear,
    ←slice_reflect, hmir, ←two_smul ℂ, inv_smul_smul₀ (by norm_num), ←slice_tt, hx,
    ← under, ← hr.mul_ap, he]

private theorem over_mbd (hp : 0 < shelf) :
    MBd 1 (spat depth)⁻¹ (1 - under) ((3 / shelf) ^ depth) := by
  rw [under, sp_eq]
  rw [← jointDegree_one, jointDegree_sub]
  refine mbd_jointDegree _ (by positivity) fun q p k _ e h => ?_
  rw [Wt.one_apply, mul_one]
  split_ifs with hu
  · rw [sub_self, norm_zero, mul_zero]
    positivity
  rw [sub_zero, norm_one, mul_one, Wt.inv_apply, spat_apply, slam, e,
    ← Real.inv_rpow (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ depth_pos.le
  have he : (waveFreq (S3.deg p.1) k : ℝ) ≤ (S3.deg p.1 : ℝ) + 3 := by
    exact_mod_cast (degreeOK_waveFreq h).2.1
  rw [← one_div, div_le_div_iff₀ (by positivity) hp]
  linarith only [hu, he, Nat.cast_nonneg (α := ℝ) (S3.deg p.1)]

end

theorem neg_weight [UIdx] : ((spat depth)⁻¹ : Wt (S3.Freq × WaveIx)) ≤ 1 := by
  rw [← spat.neg, ← spat.zero]
  exact spat.mono (neg_nonpos.mpr depth_pos.le)

theorem ice_negative (ht : Ev (t ∈ heart')) :
    Ev (Ball (spat depth)⁻¹ (atTime (ice t) t) (M ^ (0.37 : ℝ) * Z t)) := by
  have hm : Ev (0 < shelf ∧ shelf ≤ mid) := by unfold shelf; price []
  have hu : Ev ((3 / shelf)^depth * (12 * Z t) + M ^ (0.38 : ℝ) * Z t ≤
      M ^ (0.37 : ℝ) * Z t) := by price [depth_shelf]
  filter_upwards [hm, hu, ice_low ht, ice_bill ht, drives.score.musical, tt_choir, mirror_choir]
    with _ hm hu hl hi hq htt hm'
  have he := mix_under hm.2 (ice t) (hq.tt.sub (htt _))
    (by rw [ice, rem, map_sub, hq.mirror, hm']) t
  have hb := ((ball_mixAt t _).mono hl).wmono neg_weight
  rw [he] at hb
  have hg := ((over_mbd hm.1).ap hi).add hb
  rw [MatOp.sub_ap, MatOp.one_ap, sub_add_cancel] at hg
  exact hg.mono hu

theorem ice_window (ht : Ev (t ∈ heart)) (hs : Ev (|s-t| ≤ halo)) :
    Ev (Ball (spat depth)⁻¹ (atTime (ice t) s) (M ^ (-0.64 : ℝ) * toll t * Z t)) := by
  have hu : Ev (M ^ (0.37 : ℝ) * Z s + 2 * ‖bass s - bass t‖ ≤
      M ^ (-0.64 : ℝ) * toll t * Z t) := by price [Z_near hs, toll_ge t, bass_move ht hs]
  filter_upwards [ice_negative (halo_heart ht hs), bound_choir, hu] with _ h g hu
  have e : ice t = ice s + choir (bass s - bass t) := by unfold ice rem; rw [map_sub]; abel
  rw [e, map_add, Pi.add_apply]
  exact (h.add ((g _ _).wmono neg_weight)).mono hu

def fault [UIdx] : COp WaveIx WaveIx := opPi ⊚ cJ - cJ ⊚ opPi

theorem mb_fault (u v : ℝ) : Ev (MBd (full u) (full v) fault (M ^ (0.49 : ℝ))) := by
  have h : OMB .base (full u) (full v) fault kitSize :=
    (cross_cJ (u-v)).omb (show v + (u-v) ≤ u by linarith)
  wprice [h]

theorem fault_one : OMB coarse 1 1 fault 1 := by
  have h : Ev (MBd 1 1 fault (M ^ (0.49 : ℝ))) := by
    filter_upwards [mb_fault 0 0] with _ h
    rwa [full.zero] at h
  wprice [h]

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise in
theorem fault_deep : Deep fault := by
  have hd : Deep cJ := by unfold cJ csp; exact deep_spatial sJ
  have h : Rough coarse 1 0 .F .F senseOp :=
    (Coeff.rough_matrixOp (.const_std (senseDiag fun s => s.val))).congr
      (.of_forall senseOp_matrixOp.symm)
  have hj : Rough coarse 1 0 .F .F cJ := by
    have hi := h.smul Complex.I
    simpa only [← cJ_sense, Complex.norm_I, one_mul] using hi
  have hp := KitCost.pi.mono_budget (show Budget.base ≤ coarse from Budget.base_le _)
  exact (KitCost.pi_deep.mul hd hp hj).sub (hd.mul KitCost.pi_deep hj hp)

theorem pi_cJ {x : Hy Wave} (hx : Full x) :
    Ev (opPi (cJ x) = cJ (opPi x) + fault x) := by
  have i := KitCost.pi.shift.ready
  have j := shift_cJ.ready
  filter_upwards [i.mul_ap j hx, j.mul_ap i hx] with _ h g
  rw [fault, MatOp.sub_ap, h, g, add_sub_cancel]

theorem Coated.fault {x : Hy Wave} (hx : Coated x) : Coated (fault x) := by
  unfold Coated at *
  wprice [mb_fault 1 1, hx]

private theorem fault_local {x : Hy Wave} (t : Hy ℝ) (hx : Coated x) :
    RBall coarse.Little 1
      (atTime (fault x) t - atTime (fault (trim t t x)) t) 1 := by
  have hy := hx.trim t t
  have h := (trim_agree hx (a := t) (b := t) (t := t)
    (.of_forall ⟨le_rfl, le_rfl⟩)).symm
  have g := h.op fault_deep fault_one (oone ((otemp hx le_rfl).sub (otemp hy le_rfl)))
  have hm := (otemp hx.fault le_rfl).sub (otemp hy.fault le_rfl)
  have he := (agree_iff_slice hm).mp g t .rfl
  simp only [map_sub, Pi.sub_apply] at he
  wprice [he, hx.fault.slice t, hy.fault.slice t]

private theorem ice_fault_diff (ht : Ev (t ∈ heart')) :
    RBall coarse.Little 1
      (atTime (fault (ice t)) t - atTime (fault (trim t t (ice t))) t) (Z t) := by
  have h := collar_ice ht
  have g := fault_local t h.unit.gross
  let y := (show Hy Wave from ice t)
  have e : Ev ((12*Z t) •
      (atTime (fault ((12*Z t)⁻¹ • y)) t -
       atTime (fault (trim t t ((12*Z t)⁻¹ • y))) t) =
      atTime (fault y) t - atTime (fault (trim t t y)) t) := by
    filter_upwards [h.pos] with _ hp
    simp only [trim, LinearMap.map_smul_of_tower, Pi.smul_apply, ← smul_sub, smul_inv_smul₀ hp.ne']
  refine RBall.congr ?_ e
  unfold y
  wprice [g]

private theorem ice_fault_trim (ht : Ev (t ∈ heart)) :
    Ev (Ball (spat depth) (atTime (fault (trim t t (ice t))) t)
      (M ^ (-0.16 : ℝ) * toll t * Z t)) := by
  have hw : Ev (∀ s ∈ Set.Icc (t-cuff) (t+cuff),
      Ball (spat depth)⁻¹ (atTime (ice t) s) (M ^ (-0.64 : ℝ) * toll t * Z t)) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ice_window ht ?_
    price [hs.mono fun h => h.1, hs.mono fun h => h.2,
      show Ev (cuff ≤ halo) from by price []]
  have h : Ev (4 * (M ^ (0.49 : ℝ) * (cuff * (M ^ (-0.64 : ℝ) * toll t * Z t))) ≤
      M ^ (-0.16 : ℝ) * toll t * Z t) := by price [toll_ge t]
  have hd := depth_pos
  filter_upwards [hw, cuff_big, cuff_width, (collar_ice (heart_ext ht)).gross.fits,
    mb_fault (-depth) (depth+1), h] with _ hw hc hwid hx hf h
  have g := trim_bill hc hwid le_rfl (by linarith only [hc]) hx neg_weight hw
  refine (ball_atTime_spat hd.le (hf.ap (g.wmono ?_)) t).mono h
  rw [spread_inv, spread_spat, full.neg]
  exact inv_le_inv' (cspat_le_full hd.le)

theorem anomaly (ht : Ev (t ∈ heart)) :
    Ev (‖clink (fault (ice t)) (ice t) t‖ ≤ M ^ (0.2 : ℝ) * toll t * Z t ^ 2) := by
  have e : Ev (‖clink (fault (ice t)) (ice t) t‖ =
      ‖pair (atTime (fault (ice t)) t - atTime (fault (trim t t (ice t))) t)
         (atTime (ice t) t) +
       pair (atTime (fault (trim t t (ice t))) t) (atTime (ice t) t)‖) :=
    .of_forall (by intro; rw [pair_sub_left, sub_add_cancel, clink])
  wprice [e, ice_fault_diff (heart_ext ht), ice_bill (heart_ext ht), ice_fault_trim ht,
    ice_negative (heart_ext ht), toll_ge t]

/-! ### High energy and its derivative

Use `form` also to measure the energy. When differentiating, pay for moving
the frozen parameter in the two arguments. This is finite-dimensional.
-/

section
variable [UIdx]

def heat (t : ℝ) : ℝ := (form t (cJ (ice t)) (ice t)).re

def shear (t : ℝ) : ℝ :=
  (form t (cJ (choir (deriv bass t))) (ice t)).re +
  (form t (cJ (ice t)) (choir (deriv bass t))).re

private theorem sliding (t : ℝ) (F : ℝ → Wave →ₗ[ℝ] ℂ)
    (h : ∀ x, DifferentiableAt ℝ (fun s => F s (rem x)) t) (db : DifferentiableAt ℝ bass t)
    {k : ℂ} (d : HasDerivAt (fun s => F s (ice t)) k t) :
    HasDerivAt (fun s => F s (ice s)) (k - F t (choir (deriv bass t))) t := by
  have b (x : Tune) : DifferentiableAt ℝ (fun s => F s (choir x)) t := by
    rw [show choir x = rem 0 - rem x by simp [rem]]
    simp only [map_sub]
    exact (h _).sub (h _)
  let e := stdOrthonormalBasis ℝ Tune
  have expand (s : ℝ) (x : Tune) :
      F s (choir x) = ∑ i, ⟪e i, x⟫_ℝ • F s (choir (e i)) := by
    conv_lhs => rw [← e.sum_repr' x]
    simp only [map_sum, LinearMap.map_smul_of_tower]
  have hx : (fun s => F s (ice s)) = (fun s => F s (ice t) -
      ∑ i, ⟪e i, bass s - bass t⟫_ℝ • F s (choir (e i))) := by
    funext
    rw [← expand, ← map_sub]
    unfold ice rem
    rw [map_sub choir]
    congr 1
    abel
  rw [hx, expand]
  refine d.sub (HasDerivAt.fun_sum (fun i _ => ?_))
  have hq : HasDerivAt (fun s => ⟪e i, bass s - bass t⟫_ℝ) ⟪e i, deriv bass t⟫_ℝ t := by
    simpa only [inner_zero_left, add_zero] using
      (hasDerivAt_const t (e i)).inner ℝ (db.hasDerivAt.sub_const (bass t))
  simpa only [sub_self, inner_zero_right, zero_smul, zero_add, add_zero] using!
    hq.smul (b (e i)).hasDerivAt
end

def point [UIdx] (t : ℝ) (x y : Wave) : ℂ :=
  clink (cJ x) (opPi y) t - clink (opPi (cJ x)) y t

private theorem fixed :
    Ev (∀ (x y : Tune) t, HasDerivAt (fun s => form s (cJ (rem x)) (rem y))
        (point t (rem x) (rem y)) t) := by
  refine ev_forall'.mpr fun x => ev_forall'.mpr fun y =>
    form_deriv (shift_cJ.ready.ap (full_rem x)) (full_rem y) ?_ (cone_rem y)
  exact (cone_rem x).mono fun h => h.map_csp _

theorem heat_deriv (t : Hy ℝ) :
    Ev (HasDerivAt heat
      (2 * (clink (cJ (ice t)) (opPi (ice t)) t).re -
        (clink (fault (ice t)) (ice t) t).re - shear t) t) := by
  filter_upwards [fixed, bass_diff, pi_cJ (x := ice t) (full_rem _)] with _ h hd hp
  have k (x : Tune) := sliding t (fun s => form s (cJ (rem x)))
    (fun y => (h x y t).differentiableAt) (hd t) (h x (bass t) t)
  have d := sliding t (fun s =>
      ((form s).flip (ice s)).comp (cJ.run.restrictScalars ℝ))
    (fun x => (k x).differentiableAt) (hd t) (k (bass t))
  have f : HasDerivAt heat ((point t (ice t) (ice t)).re - shear t) t := by
    rw [shear, add_comm, ← sub_sub, ← Complex.sub_re, ← Complex.sub_re]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d
  have e : clink (opPi (ice t)) (cJ (ice t)) t = conj (clink (cJ (ice t)) (opPi (ice t)) t) :=
    (conj_pair ..).symm
  have hi : (point t (ice t) (ice t)).re =
      2 * (clink (cJ (ice t)) (opPi (ice t)) t).re - (clink (fault (ice t)) (ice t) t).re := by
    rw [point, hp, clink_add_left, clink_cJ (opPi _), e, Complex.sub_re, Complex.add_re,
      Complex.neg_re, Complex.conj_re]
    ring
  rwa [← hi]

theorem form_J [UIdx] (x y : Wave) (t : ℝ) :
    form t (cJ x) y = clink x y t + flux anchor t (cJ x) y := by
  have e : clink (cJ x) (cJ y) t = clink x y t := by
    rw [clink_cJ, cJ_sq, clink, map_neg, Pi.neg_apply, pair_neg_right, neg_neg, clink]
  rw [form_apply, e]

theorem heat_sq (ht : Ev (t ∈ heart')) :
    Ev (|heat t - wnorm 1 (atTime (ice t) t) ^ 2| ≤ M ^ (0.46 : ℝ) * Z t ^ 2) := by
  have c := collar_ice ht
  have h : Ev (heat t - wnorm 1 (atTime (ice t) t) ^ 2 =
      (flux anchor t (cJ (ice t)) (ice t)).re) := by
    filter_upwards [c.slice] with _ h
    rw [heat, form_J, clink, h.fits.pair_self, Complex.add_re, Complex.ofReal_re,
      add_sub_cancel_left]
  wprice [edge c.J c ht, h]

theorem heat_anchor :
    Ev (heat anchor ≤ M ^ (0.45 : ℝ) * Z anchor ^ 2) := by
  have h : Ev (Ball 1 (atTime (ice anchor) anchor) (M ^ (0.37 : ℝ) * Z anchor)) := by
    simp only [ice, rem, map_sub, Pi.sub_apply]
    wprice [q_bill anchor, q_anchor,
      bound_choir.mono fun h => h (bass anchor) anchor, bass_anchor]
  wprice [h, heat_sq (heart_ext anchor_mem)]

theorem shear_bound (ht : Ev (t ∈ heart')) :
    Ev (|shear t| ≤ M ^ (0.34 : ℝ) * Z t ^ 2 * tax t) := by
  let x : HTune := deriv bass t
  have e : Ev (‖clink (choir x) (ice t) t‖ ≤ M ^ (0.35 : ℝ) * Z t ^ 2 * tax t) := by
    have h : Ev (‖clink (choir x) (ice t) t‖ =
        ‖pair (atTime (choir x) t - mixAt t x) (atTime (ice t) t) +
          ⟪x, β (audible t (ice t))⟫_ℂ‖) := by
      filter_upwards [bass_deriv_low] with _ h
      have hx : Tune.cut shelf x = x := h t
      rw [β, ← Tune.cut_inner, hx, pair_sub_left, pair_audible, sub_add_cancel, clink]
    wprice [h, ice_bill ht, close_one_choir.mono fun h => h x t,
      ice_low ht, bass_speed ht, tax_ge t,
      inner_price x (β (audible t (ice t)))]
  have h : Ev (shear t = (clink (choir x) (ice t) t + flux anchor t (cJ (choir x)) (ice t)).re +
      (conj (clink (choir x) (ice t) t) + flux anchor t (cJ (ice t)) (choir x)).re) :=
    .of_forall (by intro; rw [shear, form_J, form_J]; unfold clink; rw [conj_pair])
  have c := collar_ice ht
  have s := collar_choir t (by price [tax_ge t]) (bass_speed ht)
  wprice [h, e, tax_ge t, edge s.J c ht, edge c.J s ht]

/-! ### Work in the high identity -/

private theorem low_work (ht : Ev (t ∈ heart')) :
    Ev (|(clink (cJ (ice t)) (opPi (choir (bass t))) t).re - cross t| ≤
      M ^ (1.17 : ℝ) * Z t ^ 2) := by
  have h : Ev ((clink (cJ (ice t)) (opPi (choir (bass t))) t).re - cross t =
    (pair (atTime (opPi (choir (bass t))) t - mixAt t (spool.B t (bass t)))
      (atTime (cJ (ice t)) t)).re +
    (⟪spool.B t (bass t), Tune.J (audible t (ice t) - (amp t - bass t))⟫_ℂ).re) :=
    .of_forall (by
      intro
      rw [pair_sub_left, pair_audible, audible_J, map_sub, inner_sub_right,
        ←Complex.add_re, sub_add_sub_cancel, cross, Complex.sub_re, ← conj_pair,
        Complex.conj_re, clink])
  wprice [h, image_low (y := bass t) (.of_forall (bass_low _)) ht, bass_norm ht,
    (collar_ice ht).J.slice, inner_price (spool.B t (bass t))
      (Tune.J (audible t (ice t) - (amp t - bass t))), J_op, B_norm ht, ice_amp ht]

private theorem weak_work (ht : Ev (t ∈ heart')) :
    Ev (|(clink (cJ (ice t)) E t).re - nib t| ≤ M ^ 9 * Z t ^ 2) := by
  have h : Ev ((clink (cJ (ice t)) E t).re - nib t =
      -(pair (sJ (atTime (choir (bass t)) t)) (atTime E t)).re) :=
    .of_forall (by
      intro
      rw [ice, rem, map_sub, clink_sub_left, nib, Complex.sub_re,
        sub_sub_cancel_left, clink, slice_cJ])
  wprice [h, bound_sob_choir.mono fun h => h (bass t) t, bass_norm ht, E_bill t,
    show Ev (MBd (spat 2) (spat 2) sJ 1) from .of_forall (mbd_sJ _)]

private theorem direct_work (ht : Ev (t ∈ heart')) :
    Ev (|(clink (cJ (ice t)) G t).re| ≤ Z t ^ 2 * tax t / cost ^ 98) := by
  unfold clink
  wprice [(collar_ice ht).J.slice, food_bill t, tax_ge t]

theorem heat_rate (ht : Ev (t ∈ heart)) :
    Ev (DifferentiableAt ℝ heat t ∧ deriv heat t - 2 * nib t + 2 * cross t ≤
      Z t ^ 2 * toll t / cost ^ 97) := by
  have he : Ev (deriv heat t - 2 * nib t + 2 * cross t =
      2 * ((clink (cJ (ice t)) E t).re - nib t +
        (clink (cJ (ice t)) G t).re -
        ((clink (cJ (ice t)) (opPi (choir (bass t))) t).re - cross t)) -
      (clink (fault (ice t)) (ice t) t).re - shear t) := by
    filter_upwards [heat_deriv t] with _ d
    have e : opPi (ice t) = E + G - opPi (choir (bass t)) := by
      rw [ice, rem, map_sub, E, sub_add_cancel]
    rw [d.deriv, e, clink_sub_right, clink_add_right, Complex.sub_re, Complex.add_re]
    ring
  refine ((heat_deriv t).mono fun h => h.differentiableAt).and ?_
  have ht' := heart_ext ht
  wprice [he, low_work ht', weak_work ht', direct_work ht', anomaly ht, shear_bound ht',
    toll_ge t]

/-! ### Total energy

Subtract the primitive of the pairing with the weak error (doubled).
This costs little by `shave_bill`.
-/

def purse [UIdx] (t : ℝ) :=
  credit t + heat t - 2 * shave t

private theorem purse_anchor :
    Ev (purse anchor ≤ Z anchor ^ 2 / cost ^ 90) := by
  simp only [purse, shave, intervalIntegral.integral_same]
  price [heat_anchor, credit_anchor]

private theorem purse_rate (ht : Ev (t ∈ heart)) :
    Ev (DifferentiableAt ℝ purse t ∧
      deriv purse t - 2*g*sigma*purse t ≤ Z t ^ 2 * toll t / cost ^ 90) := by
  have ht' := heart_ext ht
  have err : Ev (2*g*sigma*(2 * shave t - heat t) ≤ Z t ^ 2 * toll t / cost ^ 96) := by
    price [heat_sq ht', shave_bill ht, toll_ge t]
  have bill : Ev (Z t ^ 2 * tax t / cost ^ 96 + Z t ^ 2 * toll t / cost ^ 97 +
      Z t ^ 2 * toll t / cost ^ 96 ≤ Z t ^ 2 * toll t / cost ^ 90) := by
    price [toll_ge t]
  filter_upwards [heat_rate ht, credit_rate ht', shave_deriv, err, bill]
    with _ hh hc hs e b
  have d : HasDerivAt purse _ t :=
    (hc.1.hasDerivAt.add hh.1.hasDerivAt).sub ((hs t).const_mul 2)
  refine ⟨d.differentiableAt, ?_⟩
  rw [d.deriv, purse]
  linarith only [hc.2, hh.2, e, b]

theorem stock (ht : Ev (t ∈ heart)) :
    Ev (credit t ≤ Z t ^ 2 / cost ^ 60 ∧
      wnorm 1 (atTime (ice t) t) ≤ Z t / cost ^ 30) := by
  have p := wealth purse_anchor (fun _ => purse_rate) ht
  have ht' := heart_ext ht
  unfold purse at p
  price [p, heat_sq ht', shave_bill ht, credit_pos ht']

/-- Recovery of the pointwise estimate from smallness of the
expanding coordinates. -/
theorem recover (ht : Ev (t ∈ heart)) (hu : Ev (‖crest t‖ ≤ Z t / cost ^ 60)) :
    wnorm 1 (atTime q t) ≺ Z t := by
  have h := stock ht
  have hb := bass_recover (heart_ext ht) (h.mono fun h => h.1) hu
  have e : Ev (wnorm 1 (atTime q t) =
      wnorm 1 (atTime (ice t) t + atTime (choir (bass t)) t)) :=
    .of_forall (by intro; rw [ice, rem, map_sub, Pi.sub_apply, sub_add_cancel])
  wprice [h, hb, e, ice_bill (heart_ext ht), bound_choir.mono fun h => h (bass t) t]

end

/-!
## Solve: Expansion equation and closure

To recover the full energy bound we now integrate the finite-dimensional
equation. In the long regime we use the endpoint hypothesis and integrate
backwards for the expanding components; in this direction the propagator
is decaying suitably for the energy weight.

This also gives the reading formula.
-/

section
open Ultra RM Micro Years Wave.WStable Action MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped Years.TimePrice Bay Action.KitPrice

open scoped Bank
variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [Dial] [Rack] [RackOK]
variable {a b s t : Hy ℝ}

/-! ### Discount estimates -/

section
variable [UIdx]

theorem discount_eq (t : ℝ) :
    spool.discount t = damping spool.A (sigma * t) := by
  rw [Spool.discount, damping, neg_mul]

theorem discount_zero : spool.discount 0 = 1 := by
  rw [discount_eq, mul_zero, damping_zero]

theorem discount_add (a b : ℝ) :
    spool.discount (a+b) = spool.discount a * spool.discount b := by
  rw [discount_eq, discount_eq, discount_eq, mul_add, damping_add]

theorem discount_deriv (t : ℝ) :
    HasDerivAt spool.discount ((-sigma) • (spool.discount t * spool.A)) t := by
  simpa only [mul_one] using! (hasDerivAt_exp_smul_const spool.A _).scomp t
    ((hasDerivAt_id' t).const_mul (-sigma))

theorem discount_cont : Continuous spool.discount :=
  continuous_iff_continuousAt.mpr fun t => (discount_deriv t).continuousAt

private theorem growth (h : spool.Fits) (x : Dial.V) :
    -cost * ‖x‖^2 ≤ ⟪x, (-spool.A) x⟫_ℝ := by
  rw [neg_apply, inner_neg_right, neg_mul, neg_le_neg_iff, sq, mul_left_comm]
  exact (real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left ((spool.A.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right h.norm_A (norm_nonneg _))) (norm_nonneg _))
end

theorem discount_pos_bound (ht : Ev (0 ≤ t)) :
    Ev (‖spool.discount t‖ ≤ swell (-t)) := by
  filter_upwards [RackOK.fits, show Ev (0 ≤ sigma * t) from by price [ht]] with _ h hst
  rw [discount_eq, swell, show g * sigma * -t = -g * (sigma*t) by ring]
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    (damping_bound h.expands hst)

/-- Distant future, or a short way into the past. -/
theorem discount_decay (ht : Ev (-100 * L ≤ t)) :
    Ev (‖spool.discount t‖ ≤ 2 ∧ ‖spool.discount t‖ ≤ 2 * swell (-t)) := by
  by_cases p : Ev (0 ≤ t)
  · price [p, discount_pos_bound p]
  have h : Ev (‖spool.discount t‖ ≤ Real.exp (- -cost * -(sigma * t))) := by
    filter_upwards [RackOK.fits, show Ev (0 ≤ -(sigma * t)) from by price [p]] with _ h ht
    have e : spool.discount t = damping (-spool.A) (-(sigma * t)) := by
      rw [discount_eq, damping, damping, neg_neg, smul_neg, neg_smul]
    rw [e]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
      (damping_bound (growth h) ht)
  have g' : Ev (- -cost * -(sigma * t) ≤ Real.log 2) := by
    price [p, ht, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  price [p, h, g']

theorem discount_limit (ht : Ev (-100 * L ≤ t)) :
    Ev (‖spool.discount t‖ ≤ 2) := (discount_decay ht).mono fun h => h.1

variable [Kit] [Stage] [Angel]
variable [JointAPI] [BaseAPI] [TimeAPI] [PaneAPI] [GalaxyAPI] [BrightSky] [RoughAPI]
variable [KitCost] [KitBasic] [Harness.Path] [GraphAPI] [Front.EnergyAPI] [KitCross]
variable [AngelOK] [ModeAPI]

theorem continuous_token [UIdx] (h : spool.Fits) {x : Wave} (hx : Fits (temp 1) x) :
    Continuous (fun t => spool.discount t (pipe t x)) :=
  discount_cont.clm_apply (h.smooth_L.continuous.clm_apply
    (Tune.J.continuous.comp (continuous_audible hx)).neg)

section
variable [Span] [GoodSpan] [Trial] [Plays]

/-! ### Transport -/

/-- We might go back from a future observation, up to tT.
We might go forwards for a short distance irrespective of tT. -/
private theorem carry (ht : Ev (t ∈ heart)) (hs : Ev (s ∈ heart))
    (hs' : Ev (t - 100 * L ≤ s ∧ (s ≤ t ∨ s ≤ tT))) :
    Ev (‖spool.discount (s-t)‖ * Z s ≤ cost * Z t) := by
  have d := discount_decay (show Ev (-100 * L ≤ s-t) from by price [hs'])
  by_cases h : Ev (s ≤ t)
  · price [d, Z_forward (heart_ext ht) (heart_ext hs) h]
  have hT : Ev (s ≤ tT) := by price [hs', h]
  have htT : Ev (t ≤ tT) := by price [h, hT]
  price [d, shawl_pre (heart_ext hs) hT, shawl_pre (heart_ext ht) htT]

section
variable [UIdx]

def bring (t s : ℝ) := spool.discount (s-t) (crest s)

theorem bring_self (t : ℝ) : bring t t = crest t := by
  rw [bring, sub_self, discount_zero, one_apply_eq_self]

def rate (s : ℝ) := deriv crest s - sigma • spool.A (crest s)

theorem bring_deriv (t s : ℝ) (h : DifferentiableAt ℝ crest s) :
    HasDerivAt (bring t) (spool.discount (s-t) (rate s)) s := by
  have d := ((discount_deriv _).scomp s ((hasDerivAt_id' s).sub_const t)).clm_apply h.hasDerivAt
  rw [one_smul] at d
  rw [rate, map_sub, map_smul, sub_eq_add_neg, ← neg_smul, add_comm]
  exact d
end

private theorem bring_rate (ht : Ev (t ∈ heart)) (hs : Ev (s ∈ heart))
    (hs' : Ev (t - 100 * L ≤ s ∧ (s ≤ t ∨ s ≤ tT))) :
    Ev (DifferentiableAt ℝ (bring t) s ∧
      ‖deriv (bring t) s‖ ≤ Z t / cost ^ 95 * toll s) := by
  have h := crest_rate (heart_ext hs)
  have n : Ev (‖rate s‖ ≤ ‖rate s - pipe s G‖ + ‖pipe s G‖) :=
    .of_forall (norm_le_norm_sub_add ..)
  have x : Ev (‖spool.discount (s-t) (rate s)‖ ≤ Z t / cost ^ 95 * toll s) := by
    change Ev (_ ∧ ‖rate s - _‖ ≤ _) at h
    wprice [carry ht hs hs', h.mono fun h => h.2, n, pipe_bill (heart_ext hs), toll_ge s]
  filter_upwards [h, x] with _ h x
  have d := bring_deriv t s h.1
  exact ⟨d.differentiableAt, by rwa [d.deriv]⟩

private theorem bring_shift (ht : Ev (t ∈ heart)) (ha : Ev (a ∈ heart)) (hb : Ev (b ∈ heart))
    (hab : Ev (a ≤ b)) (hl : Ev (t - 100 * L ≤ a)) (hr : Ev (b ≤ t ∨ b ≤ tT)) :
    Ev (‖bring t b - bring t a‖ ≤ Z t / cost ^ 90) := by
  have h : Ev (‖bring t b - bring t a‖ ≤ Z t / cost ^ 95 * ∫ s in a..b, toll s) := by
    have g : Ev (∀ s ∈ Set.Icc a b, DifferentiableAt ℝ (bring t) s ∧
        ‖deriv (bring t) s‖ ≤ Z t / cost ^ 95 * toll s) := by
      refine ev_forall.mpr fun s => ev_imp.mpr fun hs => bring_rate ht ?_ ?_
      · filter_upwards [ha, hb, hs] with _ ha hb hs using ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
      · change Ev (_ ≤ s ∧ s ≤ _) at hs
        price [hl, hr, hs]
    filter_upwards [g, toll_cont, hab] with _ g hc hab using movement hc hab g
  price [h, toll_total ha hb hab]

private theorem bring_home (ht : Ev (t ∈ heart)) (hs : Ev (s ∈ heart))
    (p : Ev (‖crest s‖ ≤ Z s / cost ^ 110))
    (h : Ev (t - 100 * L ≤ s ∧ (s ≤ t ∨ s ≤ tT))) :
    Ev (‖crest t‖ ≤ Z t / cost ^ 60) := by
  have g : Ev (‖bring t t - bring t s‖ ≤ Z t / cost ^ 90) := by
    by_cases st : Ev (s ≤ t)
    · exact bring_shift ht hs ht st (h.mono fun h => h.1) (.of_forall (.inl le_rfl))
    · exact (bring_shift ht ht hs (by price [st]) (by price []) (h.mono fun h => h.2)).mono
        fun g => (norm_sub_rev ..).le.trans g
  have e : Ev (‖crest t‖ ≤ ‖bring t t - bring t s‖ + ‖bring t s‖) :=
    .of_forall (by intro; rw [←bring_self t]; exact norm_le_norm_sub_add ..)
  have v : Ev (‖bring t s‖ ≤ Z t / cost ^ 90) := by
    unfold bring
    wprice [carry ht hs h, p]
  price [g, e, v]

theorem crest_bound (ht : Ev (t ∈ heart)) :
    Ev (‖crest t‖ ≤ Z t / cost ^ 60) := by
  have hi : Ev (anchor ≤ t ∧ t ≤ lip) := ht
  rcases ev_or.mp drives.endpoint with e | e
  · exact bring_home ht anchor_mem (by price [crest_anchor]) (by price [hi, e])
  · refine bring_home ht term_mem ?_ (by price [hi])
    have p : Ev (‖crest tT‖ ≤ ‖crest tT - peak tT q‖ + ‖peak tT q‖) :=
      .of_forall (norm_le_norm_sub_add ..)
    price [p, crest_track (heart_ext term_mem), e]

theorem paid : Ev (T ≤ cost ^ 120 * fee) := by
  refine settle fun t => ?_
  by_cases h : Ev (fold t ∈ Set.Ioo anchor lip)
  · have hf : Ev (fold t ∈ heart) := h.mono fun h => ⟨h.1.le, h.2.le⟩
    have e : Ev (wnorm 1 (atTime q (fold t)) = wnorm 1 (atTime q t) ∧
        Z (fold t) = Z t) := .of_forall (by
          intro; rw [periodic_fold (atTime_per q), Z, periodic_fold shawl_per]; exact ⟨rfl, rfl⟩)
    price [recover hf (crest_bound hf), e]
  · price [q_tail (ev_not.mpr h)]

theorem bound : Ev (∀ t, tab t ≤ cost ^ 120 * fee) :=
  ev_forall.mpr fun t => (paid.and (tab_le t)).mono fun h => h.2.trans h.1

/-! ### Reading accuracy -/

private theorem discounted (hs : Ev (s ∈ Set.Icc anchor tT)) :
    Ev (‖spool.discount s‖ * Z s ≤ cost ^ 121 * fee) := by
  have hk : Ev (s ∈ heart) :=
    (hs.and term_mem).mono fun h => ⟨h.1.1, h.1.2.trans h.2.2⟩
  have d := discount_decay (show Ev (-100 * L ≤ s) from by price [hs.mono fun h => h.1])
  price [paid, d, shawl_pre (heart_ext hk) (hs.mono fun h => h.2)]

private theorem accuracy (hs : Ev (s ∈ Set.Icc anchor tT)) :
    Ev (DifferentiableAt ℝ (bring 0) s ∧
      ‖deriv (bring 0) s - spool.discount s (pipe s G)‖ ≤ fee / cost ^ 99000 * toll s) := by
  have hk : Ev (s ∈ heart) :=
    (hs.and term_mem).mono fun h => ⟨h.1.1, h.1.2.trans h.2.2⟩
  have h := crest_rate (heart_ext hk)
  have b : Ev (‖spool.discount s (rate s - pipe s G)‖ ≤ fee / cost ^ 99000 * toll s) := by
    unfold rate
    wprice [h.mono fun h => h.2, discounted hs, toll_ge s]
  filter_upwards [h, b] with _ h b
  have d := bring_deriv 0 s h.1
  exact ⟨d.differentiableAt, by rwa [d.deriv, sub_zero, ← map_sub]⟩

theorem reading : Ev (‖spool.discount tT (peak tT q) - token G‖ ≤ fee / cost ^ 90000) := by
  have hat := term_mem.mono fun h => h.1
  have h : Ev (‖bring 0 tT - bring 0 anchor - token G‖ ≤
      fee / cost ^ 99000 * ∫ s in anchor..tT, toll s) := by
    have v : Ev (∀ s ∈ Set.Icc anchor tT, DifferentiableAt ℝ (bring 0) s ∧
        ‖deriv (bring 0) s - spool.discount s (pipe s G)‖ ≤ fee / cost ^ 99000 * toll s) :=
      ev_forall.mpr fun _ => ev_imp.mpr accuracy
    filter_upwards [RackOK.fits, temp_G.fits, toll_cont, hat, v] with _ h hg hc hat v
    exact deviate (continuous_token h hg) hc hat v
  have a := discounted (s := anchor) (hat.mono fun h => ⟨le_rfl, h⟩)
  have t := discounted (s := tT) (hat.mono fun h => ⟨h, le_rfl⟩)
  have e : Ev (‖spool.discount tT (peak tT q) - token G‖ =
      ‖(bring 0 tT - bring 0 anchor - token G) + spool.discount anchor (crest anchor) -
        spool.discount tT (crest tT - peak tT q)‖) :=
    .of_forall (by intro; rw [map_sub]; simp only [bring, sub_zero]; congr 1; abel)
  wprice [e, h, toll_total anchor_mem term_mem hat, crest_anchor,
    crest_track (heart_ext term_mem), a, t]
end

theorem provide : BalanceAPI where
  bound {_ _ q' G' fee'} h :=
    letI : Trial := ⟨q', G', fee'⟩
    letI : Plays := ⟨h⟩
    bound
  reading {_ _ q' G' fee'} h :=
    letI : Trial := ⟨q', G', fee'⟩
    letI : Plays := ⟨h⟩
    reading

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Energy.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Energy
