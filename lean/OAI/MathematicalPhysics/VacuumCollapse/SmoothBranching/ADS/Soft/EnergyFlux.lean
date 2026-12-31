module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Triad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPISign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathAtomic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRecovery

/-!
# Weighted evolution: setup and boundary pairing

Sections: Bank, Weak, Flux.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Carry common hypotheses through this internal argument

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped RM.Wprice Ultra.Auction

/-!
## Bank: Setup for the soft energy argument

For the long reversal. We give

 * the target (`BalanceAPI`),
 * the weight `shawl` (= m · W),
 * common estimates on the margin about the active slab,
 * budgets and a reduction to pointwise estimates relative to an
   a posteriori supremum.
-/

section
open Ultra RM Micro Years Wave.WStable Action MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped Years.TimePrice Bay Action.KitPrice

section
variable [HPeriod] {I : Type} {b : Budget} {x : Hy (CField I)} {r : Hy ℝ} {s : ℝ}

theorem otemp (h : OBall b (full s) x r) (hs : 1 ≤ s) : OBall b (temp 1) x r := by
  obtain ⟨u, h, g⟩ := h
  exact ⟨u, h.mono fun k => k.wmono ((temp_le_full zero_le_one).trans (full.mono hs)), g⟩

theorem oone (h : OBall b (temp 1) x r) : OBall b 1 x r := by
  obtain ⟨u, h, g⟩ := h
  exact ⟨u, h.mono fun k => k.wmono (temp.one_le zero_le_one), g⟩

end

section
open intervalIntegral

/-- Sliding a window integral over [a, b]. -/
private theorem window_integral {a b D : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hd : 0 ≤ D) (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    let w := fun t => ∫ u in (t - D)..(t + D), f u
    Continuous w ∧ (∫ t in a..b, w t) ≤ 2 * D * ∫ t in (a - D)..(b + D), f t := by
  intro w
  let F := fun t => ∫ u in (a - D)..t, f u
  have hw : w = fun t => F (t + D) - F (t + -D) :=
    funext fun _ => (integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have hc : Continuous F := continuous_primitive hf.intervalIntegrable _
  have ht (d : ℝ) : Continuous (fun t => F (t + d)) := hc.comp (continuous_id.add continuous_const)
  rw [hw]
  refine ⟨(ht _).sub (ht _), ?_⟩
  rw [integral_sub ((ht _).intervalIntegrable _ _) ((ht _).intervalIntegrable _ _),
    integral_comp_add_right, integral_comp_add_right,
    ← integral_interval_sub_left (hc.intervalIntegrable (a-D) (b+D))
      (hc.intervalIntegrable _ (a+D)),
    sub_right_comm, ← sub_eq_add_neg a, ← sub_eq_add_neg b,
    integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h : (∫ x in (b-D)..(b+D), F x) ≤ ∫ _x in (b-D)..(b+D), F (b+D) :=
    integral_mono_on (by linarith) (hc.intervalIntegrable _ _) intervalIntegrable_const
      fun x hx => integral_mono_interval le_rfl (by linarith [hx.1]) hx.2
        (Filter.Eventually.of_forall hp) (hf.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, show b+D-(b-D)=2*D by ring] at h
  exact le_trans (sub_le_self _ (integral_nonneg (by linarith) fun x hx =>
    integral_nonneg_of_forall hx.1 hp)) h

end

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem primitive_deriv [CompleteSpace V] {f : ℝ → V} (cf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun t => ∫ s in a..t, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable ..)
    (cf.stronglyMeasurableAtFilter ..) cf.continuousAt

/-- Displacement from a prescribed motion is charged to a scalar bill. -/
theorem deviate [CompleteSpace V] {x f : ℝ → V} {a b C : ℝ} {r : ℝ → ℝ}
    (cf : Continuous f) (cr : Continuous r) (hab : a ≤ b)
    (hv : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ x t ∧ ‖deriv x t - f t‖ ≤ C * r t) :
    ‖x b - x a - ∫ t in a..b, f t‖ ≤ C * ∫ t in a..b, r t := by
  let F := fun t => x t - x a - ∫ s in a..t, f s
  have d t (h : t ∈ Set.Icc a b) : HasDerivAt F (deriv x t - f t) t :=
    ((hv t h).1.hasDerivAt.sub_const _).sub (primitive_deriv cf _ _)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := a) (b := b) (f := F) (f' := fun t => deriv x t - f t)
    (B := fun t => C * ∫ s in a..t, r s) (B' := fun t => C * r t)
    (fun t h => (d t h).continuousAt.continuousWithinAt)
    (fun t h => (d t (Set.Ico_subset_Icc_self h)).hasDerivWithinAt)
    (by simp [F]) (fun t => (primitive_deriv cr _ _).const_mul _)
    (fun t h => (hv t (Set.Ico_subset_Icc_self h)).2) ⟨hab, le_rfl⟩

theorem movement [CompleteSpace V] {x : ℝ → V} {a b C : ℝ} {r : ℝ → ℝ}
    (cr : Continuous r) (hab : a ≤ b)
    (hv : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ x t ∧ ‖deriv x t‖ ≤ C * r t) :
    ‖x b - x a‖ ≤ C * ∫ t in a..b, r t := by
  simpa using deviate (x := x) (C := C) (f := fun _ => 0) continuous_const cr hab
    (by simpa using hv)

private theorem movement_scalar {x : ℝ → ℝ} {a b C : ℝ} {r : ℝ → ℝ}
    (cr : Continuous r) (hab : a ≤ b)
    (hv : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ x t ∧ deriv x t ≤ C * r t) :
    x b - x a ≤ C * ∫ t in a..b, r t := by
  let F := fun t => x t - C * ∫ s in a..t, r s
  have d t (h : t ∈ Set.Icc a b) : HasDerivAt F (deriv x t - C * r t) t :=
    (hv t h).1.hasDerivAt.sub ((primitive_deriv cr _ _).const_mul _)
  have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t h => (d t h).continuousAt.continuousWithinAt)
    (fun t h => (d t (interior_subset h)).hasDerivWithinAt)
    (fun t h => sub_nonpos.mpr (hv t (interior_subset h)).2) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp [F] at h
  linarith
end

variable [Request] [Design]

/-- Margin on the left of the slab, where energy integrals start. -/
def anchor [Moment] : ℝ := -5 * L

/-- Energy weight. -/
def shawl [Moment] [Tempo] [Horizon] (t : ℝ) : ℝ := m * W t

section
variable [Scene] [Pace] [Kit] [Dial] [Rack]

section
variable [UIdx]

/-- Ultra coordinate. -/
def peak (t : ℝ) (x : Wave) : Dial.V := spool.L t (audible t x)

/-- Ultra component of a source. -/
def pipe (t : ℝ) (x : Wave) : Dial.V :=
  spool.L t (-Tune.J (audible t x))

/-- Integrated reading of the source. -/
def token [Horizon] (x : Wave) : Dial.V :=
  ∫ t in anchor..tT, spool.discount t (pipe t x)

end

structure Driven [Span] (q G : Hy Wave) (fee : Hy ℝ) : Prop where
  score : Score 0.3 q
  boot : Bootstrap q
  source : Full G
  coarse_source : OBall coarse (full 7) G 1
  cone : Ev (InCone 0.4 G)
  equation : Weak (opPi q - G)
  fee_range : Ev (m ≤ fee ∧ fee ≤ 1)
  charge : Ev (calories G ≤ fee)
  endpoint : Ev (tT = 10 * L ∨ shawl tT * ‖peak tT q‖ ≤ fee)

/-- Stability and reading formula for the driven wave. -/
class BalanceAPI : Prop where
  bound [Span] [GoodSpan] {q G : Hy Wave} {fee : Hy ℝ} :
    Driven q G fee → Ev (∀ t, shawl t * wnorm 1 (atTime q t) ≤ cost ^ 120 * fee)
  reading [Span] [GoodSpan] {q G : Hy Wave} {fee : Hy ℝ} :
    Driven q G fee →
      Ev (‖spool.discount tT (peak tT q) - token G‖ ≤ fee / cost ^ 90000)

end

section
variable [Moment] [Tempo] [Horizon]

theorem shawl_pos (t : ℝ) : 0 < shawl t := mul_pos m_pos (W_pos t)

theorem shawl_per : Function.Periodic shawl Period.len := by
  rw [len_eq]
  intro t
  rw [shawl, W_periodic t, shawl]

theorem shawl_mark (i : Pane) : shawl (mark i) = wgt i := rfl
end

namespace Energy

section
variable [Moment]

/-- Right margin, just beyond `hearth`. -/
def lip [Horizon] : ℝ := tT + 3.5 * L

def heart [Horizon] : Set ℝ := Set.Icc anchor lip

def heart' [Horizon] : Set ℝ := Set.Icc (-6 * L) (tT + 4 * L)

/-- Radius of local estimates. -/
def halo : ℝ := d^(-3 : ℝ)

abbrev swell [Tempo] (t : ℝ) := Real.exp (g * sigma * t)

end

variable [Scene]

namespace Bank
attribute [scoped price_def] halo anchor lip
attribute [scoped price_rule shawl] shawl_pos
variable [Pace] [Timing]

@[scoped price_rule Tempo.sigma 0]
theorem tempo_rate : Ev (M ^ (1.0001 : ℝ) ≤ sigma ∧ sigma ≤ M ^ (0.9999 : ℝ)) :=
  Timing.rates.mono fun h => ⟨h.1, h.2.1⟩

@[scoped price_rule Tempo.g 0]
theorem rate : Ev (0.89 < g ∧ g < 0.954) :=
  Timing.rates.mono fun h => h.2.2

attribute [scoped price_rule Horizon.tT 0] Timing.tT_bounds
end Bank

open scoped Bank

variable [Sparse] [Pace] [Timing] [Span] [GoodSpan] {t s : Hy ℝ}

/-! ### Intervals -/

theorem heart_ext (ht : Ev (t ∈ heart)) : Ev (t ∈ heart') := by
  change Ev (_ ≤ t ∧ t ≤ _) at ht ⊢
  price [ht]

theorem halo_heart (ht : Ev (t ∈ heart)) (hs : Ev (|s - t| ≤ halo)) : Ev (s ∈ heart') := by
  change Ev (_ ≤ t ∧ t ≤ _) at ht
  change Ev (_ ≤ s ∧ s ≤ _)
  price [ht, hs, show Ev (halo ≤ L / 2) from by price []]

theorem anchor_mem : Ev (anchor ∈ heart) := by
  change Ev (_ ≤ anchor ∧ anchor ≤ _)
  price []

theorem term_mem : Ev (tT ∈ heart) := by
  change Ev (_ ≤ tT ∧ tT ≤ _)
  price []

theorem heart_size (ht : Ev (t ∈ heart')) : Ev (|t| ≤ M ^ (-1.0015 : ℝ)) := by
  change Ev (_ ≤ t ∧ t ≤ _) at ht
  price [ht]

theorem fits [Dial] [Rack] [RackOK] (ht : Ev (t ∈ heart')) : Ev (spool.FitsAt t) := by
  exact (RackOK.fits.and (show Ev (|t| ≤ m⁻¹) from by price [heart_size ht])).mono
    fun h => h.1.point h.2

theorem heart_width : Ev (tT + 10 * L ≤ Period.len / 4 ∧
    sigma * (tT + 10 * L) ≤ cost) := by
  have h := GoodSpan.timeOK
  unfold TimeOK fullT at h
  price [length_bounds, h]

/-! ### Weight -/

theorem shawl_le (t : Hy ℝ) : Ev (shawl t ≤ 2) := by
  unfold shawl
  price [Timing.mu_lower t, show Ev (W t ≤ (mu t)⁻¹) from .of_forall (W_le _)]

theorem shawl_drift (h : Ev (arc t s ≤ d ^ (-4 : ℝ))) : Ev (shawl t ≤ 2 * shawl s) := by
  have hf : Ev (|foldTime (t-s)| ≤ d^(-4 : ℝ)) := h
  unfold shawl
  price [(Timing.drift t s hf).mono fun h => h.2.2.2.1]

theorem shawl_cont : Ev (Continuous shawl) :=
  Timing.smooth.mono fun h => continuous_const.mul h.2.2.2.1.continuous

theorem heart_fold (ht : Ev (t ∈ heart')) : Ev (foldTime t = t) :=
  (show Ev (|t| < Yperiod / 2) from by price [Yperiod_bounds, heart_size ht]).mono
    fun h => foldTime_eq h

theorem heart_drop (ht : Ev (t ∈ heart')) :
    Ev (dropOff t = d⁻¹ * Ramp.step ((t - tT) / L)) := by
  filter_upwards [ht, heart_fold ht] with _ ht hf
  have h : (t - tT) / L - 4 ≤ 0 :=
    sub_nonpos.mpr ((div_le_iff₀ L_pos).mpr (by linarith only [ht.2]))
  rw [dropOff, hf, dropLine, Ramp.step_zero h, sub_zero]

theorem heart_slow (ht : Ev (t ∈ heart')) :
    Ev (|sigma * t - slow t| ≤ d) := by
  by_cases hp : Ev (0 ≤ t)
  · filter_upwards [ht, heart_fold ht, hp] with _ ht hf hp
    rw [slow, hf, slowLine_eq (by linarith only [hp, L_pos]) (by linarith only [ht.2, L_pos]),
      sub_self, abs_zero]
    exact d_pos.le
  · suffices h : Ev (|sigma * t - slowLine t| ≤ d) by
      filter_upwards [heart_fold ht, h] with _ hf h using by rwa [slow, hf]
    have hl := ht.mono fun h => h.1
    have hs : sigma * t ≺ d := by price [hp, hl]
    unfold slowLine
    price [hs]

private theorem exp_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem shawl_swell (ht : Ev (t ∈ heart')) (hs : Ev (s ∈ heart')) (hst : Ev (s ≤ t)) :
    Ev (shawl t * swell (t - s) ≤ 2 * shawl s) := by
  have dmono : Ev (dropOff s ≤ dropOff t) := by
    filter_upwards [heart_drop ht, heart_drop hs, hst] with _ ht hs hst
    rw [hs, ht]
    exact mul_le_mul_of_nonneg_left
      (Ramp.step_mono (div_le_div_of_nonneg_right (by gcongr) L_pos.le))
      (inv_pos.mpr d_pos).le
  have he (x : Hy ℝ) (hx : Ev (x ∈ heart')) : Ev (|g * (sigma * x - slow x)| ≤ Real.log 2 / 2) :=
    by price [heart_slow hx, exp_two]
  unfold shawl W mu
  price [he t ht, he s hs, dmono]

theorem shawl_pre (ht : Ev (t ∈ heart')) (hp : Ev (t ≤ tT)) :
    Ev (1/2 ≤ shawl t * swell t ∧ shawl t * swell t ≤ 2) := by
  have hz : Ev (dropOff t = 0) := by
    filter_upwards [heart_fold ht, hp] with _ hf hp
    rw [dropOff, hf, dropLine_zero (.inl hp)]
  have he : Ev (|g * (sigma * t - slow t)| ≤ Real.log 2) := by price [heart_slow ht, exp_two]
  unfold shawl W mu
  price [hz, he]

theorem anchor_shawl : Ev (1/2 ≤ shawl anchor) :=
  let h := shawl_pre (heart_ext anchor_mem) (by price [])
  let g₀ : Ev (swell anchor ≤ 1) := by price []
  by price [g₀, h]

/-! ### A posteriori credit -/

class Trial where
  q [UIdx] : Wave
  G [UIdx] : Wave
  fee [UIdx] : ℝ

export Trial (q G fee)

variable [Trial] [Kit] [Dial] [Rack]

class Plays : Prop where
  drives : Driven q G fee

export Plays (drives)

section
variable [UIdx]

def E : Wave := opPi q - G

/-- Unweighted source density. -/
def food (t : ℝ) : ℝ := wnorm 1 (atTime G t)

def tab (t : ℝ) : ℝ := shawl t * wnorm 1 (atTime q t)

def T : ℝ := max (cost ^ 120 * fee) (⨆ t, tab t)

/-- Pointwise bill. -/
def Z (t : ℝ) : ℝ := T / shawl t

/-- Rate of expenditure; small on average. -/
def tax (t : ℝ) : ℝ := sigma + cost ^ 100 * (food t / T)

/-- A rate allowing also expenditure on the halo. -/
def toll (t : ℝ) : ℝ := tax t + (∫ u in (t - halo)..(t + halo), tax u)
end

variable [Plays]

namespace Bank

@[scoped price_rule Trial.fee 0]
theorem fee_range : Ev (m ≤ fee ∧ fee ≤ 1) := drives.fee_range

@[scoped price_rule T 0]
theorem T_ge : Ev (cost^120 * fee ≤ T) := .of_forall (le_max_left ..)

theorem food_nonneg [UIdx] (t : ℝ) : 0 ≤ food t := wnorm_nonneg ..

attribute [scoped price_def] Z
end Bank

theorem Z_pos (t : Hy ℝ) : Ev (0 < Z t) := by price []

theorem Z_drift (h : Ev (arc t s ≤ d ^ (-4 : ℝ))) : Ev (Z s ≤ 2 * Z t) := by
  price [shawl_drift h]

theorem Z_anchor (t : Hy ℝ) : Ev (Z anchor ≤ 4 * Z t) := by
  have h : Ev (shawl t ≤ 4 * shawl anchor) := by price [anchor_shawl, shawl_le t]
  price [h]

theorem Z_forward (ht : Ev (t ∈ heart')) (hs : Ev (s ∈ heart')) (hst : Ev (s ≤ t)) :
    Ev (Z s ≤ 2 * Z t ∧ swell (t - s) * Z s ≤ 2 * Z t) := by
  have h : Ev (1 ≤ swell (t - s)) := by price [hst]
  price [shawl_swell ht hs hst, h]

theorem Z_floor (t : Hy ℝ) : 1 ≲[coarse] Z t := by price [shawl_le t]

theorem tax_ge (t : Hy ℝ) : Ev (sigma ≤ tax t) := by
  unfold tax
  price [show Ev (0 ≤ food t) from .of_forall (Bank.food_nonneg _)]

theorem temp_q : OBall coarse (temp 1) q 1 := otemp drives.score.bound (by norm_num)
theorem temp_G : OBall coarse (temp 1) G 1 := otemp drives.coarse_source (by norm_num)

variable [TimeAPI]

theorem food_bill (t : Hy ℝ) :
    Ev (Ball 1 (atTime G t) ((tax t * Z t) / cost ^ 99)) := by
  unfold tax food
  wprice [temp_G.fits.mono fun h => fits_atTime_one h t, shawl_le t]

private theorem tab_max :
    Ev (∃ t, ∀ s, tab s ≤ tab t) := by
  filter_upwards [temp_q.fits, shawl_cont] with _ h hc
  have c : Continuous tab := hc.mul (continuous_wnorm_atTime_one h)
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show -(Period.len/2) ≤ Period.len/2 from by
      linarith only [Period.len_pos])) c.continuousOn
  have p : Function.Periodic tab Period.len := shawl_per.mul ((atTime_per q).comp _)
  exact ⟨t, fun s => by rw [←periodic_fold p s]; exact ht (abs_le.mp (fold_bound s))⟩

theorem tab_le (t : Hy ℝ) : Ev (tab t ≤ T) := by
  filter_upwards [tab_max] with _ h
  obtain ⟨x, h⟩ := h
  have g : BddAbove (Set.range tab) := ⟨_, Set.forall_mem_range.mpr h⟩
  exact le_trans (le_ciSup g t) (le_max_right ..)

theorem q_bill (t : Hy ℝ) : Ev (Ball 1 (atTime q t) (Z t)) := by
  filter_upwards [tab_le t, temp_q.fits] with _ h ht
  exact (fits_atTime_one ht t).self.mono
    ((le_div_iff₀' (shawl_pos _)).mpr h)

/-- If pointwise debt is everywhere much less than available,
the input fee bounds the total debt. -/
theorem settle (h : ∀ t : Hy ℝ, wnorm 1 (atTime q t) ≺ Z t) :
    Ev (T ≤ cost ^ 120 * fee) := by
  obtain ⟨t, ht⟩ := ev_exists.mp tab_max
  have hs : Ev (T ≤ cost ^ 120 * fee ∨ T ≤ tab t) := by
    filter_upwards [ht] with _ h
    unfold T
    rcases max_choice (cost ^ 120 * fee) (⨆ t, tab t) with h'|h'
    · exact .inl h'.le
    · exact .inr (h'.le.trans (ciSup_le h))
  unfold tab at hs
  price [h t, hs]

section Tails

variable [GalaxyAPI] [PaneAPI] [RoughAPI]

private theorem pane_exterior (ht : Ev (fold t ∉ Set.Ioo anchor lip)) :
    Ev (foldTime (mark (paneAt t)) ∉ hearth) := by
  have g : Ev (2 < L ∧ tT + 10 * L < Period.len / 2 ∧ 0 ≤ tT) := by price [length_bounds]
  filter_upwards [ht, g] with _ ht g
  change fold (mark (paneAt t)) ∉ hearth
  rw [fold_mark]
  intro h
  set s := mark (paneAt t)
  have h₁ : |fold (t - s)| ≤ 1 := arc_paneAt t
  obtain ⟨gl, ge, gp⟩ := g
  obtain ⟨ha, hb⟩ : -4 * L ≤ s ∧ s ≤ tT + 3 * L := h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h₁
  have hf : fold t = fold (t - s) + s := by
    have f : |fold (t - s) + s| < Period.len / 2 :=
      abs_lt.mpr ⟨by linarith only [gl, ge, gp, ha, h₁], by linarith only [gl, ge, hb, h₂]⟩
    simpa only [fold_fold_add, sub_add_cancel] using fold_self f
  apply ht
  rw [hf, anchor, lip]
  exact ⟨by linarith only [gl, ha, h₁], by linarith only [gl, hb, h₂]⟩

theorem q_tail (ht : Ev (fold t ∉ Set.Ioo anchor lip)) :
    wnorm 1 (atTime q t) ≺[coarse] Z t := by
  let p : Hy ℝ := mark (paneAt t)
  have hb : OBall coarse (temp 1) (shawl p • q) 1 := by
    wprice [temp_q, shawl_le p]
  have he : Moot (pane (paneAt t) (shawl p • q)) := by
    refine (drives.boot.tails _ (pane_exterior ht)).congr (.of_forall ?_)
    intro
    exact (LinearMap.map_smul_of_tower _ (shawl p) q).symm
  have hw : Ev (wnorm 1 (atTime (shawl p • q) t) = |shawl p| * wnorm 1 (atTime q t)) := by
    filter_upwards [temp_q.fits] with _ h
    rw [LinearMap.map_smul_of_tower, Pi.smul_apply, wnorm_rsmul (fits_atTime_one h t)]
  have ha : Ev (arc t p ≤ 1) := .of_forall (arc_paneAt _)
  have hd : Ev (shawl t ≤ 2 * shawl p) := shawl_drift (by price [ha])
  price [hw, slice_moot_pane hb he, hd]

theorem q_anchor : wnorm 1 (atTime q anchor) ≺[coarse] Z anchor := by
  apply q_tail
  have hf : Ev (fold anchor = anchor) := heart_fold (heart_ext anchor_mem)
  exact hf.mono fun h => h.symm ▸ Set.left_notMem_Ioo

end Tails

/-! ### Integrated expenditure -/

open intervalIntegral

theorem food_cont : Ev (Continuous food) :=
  temp_G.fits.mono fun h => continuous_wnorm_atTime_one h

theorem tax_cont : Ev (Continuous tax) :=
  food_cont.mono fun h => continuous_const.add (continuous_const.mul (h.div_const _))

theorem tax_pos : Ev (∀ t, 0 < tax t) := ev_forall.mpr fun t => by price [tax_ge t]

theorem halo_pos : Ev (0 < halo) := by price []

theorem toll_ge (t : Hy ℝ) : Ev (sigma ≤ tax t ∧ tax t ≤ toll t) := by
  filter_upwards [tax_ge t, tax_pos, halo_pos] with _ ht hp hd
  exact ⟨ht, le_add_of_nonneg_right (integral_nonneg_of_forall
    (by linarith only [hd]) fun x => (hp x).le)⟩

theorem toll_pos : Ev (∀ t, 0 < toll t) :=
  ev_forall.mpr fun t => by price [toll_ge t]

theorem toll_cont : Ev (Continuous toll) := by
  filter_upwards [tax_pos, tax_cont, halo_pos] with _ hp hc hd
  exact hc.add (window_integral (le_refl (0 : ℝ)) hd.le hc fun x => (hp x).le).1

private theorem integral_tax (ha : Ev (-6 * L ≤ s)) (hb : Ev (t ≤ tT + 4 * L)) (h : Ev (s ≤ t)) :
    Ev ((∫ u in s..t, tax u) ≤ 2 * cost) := by
  have hf : Ev ((∫ u in s..t, food u) ≤ fee) := by
    have hw : Ev (t ≤ s + Period.len) := by price [ha, hb, heart_width]
    filter_upwards [hw, h, temp_G.fits, food_cont, drives.charge] with _ hw h hg hc hp
    rw [calories_eq hg s] at hp
    exact le_trans (integral_mono_interval le_rfl h hw
      (.of_forall fun u => Bank.food_nonneg u) (hc.intervalIntegrable ..)) hp
  have he : Ev ((∫ u in s..t, tax u) = (t-s)*sigma +
      cost^100 * ((∫ u in s..t, food u) / T)) := by
    filter_upwards [food_cont] with _ hc
    unfold tax
    rw [integral_add intervalIntegrable_const (((hc.intervalIntegrable ..).div_const _).const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div]
  have hl : Ev (t-s ≤ tT + 10 * L) := by price [ha, hb]
  have hm : Ev ((t-s)*sigma ≤ cost) := by price [hl, heart_width.mono (fun h => h.2)]
  have hk : Ev (cost^100 * ((∫ u in s..t, food u) / T) ≤ cost) := by price [hf]
  price [hm, hk, he]

theorem toll_total (hs : Ev (s ∈ heart)) (ht : Ev (t ∈ heart)) (h : Ev (s ≤ t)) :
    Ev ((∫ u in s..t, toll u) ≤ cost ^ 2) := by
  have hx := integral_tax ((heart_ext hs).mono fun h => h.1)
    ((heart_ext ht).mono fun h => h.2) h
  have ha : Ev (s - halo ∈ heart') := halo_heart hs (by price [])
  have hb : Ev (t + halo ∈ heart') := halo_heart ht (by price [])
  have hy := integral_tax (ha.mono fun h => h.1) (hb.mono fun h => h.2) (by price [h])
  have hm : Ev (2*cost + 2*halo * (2*cost) ≤ cost ^ 2) := by price []
  filter_upwards [h, hx, hy, hm, halo_pos, tax_cont, tax_pos] with _ h hx hy hm hd hc hp
  have hw := window_integral h hd.le hc fun x => (hp x).le
  unfold toll
  rw [integral_add (hc.intervalIntegrable ..) (hw.1.intervalIntegrable ..)]
  exact (add_le_add hx (hw.2.trans (mul_le_mul_of_nonneg_left hy (by positivity)))).trans hm

theorem toll_window {u : Hy ℝ} (hs : Ev (u - halo ≤ s)) (ht : Ev (t ≤ u + halo))
    (h : Ev (s ≤ t)) :
    Ev ((∫ x in s..t, tax x) ≤ toll u) := by
  filter_upwards [hs, ht, h, tax_pos, tax_cont] with _ hs ht h hp hc
  unfold toll
  exact (integral_mono_interval hs h ht (.of_forall fun x => (hp x).le)
    (hc.intervalIntegrable ..)).trans (le_add_of_nonneg_left (hp u).le)

/-! ### Integrated growth -/

private theorem wealth_deriv [UIdx] (x : ℝ → ℝ) (t s : ℝ) (h : DifferentiableAt ℝ x s) :
    HasDerivAt (fun u => swell (t-u) ^ 2 * x u)
      (swell (t-s)^2 * (deriv x s - 2*g*sigma*x s)) s := by
  have d := (((((hasDerivAt_id' s).const_sub t).const_mul (g*sigma)).exp.pow 2).mul
    h.hasDerivAt)
  convert! d using 1
  dsimp [swell]
  ring

/-- Upper control of a scalar energy: it may grow forward at
    twice the nominal growth rate, modulo a small billed error.
    The forward bill grows enough to cover this. -/
theorem wealth {k : Hy (ℝ → ℝ)}
    (ha : Ev (k anchor ≤ Z anchor ^ 2 / cost ^ 90))
    (hd : ∀ s : Hy ℝ, Ev (s ∈ heart) →
      Ev (DifferentiableAt ℝ k s ∧
        deriv k s - 2*g*sigma*k s ≤ Z s ^ 2 * toll s / cost ^ 90))
    (ht : Ev (t ∈ heart)) :
    Ev (k t ≤ Z t ^ 2 / cost ^ 80) := by
  have hk := heart_ext ht
  have hat := ht.mono fun h => h.1
  let x : Hy (ℝ → ℝ) := fun s => swell (t-s)^2 * k s
  have hv : Ev (∀ s ∈ Set.Icc anchor t, DifferentiableAt ℝ x s ∧
      deriv x s ≤ (Z t ^ 2 / cost ^ 89) * toll s) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
    have hs' : Ev (s ∈ heart) :=
      (hs.and ht).mono fun h => ⟨h.1.1, h.1.2.trans h.2.2⟩
    have hm := hd s hs'
    have hz := Z_forward hk (heart_ext hs') (hs.mono fun h => h.2)
    have hu : Ev (swell (t-s)^2 * (deriv k s - 2*g*sigma*k s) ≤
        (Z t ^ 2 / cost ^ 89) * toll s) := by
      price [hm.mono fun h => h.2, hz.mono fun h => h.2, toll_pos.mono fun h => h s]
    filter_upwards [hm, hu] with _ hm hu
    have d := wealth_deriv k t s hm.1
    exact ⟨d.differentiableAt, d.deriv.le.trans hu⟩
  have hu : Ev (k t - swell (t-anchor)^2 * k anchor ≤
      Z t ^ 2 / cost ^ 89 * ∫ s in anchor..t, toll s) := by
    filter_upwards [toll_cont, hat, hv] with _ hc hat hv
    simpa [x, swell] using movement_scalar hc hat hv
  have hz := (Z_forward hk (heart_ext anchor_mem) hat).mono fun h => h.2
  price [hu, hz, ha, toll_total anchor_mem ht hat]

end Energy
end

/-!
## Weak: Weak expenses

In the long-reversal energy argument we must handle a residual which is
small in the dual of the path norm. We show:

* pointwise smallness at negative spatial order;
* when paired with the wave, smallness of the primitive.

The latter uses the path norm assumed for the wave and the former uses
conic support.

We work with smooth paths. Passage from smooth test pairings to the
sharp-cut primitive will use a modest power allowance at standard-many
scales.
-/

section
open Ultra RM Micro Years Wave.WStable Action MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped Years.TimePrice Bay Action.KitPrice

/-! ## Sharp-cut lemma -/

open Front

namespace Slip
open intervalIntegral

/-- Left of a ramp. -/
def upTo (s h t : ℝ) : ℝ :=
  1 - Ramp.step ((t-s)/h)

theorem cont (s h : ℝ) : ContDiff ℝ 1 (upTo s h) :=
  contDiff_const.sub ((Ramp.step_smooth.of_le (by simp)).comp
    ((contDiff_id.sub contDiff_const).div_const _))

variable {s t h k : ℝ}

theorem one_left (hh : 0 < h) (ht : t ≤ s) : upTo s h t = 1 := by
  rw [upTo, Ramp.step_zero
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hh.le), sub_zero]

theorem zero_right (hh : 0 < h) (ht : s + h ≤ t) : upTo s h t = 0 := by
  rw [upTo, Ramp.step_one ((one_le_div hh).mpr (by linarith)), sub_self]

theorem bound : ‖upTo s h t‖ ≤ 1 := by
  unfold upTo; price [Ramp.step_nonneg ((t-s)/h), Ramp.step_le_one ((t-s)/h)]

theorem slope (hh : 0 < h) : |deriv (upTo s h) t| ≤ Ramp.mass⁻¹ * h⁻¹ := by
  let x := (t-s)/h
  have hr : Ramp.root x ^ 2 ≤ Ramp.mass⁻¹ := by
    rw [Ramp.root, div_pow, Real.sq_sqrt Ramp.mass_pos.le, Ramp.bump]
    price [Real.smoothTransition.nonneg x, Real.smoothTransition.nonneg (1-x),
      Real.smoothTransition.le_one x, Real.smoothTransition.le_one (1-x), Ramp.mass_pos]
  have d : HasDerivAt (upTo s h) (-(Ramp.root x ^ 2 * (1/h))) t :=
    ((Ramp.step_deriv x).comp t (((hasDerivAt_id' t).sub_const s).div_const h)).const_sub _
  rw [d.deriv]
  price [hh, hr]

private theorem on_span {l r a b : ℝ} (ha : l ≤ a) (hb : b ≤ r) (h : a ≤ b)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} (cf : Continuous f)
    (hz : ∀ x ∈ Set.Icc l r, x < a ∨ b < x → f x = 0) :
    (∫ x in l..r, f x) = ∫ x in a..b, f x := by
  have hl : (∫ x in l..a, f x) = ∫ _x in l..a, (0 : F) := by
    apply integral_congr_uIoo
    rw [Set.uIoo_of_le ha]
    intro x hx
    exact hz x ⟨hx.1.le, hx.2.le.trans (h.trans hb)⟩ (.inl hx.2)
  have hr : (∫ x in b..r, f x) = ∫ _x in b..r, (0 : F) := by
    apply integral_congr_uIoo
    rw [Set.uIoo_of_le hb]
    intro x hx
    exact hz x ⟨ha.trans (h.trans hx.1.le), hx.2.le⟩ (.inr hx.1)
  rw [← integral_add_adjacent_intervals (cf.intervalIntegrable _ b) (cf.intervalIntegrable ..),
      ← integral_add_adjacent_intervals (cf.intervalIntegrable _ a) (cf.intervalIntegrable ..),
      hl, hr]
  simp

variable [TimeAPI]

private lemma center [Period] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (pf : Function.Periodic f Period.len) (cf : Continuous f) :
    (∫ x, f x ∂timeVol) = ∫ x in -(Period.len/2)..(Period.len/2), f x := by
  rw [← time_integral pf ((memLp_timeVol cf).integrable le_rfl) (-(Period.len/2))]
  ring_nf

private theorem lp_est [Period] {f : ℝ → ℂ} {a b C : ℝ}
    (ha : -(Period.len/2) ≤ a) (hb : b ≤ Period.len/2) (hab : a ≤ b)
    (pf : Function.Periodic f Period.len) (cf : Continuous f)
    (hh : ∀ x ∈ Set.Icc (-(Period.len/2)) (Period.len/2),
      ‖f x‖ ≤ C ∧ (x<a ∨ b<x → f x = 0)) :
    lpNorm f 2 timeVol ≤ Real.sqrt ((b-a)*C^2) := by
  have cg : Continuous (fun x => ‖f x‖ ^ 2) := cf.norm.pow _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    cf.aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow, center (f := fun x => ‖f x‖ ^ 2) (pf.comp (fun x => ‖x‖ ^ 2)) cg, on_span ha hb hab cg
    (fun x hx h => by simp [(hh x hx).2 h])]
  apply Real.sqrt_le_sqrt
  have h : (∫ x in a..b, ‖f x‖ ^ 2) ≤ ∫ _x in a..b, C ^ 2 :=
    integral_mono_on hab (cg.intervalIntegrable ..) intervalIntegrable_const
      fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hh x ⟨ha.trans hx.1, hx.2.trans hb⟩).1 _
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

open scoped Topology

variable [Request] [Design]

section
variable [Moment]

private theorem wrap {a b C : ℝ} {f : ℝ → ℝ} (cf : ContDiff ℝ 1 f)
    (ha : -(Period.len/4) ≤ a) (hb : b ≤ Period.len/4) (hab : a ≤ b)
    (hf : ∀ t, t ≤ a ∨ b ≤ t → f t = 0)
    (h : ∀ t, |f t| ≤ 2) (hd : ∀ t, |deriv f t| ≤ C) :
    ∃ w : ℝ → ℝ, Function.Periodic w Period.len ∧ ContDiff ℝ 1 w ∧
      (∀ x ∈ Set.Icc (-(Period.len/2)) (Period.len/2), w x = f x) ∧
      timeCost 1 (fun x => w x) ≤ Real.sqrt (2 * (b-a) * (2 + C)) := by
  let w := fun x => f (fold x)
  have hw (x : ℝ) (hx : |x| < 3*Period.len/4) : w x = f x :=
    fold_support f (fun t h => hf t (h.imp (fun h => h.trans ha) (fun h => hb.trans h))) x hx
  have ew (x : ℝ) (hx : |x| ≤ Period.len/2) : w =ᶠ[𝓝 x] f :=
    (continuousAt_id.abs.eventually_lt continuousAt_const
      (hx.trans_lt (by linarith only [Period.len_pos] : Period.len/2 < 3*Period.len/4))).mono
      fun _ h => hw _ h
  have pw : Function.Periodic w Period.len := fold_periodic.comp _
  have cw : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have h : ContDiffAt ℝ 1 w (fold x) :=
      cf.contDiffAt.congr_of_eventuallyEq (ew _ (fold_bound x))
    obtain ⟨n, e⟩ := exists_fold x
    rw [e] at h
    have hc := h.comp (f := fun y => y + n • Period.len) x
      (contDiffAt_id.add contDiffAt_const)
    simpa only [Function.comp_def, (pw.zsmul n _)] using hc
  refine ⟨w, pw, cw, fun x hx => (ew x (abs_le.mpr hx)).self_of_nhds, ?_⟩
  let W := fun x => (w x : ℂ)
  have p : Function.Periodic W Period.len := pw.comp Complex.ofReal
  have c : ContDiff ℝ 1 W := Complex.ofRealCLM.contDiff.comp cw
  have hl : -(Period.len/2) ≤ a := by linarith only [Period.len_pos, ha]
  have hr : b ≤ Period.len/2 := by linarith only [Period.len_pos, hb]
  have h1 : lpNorm W 2 timeVol ≤ Real.sqrt ((b-a)*2^2) := by
    refine lp_est hl hr hab p c.continuous fun x hx => ?_
    dsimp [W]
    rw [(ew x (abs_le.mpr hx)).self_of_nhds, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨h x, fun hz => by rw [hf x (hz.imp le_of_lt le_of_lt), Complex.ofReal_zero]⟩
  have dp : Function.Periodic (deriv W) Period.len := fun t => by
    rw [← deriv_comp_add_const, funext p]
  have h2 : lpNorm (deriv W) 2 timeVol ≤ Real.sqrt ((b-a)*C^2) := by
    refine lp_est hl hr hab dp c.continuous_deriv_one fun x hx => ?_
    have d := (cw.differentiable (by simp) x).hasDerivAt.ofReal_comp
    change HasDerivAt W _ x at d
    rw [d.deriv, (ew x (abs_le.mpr hx)).deriv_eq, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨hd x, fun hz => ?_⟩
    have hz' : f =ᶠ[𝓝 x] fun _ => 0 := hz.elim
      (fun h => (gt_mem_nhds h).mono fun t ht => hf t (.inl (le_of_lt ht)))
      (fun h => (lt_mem_nhds h).mono fun t ht => hf t (.inr (le_of_lt ht)))
    rw [hz'.deriv_eq, deriv_const, Complex.ofReal_zero]
  have hc : 0 ≤ C := (abs_nonneg _).trans (hd 0)
  rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (by norm_num)] at h1
  rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hc] at h2
  rw [timeCost, pathMass, inv_one, max_self, one_mul]
  apply Real.sqrt_le_sqrt
  exact le_trans (mul_le_mul h1 (add_le_add h1 h2)
    (add_nonneg lpNorm_nonneg lpNorm_nonneg) (by positivity))
    (by rw [← mul_add, ← mul_assoc, mul_right_comm _ 2, Real.mul_self_sqrt (by linarith)]
        ring_nf; exact le_rfl)

variable {g : ℝ → ℝ} {c : ℝ}

/-- Testing a scalar against time functions costed in the atom norm. -/
structure Test (g : ℝ → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  cont : Continuous g
  per : Function.Periodic g Period.len
  bound (w : ℝ → ℝ) (p : Function.Periodic w Period.len) (d : ContDiff ℝ 1 w) :
    |∫ t, w t * g t ∂timeVol| ≤ timeCost 1 (fun t => w t) * c

def bar (g : ℝ → ℝ) (s h : ℝ) : ℝ :=
  ∫ t in -(Period.len/2)..(Period.len/2), upTo s h t * g t

private def tariff (length h k : ℝ) : ℝ :=
  Real.sqrt (2 * length * (2 + (Ramp.mass⁻¹ * h⁻¹ + Ramp.mass⁻¹ * k⁻¹)))

private theorem bar_bound (hc : Test g c)
    (ha : -(Period.len/4) ≤ s) (hb : t+h+k ≤ Period.len/4)
    (hst : s ≤ t) (hh : 0 < h) (hk : 0 < k) :
    |bar g s h - bar g t k| ≤ tariff ((t+h+k)-s) h k * c := by
  let f := fun x => upTo s h x - upTo t k x
  have hf x (hx : x ≤ s ∨ t+h+k ≤ x) : f x = 0 := by
    dsimp [f]
    rcases hx with l | r
    · rw [one_left hh l, one_left hk (l.trans hst), sub_self]
    · rw [zero_right hh (by linarith), zero_right hk (by linarith), sub_self]
  have h1 x : |f x| ≤ 2 := (abs_sub _ _).trans
    (by rw [show (2 : ℝ)=1+1 by norm_num]; exact add_le_add bound bound)
  have hd x : |deriv f x| ≤ Ramp.mass⁻¹ * h⁻¹ + Ramp.mass⁻¹ * k⁻¹ := by
    dsimp [f]
    rw [deriv_fun_sub ((cont _ _).differentiable (by simp) x) ((cont _ _).differentiable (by simp) x)]
    exact (abs_sub _ _).trans (add_le_add (slope hh) (slope hk))
  obtain ⟨w, p, d, e, hg⟩ := wrap ((cont _ _).sub (cont _ _))
    ha hb (by linarith) hf h1 hd
  have hw : bar g s h - bar g t k = ∫ x, w x * g x ∂timeVol := by
    unfold bar
    have cont' s h : Continuous (fun x => upTo s h x * g x) :=
      (cont _ _).continuous.mul hc.cont
    rw [← integral_sub ((cont' _ _).intervalIntegrable ..)
      ((cont' _ _).intervalIntegrable ..),
      center (f := fun x => w x * g x) (p.mul hc.per) (d.continuous.mul hc.cont)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith only [Period.len_pos])]
    intro x hx
    dsimp only
    rw [← sub_mul, e x hx]
  rw [hw]
  exact (hc.bound w p d).trans (mul_le_mul_of_nonneg_right hg hc.nonneg)

private def cut (g : ℝ → ℝ) (s : ℝ) :=
  ∫ x in -(Period.len/2)..s, g x

private theorem cut_bound (cg : Continuous g) (ha : -(Period.len/4) ≤ s) (hb : s+h ≤ Period.len/4)
    (hh : 0 < h) {C : ℝ} (hc : ∀ x, |g x| ≤ C) :
    |cut g s - bar g s h| ≤ C * h := by
  let f := fun x => upTo s h x * g x
  have cf : Continuous f := (cont _ _).continuous.mul cg
  have h1 : cut g s = ∫ x in -(Period.len/2)..s, f x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith only [ha, Period.len_pos])]
    intro x hx
    dsimp [f]
    rw [one_left hh hx.2, one_mul]
  have h2 : (∫ x in (s+h)..(Period.len/2), f x) = ∫ _x in (s+h)..(Period.len/2), (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith only [hb, Period.len_pos])]
    intro x hx
    dsimp [f]
    rw [zero_right hh hx.1, zero_mul]
  change |_ - (∫ x in -(Period.len/2)..(Period.len/2), f x)| ≤ _
  rw [abs_sub_comm, h1,
    integral_interval_sub_left (cf.intervalIntegrable ..) (cf.intervalIntegrable ..),
    ← integral_add_adjacent_intervals (cf.intervalIntegrable _ (s+h)) (cf.intervalIntegrable ..),
    h2, intervalIntegral.integral_zero, add_zero]
  have h3 : ∀ x, ‖f x‖ ≤ C := fun x => by
    rw [show f x = upTo s h x * g x from rfl, norm_mul]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg _) bound) (hc x)
  simpa only [add_sub_cancel_left, abs_of_pos hh, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s+h) (fun x _ => h3 x)

end

section

private abbrev gain [Moment] := N ^ (eps/1000)
private abbrev δ [Moment] (n : ℕ) := gain⁻¹ ^ n

variable [Scene] [Sparse] {g : Hy (ℝ → ℝ)} {s t c : Hy ℝ}

private theorem δ_ok (n : ℕ) : Ev (0 < δ n ∧ δ n ≤ 1) := by price []

private theorem to_cut_aux (hg : Ev (Test g c))
    (ha : Ev (-(Period.len/4) ≤ s)) (hb : Ev (s+2 ≤ Period.len/4)) (n : ℕ) :
    bar g s (δ n) - bar g s 1 ≲ gain * c := by
  induction n with
  | zero => simp only [δ, pow_zero]; price []
  | succ n ih =>
    have h : Ev (|bar g s (δ n) - bar g s (δ (n+1))| ≤
        tariff (δ n + δ (n+1)) (δ n) (δ (n+1)) * c) := by
      filter_upwards [hg, ha, hb, δ_ok n, δ_ok (n+1)] with _ hg ha hb hn hn'
      rw [← show s + δ n + δ (n+1) - s = δ n + δ (n+1) by ring]
      exact bar_bound hg ha (by linarith only [hb, hn.2, hn'.2]) le_rfl hn.1 hn'.1
    have hτ : tariff (δ n + δ (n+1)) (δ n) (δ (n+1)) ≲ gain := by
      unfold tariff
      price [δ_ok n, δ_ok (n+1)]
    price [ih, h, hτ]

private theorem to_cut (hg : Ev (Test g c))
    (h : ∀ x : Hy ℝ, g x ≲[coarse] c)
    (ha : Ev (-(Period.len/4) ≤ s)) (hb : Ev (s+2 ≤ Period.len/4)) :
    cut g s - bar g s 1 ≲ gain * c := by
  have he : Ev (∃ x, ∀ t, |g t| ≤ |g x|) := by
    filter_upwards [hg] with _ hg
    obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
      (show -(Period.len/2) ≤ Period.len/2 by linarith only [Period.len_pos])) hg.cont.abs.continuousOn
    exact ⟨x, fun t => by rw [← periodic_fold hg.per t]; exact hx (abs_le.mp (fold_bound t))⟩
  obtain ⟨x, hx⟩ := ev_exists.mp he
  obtain ⟨a, as', hxa⟩ := huge_m.bound_poly_iff.mp (h x)
  obtain ⟨r, hr⟩ := std_zero_iff.mp as'
  obtain ⟨n, hn⟩ := exists_nat_gt (r / (alpha * (eps / 1000)))
  have hn' := (div_lt_iff₀ (mul_pos alpha_pos (div_pos eps_pos (by norm_num)))).mp hn
  have hδ : Ev ((m⁻¹)^r * δ n ≤ 1) := by price [hn']
  have hxr : Ev (|g x| ≤ (m⁻¹)^r * |c|) := by
    filter_upwards [hr, hxa] with _ h₁ h₂ using by rwa [← h₁]
  have hk : |g x| * δ n ≲ c := by price [hxr, hδ]
  have hl : Ev (|cut g s - bar g s (δ n)| ≤ |g x| * δ n) := by
    filter_upwards [hg, hx, ha, hb, δ_ok n] with _ hg hx ha hb hn
    exact cut_bound hg.cont ha (by linarith only [hb, hn.2]) hn.1 hx
  have hq : cut g s - bar g s (δ n) ≲ gain * c := by price [hl, hk]
  rw [show (fun [UIdx] => cut g s - bar g s 1) =
    (fun [UIdx] => (cut g s - bar g s (δ n)) + (bar g s (δ n) - bar g s 1)) by
      funext; rw [sub_add_sub_cancel]]
  price [hq, to_cut_aux hg ha hb n]

theorem primitive (hg : Ev (Test g c)) (h : ∀ x : Hy ℝ, g x ≲[coarse] c)
    (ha : Ev (-(Period.len/4) ≤ s)) (hb : Ev (t+2 ≤ Period.len/4)) (hst : Ev (s ≤ t)) :
    (∫ u in s..t, g u) ≲ N ^ (eps/1000) * c := by
  have hs := to_cut hg h ha (by price [hb, hst])
  have ht := to_cut hg h (by price [ha, hst]) hb
  have he : Ev ((∫ u in s..t, g u) =
      (cut g t - bar g t 1) - (cut g s - bar g s 1) - (bar g s 1 - bar g t 1)) := by
    filter_upwards [hg] with _ hg
    rw [← integral_interval_sub_left (hg.cont.intervalIntegrable (-(Period.len/2)) t)
      (hg.cont.intervalIntegrable _ s)]
    unfold cut
    ring
  have hw : t+1+1-s ≲ Period.len := by price [ha, hb, hst]
  have hτ : tariff (t+1+1-s) 1 1 ≲ gain := by
    unfold tariff
    price [hw, length_bounds]
  have hk : Ev (|bar g s 1 - bar g t 1| ≤ tariff (t+1+1-s) 1 1 * c) := by
    filter_upwards [hg, ha, hb, hst] with _ hg ha hb hst
    exact bar_bound hg ha (by linarith only [hb]) hst zero_lt_one zero_lt_one
  price [he, hs, ht, hτ, hk]

end
end Slip

/-! ## The time coefficient -/

def cJ : COp WaveIx WaveIx :=
  csp fun s _ _ => Complex.I * s.val

def sJ := RM.sp fun s _ => Complex.I * s.val

section
variable [JointAPI]

theorem cJ_sense : cJ = Complex.I • senseOp := by
  rw [cJ, csp_eq, senseOp, csp_eq, cjoint_smul]

theorem slice_cJ [Period] [TimeAPI] (x : Wave) (t : ℝ) :
    atTime (cJ x) t = sJ (atTime x t) :=
  slice_csp (fun s _ => Complex.I * s.val) x t

theorem mbd_cJ (w) : MBd w w cJ 1 := by
  rw [cJ_sense, senseOp_diag]
  have h : MBd w w (MatOp.diag (fun p => p.2.1.val)) 1 := .diag zero_le_one fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, Sense.abs_val, mul_one, one_mul]
  simpa only [Complex.norm_I, mul_one] using h.smul Complex.I

theorem mbd_sJ (w) : MBd w w sJ 1 := by
  rw [sJ, sp_eq, jointDegree_right (fun s _ => Complex.I * s.val)]
  exact .diag zero_le_one fun i => by
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Sense.abs_val]
    simp only [mul_one, one_mul, le_refl]

theorem shift_cJ [HPeriod] : Shift .base 1 0 .F .F cJ := by
  refine ⟨fun s => ?_⟩
  rw [add_zero]
  exact .of_mbd (.of_forall (mbd_cJ _))

variable [Request] [Design] [Scene] [Kit] [RoughAPI] [KitCross]

theorem cross_cJ (s : ℝ) :
    Shift .base kitSize s .F .F (opPi ⊚ cJ - cJ ⊚ opPi) := by
  have h := (KitCross.pi s).neg.smul Complex.I
  simp only [Complex.norm_I, one_mul] at h
  exact h.congr (.of_forall (by
    intro
    rw [neg_sub, cJ_sense, MatOp.mul_smul, MatOp.smul_mul, smul_sub]))

theorem steady_cJ :
    Steady .base 1 cJ :=
  ⟨shift_cJ, (cross_cJ 0).mono (by price [])⟩

end

variable [Request] [Design] [Scene] [Sparse] [Pace] [Kit] [Span] [RoughAPI]

namespace Energy.Bank
attribute [scoped price_rule Xr] Xr_nonneg
attribute [scoped price_rule XdualR] XdualR_nonneg
end Energy.Bank

open scoped Energy.Bank

variable [GalaxyAPI]

theorem Weak.test {e t : Hy Wave} (h : Weak e) (i : HPane) (hf : Full t)
    (hb : OBall coarse (full 8) t 1) (hn : RM.Near t i) (hx : X opPath t ≲[faint] 1) :
    wgt i * ‖pair t e‖ ≲[faint] m * N ^ (-eps / 20) := by
  let c : Hy ℂ := Complex.ofReal ((1 + X opPath t)⁻¹ : ℝ)
  have hc' : Ev (‖c‖ = |(1 + X opPath t)⁻¹|) :=
    .of_forall (by intro; exact (Complex.norm_real _).trans (Real.norm_eq_abs _))
  have hc : ‖c‖ ≲[coarse] 1 := by price [hc']
  have he := h i (c • t) (hf.smul _) (by wprice [hb, hc]) (hn.smul hc)
    (by simp only [X, Xr_smul]; price [hc'])
  simp only [pair_smul_left, norm_mul, Complex.norm_conj] at he
  price [hx, he, hc']

variable [BrightSky] [EnergyAPI] [GraphAPI] [GoodSpan] [Timing]

theorem pane_price (s : ℝ) (i : HPane) {x : Hy Wave} (hx : OBall coarse (full s) x 1) :
    OBall coarse (full s) (pane i x) 1 := by
  have hw : OMB .base (full s) (full s) (pane (I := WaveIx) i) 1 :=
    (steady_pane i).shift.omb (show s + 0 ≤ s by rw [add_zero])
  wprice [hw, hx]

theorem Weak.dual {e : Hy Wave} (h : Weak e) (hf : Full e)
    (hb : OBall coarse (full 1) e 1) (i : HPane) :
    wgt i * Xdual opPath (pane i e) ≲[faint] m * N ^ (-eps / 20) := by
  suffices hx : Xdual opPath (pane i e) ≲[faint] m * N ^ (-eps / 20) / wgt i
    from by price [hx]
  have hw : Ev (wgt i ≤ 2) := Energy.shawl_le (mark i)
  apply EnergyAPI.dual_test (pane_price _ i hb) (by price [hw])
  intro x hx hg
  have hx' : Full x := fun s => (hx s).fits
  have he := (steady_pane i).shift.ready
  have hy := h.test i (he.ap hx') (pane_price _ i (hx 8))
    (near_pane i (oone (otemp (hx 1) le_rfl)))
    (by price [(steady_pane i).bound 1 (hx' 1), hg])
  have eq : Ev (‖pair (pane i x) e‖ = ‖pair x (pane i e)‖) :=
    (he.law hx' hf).mono (fun h => by rw [h, (pane_narrow _).toShutter.dag])
  price [hy, eq]

variable [JointAPI] [TimeAPI]

section
variable [UIdx]

private theorem cone_neg :
    MBd (full 1)⁻¹ (spread (spat 2)⁻¹ * temp 1) (coneCut 1) 64 := by
  joint_norm
  refine mbd_cjoint _ (by norm_num) fun q p k ht _ hs hd => ?_
  have e : slam q.1.2 = slam p.1.2 := by rw [slam, slam, hs]
  rw [Wt.mul_apply, spread_apply, Wt.inv_apply, Wt.inv_apply, spat_apply, temp_apply, full_apply,
    e, ht, Real.rpow_one, Real.rpow_one]
  split
  · rename_i h
    rw [norm_one, mul_one]
    have hq : |tau p.1.1| ≤ 6 * slam p.1.2 :=
      (tau_le_cone h).trans (by linarith only [vol_le_slam hd])
    have ht : tlam p.1.1 ≤ 7 * slam p.1.2 := by
      unfold tlam
      have br_le (x : ℝ) : br x ≤ 1 + |x| :=
        le_of_sq_le_sq (by rw [br_sq]; linarith only [abs_nonneg x, sq_abs x]) (by positivity)
      exact (br_le _).trans (by linarith only [one_le_slam p.1.2, hq])
    have hl : lam p.1 ≤ 8 * slam p.1.2 := (lam_le_add _).trans (by linarith only [ht])
    have hp := zero_lt_one.trans_le (one_le_slam p.1.2)
    have hl' := lam_pos p.1
    norm_num
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) hl'.le,
      mul_nonneg hp.le (sub_nonneg.mpr hl), sq_nonneg (slam p.1.2)]
  · rw [norm_zero, mul_zero]
    exact mul_nonneg (by norm_num) (inv_nonneg.mpr (lam_pos _).le)

private theorem slice_neg {x : Wave} {C : ℝ} (hx : Fits 1 x) (hc : InCone 1 x)
    (hp : MBd (full 1) 1 opPath C) (t : ℝ) :
    Ball (spat 2)⁻¹ (atTime x t) (4 * (64 * (Xdual opPath x * (1 + C)))) := by
  apply ball_atTime
  rw [← hc.fixed] -- careful Xdual
  apply cone_neg.ap
  rw [hc.fixed]
  refine Ball.of_dual_inv fun y _ hy => (pair_le_Xr' _ _ hx hy.fits).trans
    (mul_le_mul_of_nonneg_left ?_ (XdualR_nonneg ..))
  apply (Xr_le_graph _ _ hy.fits).trans
  rw [Xgraph, pathMass, inv_one, max_self, one_mul]
  have h := (hp.ap hy).wnorm_le
  rw [mul_one] at h
  exact add_le_add (hy.wmono (full.one_le zero_le_one)).wnorm_le h
end

variable [BaseAPI] [PaneAPI]

private theorem weak_neg {e : Hy Wave} (h : Weak e) (hf : Full e)
    (hb : OBall coarse (full 1) e 1) (hc : Ev (InCone 0.6 e)) (t : Hy ℝ) :
    OBall faint (spat 2)⁻¹ (atTime e t) (m * N ^ (-eps / 20) / shawl t) := by
  let i : HPane := paneAt t
  obtain ⟨C, hp, cp⟩ := shift_path.omb_one
  obtain ⟨b, hb', pb⟩ := paneFn_lower
  have hw := oone (otemp (pane_price 1 i hb) le_rfl)
  have ha : Ev (arc t (mark i) ≤ 1) := .of_forall (arc_paneAt _)
  have hpane := ha.mono fun g => pb g
  refine ⟨|(paneFn i t)⁻¹| * (4 * (64 * (Xdual opPath (pane i e) * (1+C)))), ?_, ?_⟩
  · filter_upwards [hc, hp, hw.fits, (oone (otemp hb le_rfl)).fits, hpane] with _ hc hp hw hf hl
    have ha := slice_neg hw ((hc.map_narrow (pane_narrow _)).mono (by norm_num)) hp t
    rw [shutter_slice (pane_narrow _).toShutter hf] at ha
    have he := ha.rsmul (paneFn i t)⁻¹
    rwa [inv_smul_smul₀ (hb'.trans_le hl).ne'] at he
  · have hz : Ev (shawl t ≤ 2 * wgt i) :=
      Energy.shawl_drift (s := mark i) (by price [ha])
    price [cp, hpane, hb', h.dual hf hb i, hz]

namespace Energy

variable [Dial] [Rack] [Trial] [Plays] [Stage] [KitCost] [KitBasic] [Harness.Path] [KitCross]

theorem full_E : Full E :=
  (KitCost.pi.shift.ready.ap drives.score.full).sub drives.source

theorem price_E : OBall coarse (full 1) E 1 := by
  have h1 : OBall coarse (full 1) G 1 := by
    obtain ⟨r, h, p⟩ := drives.coarse_source
    exact ⟨r, h.mono fun g => g.wmono (full.mono (by norm_num)), p⟩
  have he := KitCost.pi.shift.omb (show (1:ℝ) + 1 ≤ 8 by norm_num)
  change OMB _ (full 8) (full 1) _ _ at he
  unfold E
  wprice [h1, drives.score.bound, he]

theorem temp_E : OBall coarse (temp 1) E 1 := otemp price_E le_rfl

theorem weak_E : Weak E := drives.equation

theorem cone_E : Ev (InCone 0.6 E) := by
  have hc : Ev (InCone 0.6 (opPi q)) :=
    pi_cone 0.3 0.6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      drives.score.full (drives.score.musical.mono fun h => h.cone)
  exact (hc.and drives.cone).mono fun h => h.1.sub (h.2.mono (by norm_num))

theorem E_bill (t : Hy ℝ) : Ev (Ball (spat 2)⁻¹ (atTime E t) (M^10 * Z t)) := by
  wprice [weak_neg weak_E full_E price_E cone_E t]

end Energy
end

section
namespace Energy
open Ultra RM Micro Years Wave.WStable Action MeasureTheory Front
open scoped InnerProductSpace ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped Years.TimePrice Bay Action.KitPrice Bank

/-! ## Cutting the weak pairing -/

section
variable [Period]

def clink (x y : Wave) (t : ℝ) := pair (atTime x t) (atTime y t)

theorem per_clink (x y : Wave) : Function.Periodic (clink x y) Period.len :=
  fun t => by unfold clink; rw [atTime_per, atTime_per]

theorem cont_clink [TimeAPI] {x y : Wave} (hx : Fits (temp 1) x) (hy : Fits (temp 1) y) :
    Continuous (clink x y) := by
  refine continuous_iff_continuousAt.mpr fun t => WTendsto.pair_weak (w := 1)
    (by rw [inv_one]; exact wtendsto_atTime_one hx t)
    (by rw [inv_one]; exact fits_atTime_one hx t)
    (wtendsto_atTime_one hy t).tendsto
    (Filter.Eventually.of_forall (ball_atTime_one hy.self))

theorem fits_temp_l1 [TimeAPI] {x : Wave} (hx : Fits (full 1) x) : Fits (temp 1) x :=
  hx.wmono (temp_le_full zero_le_one)

end

variable [Request] [Design] [Scene] [Sparse] [Pace] [Kit] [Span] [GoodSpan]
variable [Timing] [Dial] [Rack] [Trial] [Plays]
variable [JointAPI] [BaseAPI] [TimeAPI] [PaneAPI] [GalaxyAPI] [BrightSky] [RoughAPI]
variable [Stage] [KitCost] [KitBasic] [Harness.Path] [GraphAPI] [Front.EnergyAPI] [KitCross]

private theorem test_slip :
    Ev (∀ x y : Wave, Fits (full 1) x → Fits (full 1) y → ∀ c,
      16 * X opPath x * Xdual opPath y ≤ c →
      Slip.Test (fun t => (clink x y t).re) c) := by
  filter_upwards [EnergyAPI.time] with _ ht
  intro x y hx hy c hc
  refine ⟨?_, Complex.continuous_re.comp (cont_clink (fits_temp_l1 hx) (fits_temp_l1 hy)),
    (per_clink _ _).comp Complex.re, fun w p d => ?_⟩
  · exact (mul_nonneg (mul_nonneg (by norm_num) (Xr_nonneg ..)) (XdualR_nonneg ..)).trans hc
  let f := fun t => (w t : ℂ)
  have pf := p.comp Complex.ofReal
  have df : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp d
  let z := scalarOp (fun p => f p.1) x
  obtain ⟨hz, b⟩ := ht 1 f pf df x hx
  have hw : (∫ t, w t * (clink x y t).re ∂timeVol) = (pair z y).re := by
    have hi := (memLp_timeVol (cont_clink (fits_temp_l1 hz) (fits_temp_l1 hy))).integrable le_rfl
    rw [pair_eq_atTime_one (path_l2 hz) (path_l2 hy)]
    change _ = RCLike.re (∫ t, clink z y t ∂timeVol)
    rw [← integral_re hi]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have hs : atTime z t = (w t : ℂ) • atTime x t :=
      atTime_scalarOp_time pf (df.differentiable (by simp))
        (sliceable_of_one (path_l2 hx)) t
    simp only [clink, RCLike.re_to_complex]
    rw [hs, pair_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have he : ‖pair z y‖ ≤ (16 * timeCost 1 f * X opPath x) * Xdual opPath y :=
    (pair_le_Xr opPath 1 hz (path_l2 hy)).trans
      (mul_le_mul_of_nonneg_right b (XdualR_nonneg ..))
  rw [hw]
  refine (Complex.abs_re_le_norm _).trans (he.trans ?_)
  convert mul_le_mul_of_nonneg_left hc
    (show 0 ≤ timeCost 1 f from Real.sqrt_nonneg _) using 1
  ring

def nib [UIdx] (s : ℝ) := (clink (cJ q) E s).re

def shave [UIdx] (t : ℝ) := ∫ s in anchor..t, nib s

private theorem tempJ : OBall coarse (temp 1) (cJ q) 1 :=
  let h : Ev (MBd (temp 1) (temp 1) cJ 1) := .of_forall (mbd_cJ _)
  by wprice [h, temp_q]

theorem cont_nib : Ev (Continuous nib) :=
  (tempJ.fits.and temp_E.fits).mono fun h => Complex.continuous_re.comp (cont_clink h.1 h.2)

theorem shave_deriv : Ev (∀ t, HasDerivAt shave (nib t) t) :=
  cont_nib.mono fun h _ => primitive_deriv h _ _

private theorem nib_coarse (s : Hy ℝ) : nib s ≲[coarse] 1 := by
  unfold nib clink
  wprice [tempJ.fits.mono (fun h => fits_atTime_one h s),
    temp_E.fits.mono (fun h => fits_atTime_one h s),
    slice_bound tempJ s, slice_bound temp_E s]

variable {t : Hy ℝ}

private def localNib [UIdx] (i : Pane) (s : ℝ) := paneFn i s * nib s

private theorem cont_local : Ev (∀ i, Continuous (localNib i)) :=
  cont_nib.mono fun h i => (pane_narrow i).smooth.continuous.mul h

private theorem local_coarse (i : HPane) (s : Hy ℝ) : localNib i s ≲[coarse] 1 := by
  have h : Ev (|paneFn i s| ≤ 1) := .of_forall ((pane_narrow _).bound _)
  unfold localNib
  price [h, nib_coarse s]

private theorem local_tail (i : HPane) (s : Hy ℝ)
    (h : ¬ Ev (arc s (mark i) ≤ d⁻¹ / 2)) : localNib i s ≺[coarse] 1 := by
  have hf : FarArc s (mark i) :=
    farArc_of_bound (show (0:ℝ)<0.5 from by norm_num) (by price [h])
  have he := paneFn_tail 0 hf
  simp only [iteratedDeriv_zero] at he
  unfold localNib
  price [he, nib_coarse s]

private theorem wide_bound (i : HPane) (s : Hy ℝ) :
    Ev (|WideFn i s| ≤ 1) := .of_forall ((Wide_narrow _).bound _)

private theorem wide_local (i : HPane) (s : Hy ℝ) :
    localNib i s - WideFn i s * localNib i s ≺[coarse] 1 := by
  simp only [← one_sub_mul]
  by_cases h : Ev (arc s (mark i) ≤ d⁻¹ / 2)
  · have he := WideFn_center 0 h
    simp only [iteratedDeriv_zero, Pi.sub_apply, Pi.one_apply] at he
    price [he, local_coarse i s]
  · price [wide_bound i s, local_tail i s h]

private theorem integral_tail (ht : Ev (t ∈ heart))
    {f : Hy (ℝ → ℝ)} (cf : Ev (Continuous f))
    (h : ∀ s : Hy ℝ, Ev (s ∈ Set.Icc anchor t) → f s ≺[coarse] 1) :
    (∫ s in anchor..t, f s) ≺[coarse] 1 := by
  have g : Ev (∃ s ∈ Set.Icc anchor t, |∫ u in anchor..t, f u| ≤ (t - anchor) * |f s|) := by
    filter_upwards [cf, ht] with _ cf ht
    obtain ⟨s, hs, e⟩ := exists_intervalIntegral_le ht.1 cf.abs
    exact ⟨s, hs, (intervalIntegral.abs_integral_le_integral_abs ht.1).trans e⟩
  obtain ⟨s, hs⟩ := ev_exists.mp g
  price [h s (hs.mono fun h => h.1), hs.mono (fun h => h.2), heart_size (heart_ext ht)]

private theorem wide_pair (i : HPane) : Ev (∀ s,
    (clink (cJ (Wide i q)) (pane i E) s).re = WideFn i s * localNib i s) := by
  filter_upwards [(oone temp_q).fits, (oone temp_E).fits] with _ hq he
  intro s
  unfold localNib nib clink
  rw [slice_cJ, shutter_slice (Wide_narrow i).toShutter hq,
    shutter_slice (pane_narrow i).toShutter he,
    LinearMap.map_smul_of_tower, ← slice_cJ, pair_rsmul_left, pair_rsmul_right,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

private theorem wide_slip (i : HPane) :
    Ev (Slip.Test (fun s => WideFn i s * localNib i s)
      (N ^ (-eps/30) * Z (mark i) ^ 2)) := by
  have hw := (steady_Wide i).shift.ready.ap drives.score.full
  have hx := steady_cJ.shift.ready.ap hw
  have hy := (steady_pane i).shift.ready.ap full_E
  have hb : wgt i * X opPath (cJ (Wide i q)) ≲[faint] m * N ^ (eps / 100) := by
    price [drives.boot.bound i, steady_cJ.bound 1 (hw 1)]
  have hc : Ev (16 * X opPath (cJ (Wide i q)) * Xdual opPath (pane i E) ≤
      N ^ (-eps/30) * Z (mark i)^2) := by
    have he : Ev (shawl (mark i) = wgt i) := .of_forall rfl
    price [he, hb, weak_E.dual full_E price_E i]
  filter_upwards [test_slip, wide_pair i, hx 1, hy 1, hc] with _ h e hx hy hc
  rw [← funext e]
  exact h _ _ hx hy _ hc

private theorem wide_cut (i : HPane) (ht : Ev (t ∈ heart)) :
    (∫ s in anchor..t, WideFn i s * localNib i s) ≲
      N ^ (eps/1000) * (N ^ (-eps/30) * Z (mark i) ^ 2) := by
  apply Slip.primitive (wide_slip i)
    (s := anchor) _ _ _ (ht.mono fun h => h.1)
  · intro s
    price [wide_bound i s, local_coarse i s, Z_floor (mark i)]
  · price [length_bounds]
  · price [length_bounds, heart_size (heart_ext ht)]

private theorem local_cut (i : HPane) (ht : Ev (t ∈ heart)) :
    Ev (|∫ s in anchor..t, localNib i s| ≤ M^20 * Z t ^ 2) := by
  have cf := cont_local.mono fun h => h i
  by_cases hz : Ev (Z (mark i) ≤ 4 * Z t)
  · have cg := (wide_slip i).mono fun h => h.cont
    have cg' : Ev (Continuous (fun s => localNib i s - WideFn i s * localNib i s)) :=
      (cf.and cg).mono fun h => h.1.sub h.2
    have he := integral_tail ht cg' fun s _ => wide_local i s
    have ha : Ev ((∫ s in anchor..t, localNib i s - WideFn i s * localNib i s) =
        (∫ s in anchor..t, localNib i s) - ∫ s in anchor..t, WideFn i s * localNib i s) :=
      (cf.and cg).mono fun h =>
        intervalIntegral.integral_sub (h.1.intervalIntegrable ..) (h.2.intervalIntegrable ..)
    price [he, ha, wide_cut i ht, hz, Z_floor t]
  · have he := integral_tail ht cf fun s hs => local_tail i s fun h => by
      have hs' : Ev (s ∈ heart) :=
        (hs.and ht).mono fun h => ⟨h.1.1, h.1.2.trans h.2.2⟩
      have he := Z_forward (heart_ext ht) (heart_ext hs') (hs.mono fun h => h.2)
      have hf : Ev (Z (mark i) ≤ 2 * Z s) := Z_drift (by price [h])
      exact hz ((hf.and he).mono fun h => by linarith only [h.1, h.2.1])
    price [he, Z_floor t]

theorem shave_bill (ht : Ev (t ∈ heart)) :
    Ev (|shave t| ≤ M ^ 10 * Z t ^ 2) := by
  have hu : Ev (∀ i, |∫ s in anchor..t, localNib i s| ≤ M^20 * Z t ^ 2) :=
    ev_forall'.mpr fun i => local_cut i ht
  have hb : Ev ((paneCount : ℝ) * (M^20 * Z t ^ 2) ≤ M^10 * Z t ^ 2) := by
    unfold paneCount
    price [length_bounds]
  filter_upwards [hu, hb, cont_local] with _ hu hb hc
  have e : nib = fun s => ∑ i, localNib i s := by
    funext s
    unfold localNib
    rw [← Finset.sum_mul, sum_paneFn, one_mul]
  rw [shave, e, intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable ..)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ => hu i)).trans ?_)
  simpa [Pane] using hb

end Energy
end

/-!
## Flux: The boundary pairing

For the soft energy argument.

On waves in the cone, our operator is
`J ∂ - H + B` (`opH` time-local, `opB` deep-local). To the would-be
symplectic pairing on slices we add a correction for the nonlocal tail:

`form(x, y;t) = ⟨x(t), J y(t)⟩ + ∫ anchor..t, ⟨x, By⟩ - ⟨Bx, y⟩`.

Despite the integration over a long interval, the correction is bounded
by endpoint-local costs; hence a small error in our application. The
benefit is the clean differentiation formula `form_deriv`.
-/

namespace Energy
open Ultra RM Micro Years Wave.WStable Action MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped Years.TimePrice Bay Action.KitPrice

section
variable [Period] {x y z : Wave} {t : ℝ}

abbrev ReadyOne (x : Wave) := Fits (full 1) x

theorem fits_one (hx : ReadyOne x) : Fits 1 x :=
  hx.wmono (full.one_le zero_le_one)

theorem slice_one [TimeAPI] (hx : ReadyOne x) (t : ℝ) : Fits 1 (atTime x t) :=
  fits_atTime_one (fits_temp_l1 hx) t

theorem clink_add_left (x y z : Wave) (t : ℝ) :
    clink (x+y) z t = clink x z t + clink y z t := by
  rw [clink, map_add, Pi.add_apply, pair_add_left]; rfl

theorem clink_add_right (x y z : Wave) (t : ℝ) :
    clink x (y+z) t = clink x y t + clink x z t := by
  rw [clink, map_add, Pi.add_apply, pair_add_right]; rfl

theorem clink_sub_left (x y z : Wave) (t : ℝ) :
    clink (x-y) z t = clink x z t - clink y z t := by
  rw [clink, map_sub, Pi.sub_apply, pair_sub_left]; rfl

theorem clink_sub_right (x y z : Wave) (t : ℝ) :
    clink x (y-z) t = clink x y t - clink x z t := by
  rw [clink, map_sub, Pi.sub_apply, pair_sub_right]; rfl

theorem clink_rsmul_left (x y : Wave) (c t : ℝ) :
    clink (c • x) y t = c • clink x y t := by
  rw [clink, LinearMap.map_smul_of_tower, Pi.smul_apply, pair_rsmul_left]
  rfl

theorem clink_rsmul_right (x y : Wave) (c t : ℝ) :
    clink x (c • y) t = c • clink x y t := by
  rw [clink, LinearMap.map_smul_of_tower, Pi.smul_apply, pair_rsmul_right]
  rfl

variable [KitPt]

def leak (x y : Wave) (t : ℝ) : ℂ :=
  clink x (opB y) t - clink (opB x) y t

def integ (a b : ℝ) : Arr ℝ →ₗ[ℂ] ℂ :=
  hintegral (volume.restrict (Set.Ioc a b)) - hintegral (volume.restrict (Set.Ioc b a))

/-- Flux correction (using linear extension only for convenience). -/
def flux (a b : ℝ) (x y : Wave) : ℂ :=
  integ a b (leak x y)

theorem flux_eq (a b : ℝ) (h : Continuous (leak x y)) :
    flux a b x y = ∫ t in a..b, leak x y t := by
  obtain ⟨hl, hr⟩ := h.intervalIntegrable (μ := volume) a b
  rw [flux, integ, LinearMap.sub_apply, hintegral_eq _ hl, hintegral_eq _ hr]
  rfl

theorem flux_add_left (a b : ℝ) (x y z : Wave) :
    flux a b (x + y) z = flux a b x z + flux a b y z := by
  unfold flux
  rw [← map_add]
  congr 1
  funext
  rw [Pi.add_apply, leak, map_add, clink_add_left, clink_add_left, leak, leak]
  abel

theorem flux_add_right (a b : ℝ) (x y z : Wave) :
    flux a b x (y + z) = flux a b x y + flux a b x z := by
  unfold flux
  rw [← map_add]
  congr 1
  funext
  rw [Pi.add_apply, leak, map_add, clink_add_right, clink_add_right, leak, leak]
  abel

theorem flux_rsmul_left (a b : ℝ) (x y : Wave) (c : ℝ) :
    flux a b (c • x) y = c • flux a b x y := by
  unfold flux
  rw [← LinearMap.map_smul_of_tower]
  congr 1
  funext
  rw [Pi.smul_apply, leak, LinearMap.map_smul_of_tower, clink_rsmul_left,
    clink_rsmul_left, leak, smul_sub]

theorem flux_rsmul_right (a b : ℝ) (x y : Wave) (c : ℝ) :
    flux a b x (c • y) = c • flux a b x y := by
  unfold flux
  rw [← LinearMap.map_smul_of_tower]
  congr 1
  funext
  rw [Pi.smul_apply, leak, LinearMap.map_smul_of_tower, clink_rsmul_right,
    clink_rsmul_right, leak, smul_sub]

end

/-- Corrected boundary form. -/
def form [Request] [Design] [Moment] [KitPt] (t : ℝ) :
    Wave →ₗ[ℝ] Wave →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun x y => clink x (cJ y) t + flux anchor t x y)
    (fun _ _ _ => by rw [clink_add_left, flux_add_left]; abel)
    (fun _ _ _ => by rw [clink_rsmul_left, flux_rsmul_left, smul_add])
    (fun _ _ _ => by rw [map_add, clink_add_right, flux_add_right]; abel)
    (fun _ _ _ => by rw [LinearMap.map_smul_of_tower, clink_rsmul_right, flux_rsmul_right, smul_add])

theorem form_apply [Request] [Design] [Moment] [KitPt] (x y : Wave) (t : ℝ) :
    form t x y = clink x (cJ y) t + flux anchor t x y := rfl

section
variable [Period] [TimeAPI] [JointAPI]

theorem cJ_diag :
    cJ = MatOp.diag fun p => Complex.I * p.2.1.val := by
  rw [cJ, csp_eq, cjoint_right (fun s _ _ => Complex.I * s.val)]

theorem tau_diag :
    senseTau = MatOp.diag fun p => p.2.1.val * tau p.1.1 := by
  rw [senseTau, csp_eq, cjoint_right (fun s k _ => s.val * tau k)]

theorem sJ_diag :
    sJ = MatOp.diag fun p => Complex.I * p.2.1.val := by
  rw [sJ, sp_eq, jointDegree_right (fun s _ => Complex.I * s.val)]

theorem pair_sJ (x y : SField WaveIx) :
    pair (sJ x) y = - pair x (sJ y) := by
  rw [sJ_diag]
  rw [pair, pair, ← map_neg]
  congr 1
  funext
  rw [Pi.neg_apply, MatOp.diag_ap, MatOp.diag_ap, map_mul, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  ring

theorem clink_cJ (x y : Wave) (t : ℝ) :
    clink (cJ x) y t = - clink x (cJ y) t := by
  rw [clink, clink, slice_cJ, slice_cJ, pair_sJ]

theorem cJ_sq (x : Wave) : cJ (cJ x) = -x := by
  rw [cJ_diag]
  funext p
  rw [MatOp.diag_ap, MatOp.diag_ap, ←mul_assoc, mul_mul_mul_comm, Complex.I_mul_I]
  have h : (p.2.1.val : ℂ) * p.2.1.val = 1 := by cases p.2.1 <;> simp [Sense.val]
  rw [h, mul_one, neg_one_mul, Pi.neg_apply]

theorem cJ_frame (x : Wave) : cJ (frameOp 0 x) = senseTau x := by
  rw [cJ_diag, frameOp_zero, tau_diag]
  funext
  rw [MatOp.diag_ap, MatOp.diag_ap, MatOp.diag_ap, ←mul_assoc, mul_mul_mul_comm,
    mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem frame_cJ (x : Wave) : frameOp 0 (cJ x) = senseTau x := by
  rw [← cJ_frame, cJ_diag, frameOp_zero]
  funext
  simp only [MatOp.diag_ap]
  ac_rfl

theorem clink_deriv {x y : Wave} (hx : Fits (temp 2) x) (hy : Fits (temp 2) y) (t : ℝ) :
    HasDerivAt (clink x (cJ y)) (clink x (senseTau y) t - clink (senseTau x) y t) t := by
  rw [←cJ_frame x, ← frame_cJ y, clink_cJ, sub_neg_eq_add, add_comm]
  exact deriv_pair_atTime_one hx ((mbd_cJ _).maps.ap hy) t

theorem mb_waveOp : MBd (cspat 1) 1 waveOp 3 := by
  rw [waveOp, csp_eq]
  refine mbd_cjoint _ (by norm_num) fun q p k _ _ _ h => ?_
  rw [Wt.one_apply, one_mul, Complex.norm_natCast, cspat_apply, Real.rpow_one, slam]
  have h' := (degreeOK_waveFreq h).2.1
  exact_mod_cast (show waveFreq _ k ≤ 3 * _ by omega)

end

open intervalIntegral
open scoped Bank
variable [Request] [Design] [Scene] [Sparse]
variable [JointAPI] [BaseAPI] [TimeAPI] [PaneAPI] [GalaxyAPI] [BrightSky] [RoughAPI]
variable [Stage] [Kit] [KitCost] [KitBasic] [Harness.Path]
variable {x y : Hy Wave} {a b t : Hy ℝ}

theorem mb_sliceH : Ev (∀ t, MMaps (spat 1) 1 (sliceH t)) := by
  obtain ⟨c, hc, _⟩ := Harness.Path.tension.sub_spatial
  filter_upwards [hc, Harness.Path.tension.regular] with _ hc h
  have hu := MBd.add hc mb_waveOp
  rw [sub_add_cancel, ← cspat.zero] at hu
  intro t
  rw [← spat.zero]
  exact (((h.localTime.mbd_spat_iff ..).mp hu) t).maps

theorem clink_H (hx : Full x) (hy : Full y) :
    Ev (∀ t, clink (opH x) y t = clink x (opH y) t) := by
  filter_upwards [hx 2, hx 1, hy 1, Harness.Path.tension.regular, mb_sliceH]
    with _ h₂ hx hy h hm
  intro t
  have hu : Fits (spat 1) (atTime x t) := by
    refine fits_atTime (h₂.wmono ?_) t
    rw [spread_spat, show (2:ℝ) = 1 + 1 by norm_num, full.add]
    exact mul_le_mul' (cspat_le_full zero_le_one) (temp_le_full zero_le_one)
  unfold clink
  rw [h.localTime.exact_slice (sliceable_of_one (fits_one hx)),
    h.localTime.exact_slice (sliceable_of_one (fits_one hy)),
    (hm t).law hu (by rw [inv_one]; exact slice_one hy t), h.sdag]

theorem opB_full (s : ℝ) : OMB .base (full s) (full s) opB kitSize := by
  simpa only [add_zero] using! KitCost.b.shift.bound s

theorem opB_unit : Ev (MBd 1 1 opB (M ^ (0.49 : ℝ))) := by
  have h := KitCost.b.shift.bound 0
  simp only [add_zero, Lane.wt_zero] at h
  wprice [h]

theorem opB_one (hx : Ev (ReadyOne x)) : Ev (ReadyOne (opB x)) := by
  obtain ⟨c, h, _⟩ := opB_full 1
  filter_upwards [h, hx] with _ h hx using h.maps.ap hx

theorem cont_leak (hx : Ev (ReadyOne x)) (hy : Ev (ReadyOne y)) :
    Ev (Continuous (leak x y)) := by
  filter_upwards [hx, hy, opB_one hx, opB_one hy] with _ hx hy hx' hy'
  exact (cont_clink (fits_temp_l1 hx) (fits_temp_l1 hy')).sub
    (cont_clink (fits_temp_l1 hx') (fits_temp_l1 hy))

/-- Corrected form identity. -/
theorem form_deriv (hx : Full x) (hy : Full y) (hxc : Ev (InCone 0.8 x)) (hyc : Ev (InCone 0.8 y)) :
    Ev (∀ t, HasDerivAt (fun t => form t x y)
      (clink x (opPi y) t - clink (opPi x) y t) t) := by
  filter_upwards [hx 2, hy 2, clink_H hx hy, pi_eq_path hx hxc,
    pi_eq_path hy hyc, cont_leak (hx 1) (hy 1)] with _ hx hy e px py hc
  intro t
  simp only [form_apply, flux_eq _ _ hc]
  have hf := clink_deriv (hx.wmono (temp_le_full (by norm_num)))
    (hy.wmono (temp_le_full (by norm_num))) t
  convert! hf.add (primitive_deriv hc anchor t) using 1
  rw [px, py, opPath, MatOp.sub_ap, MatOp.sub_ap, clink_add_left, clink_add_right,
    clink_sub_left, clink_sub_right, e, leak]
  abel

/-! ### Localization of flux

The integral defining flux vanishes over the whole period by selfadjointness.
When bounding flux on an interval [a, b], first trim both fields to it
(with a margin, or cuff, much smaller than a halo). By deep locality
the integrand barely changes. But by the vanishing property we get
instead a sum of two short integrals on the cuffs. Trim again to localize.
-/

private theorem whole_clink [UIdx] {x y : Wave} (hx : ReadyOne x) (hy : ReadyOne y) (a : ℝ) :
    (∫ t in a..(a + Period.len), clink x y t) = pair x y := by
  have hc := cont_clink (fits_temp_l1 hx) (fits_temp_l1 hy)
  rw [time_integral (per_clink x y) (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self),
    pair_eq_atTime_one (fits_one hx) (fits_one hy)]
  rfl

private theorem whole_leak (hx : Ev (ReadyOne x)) (hy : Ev (ReadyOne y)) (a : Hy ℝ) :
    Ev ((∫ t in a..(a + Period.len), leak x y t) = 0) := by
  filter_upwards [hx, hy, opB_one hx, opB_one hy, opB_unit, KitBasic.b_dag]
    with _ hx hy hx' hy' hm hd
  have h := cont_clink (fits_temp_l1 hx) (fits_temp_l1 hy')
  have k := cont_clink (fits_temp_l1 hx') (fits_temp_l1 hy)
  unfold leak
  rw [integral_sub (h.intervalIntegrable ..) (k.intervalIntegrable ..),
    whole_clink hx hy', whole_clink hx' hy,
    hm.maps.law (fits_one hx) (by rw [inv_one]; exact fits_one hy), hd, sub_self]

abbrev Coated (x : Hy Wave) := OBall coarse (full 1) x 1

section
variable [UIdx]

abbrev cuff := d⁻¹

open Classical
def belt (a b : ℝ) : Finset Pane :=
  Finset.univ.filter fun i => ∃ s ∈ Set.Icc a b, arc s (mark i) ≤ cuff / 2

/-- Trim to the interval with cuffs. -/
def trim (a b : ℝ) (x : Wave) : Wave := quilt (belt a b) x

theorem slice_trim {x : Wave} (hx : ReadyOne x) (a b t : ℝ) :
    atTime (trim a b x) t = quiltFn (belt a b) t • atTime x t :=
  shutter_slice (quilt_shutter _) (fits_one hx) t

theorem slice_trim_bill {x : Wave} (hx : ReadyOne x) {t C : ℝ} {w}
    (h : Ball w (atTime x t) C) (a b : ℝ) :
    Ball w (atTime (trim a b x) t) C := by
  rw [slice_trim hx]
  exact (h.rsmul _).mono
    (mul_le_of_le_one_left h.nonneg ((quilt_shutter _).bound t))

private theorem trim_zero (hc : 4 ≤ cuff) {x : Wave} (hx : ReadyOne x) {a b t : ℝ}
    (ht : t ∈ Set.Icc (b+cuff) (a-cuff+Period.len)) :
    atTime (trim a b x) t = 0 := by
  suffices h : quiltFn (belt a b) t = 0 by rw [slice_trim hx, h, zero_smul]
  refine quiltFn_zero fun i hi him => ?_
  obtain ⟨s, ⟨hs, hs'⟩, h⟩ := (Finset.mem_filter.mp him).2
  have hg : cuff ≤ arc t s := abs_fold_ge (by linarith only [ht.1, hs']) (by linarith only [ht.2, hs])
  rw [arc_comm] at h
  linarith only [arc_triangle t (mark i) s, hi, h, hg, hc]

private theorem trim_eq (hc : 4 ≤ cuff) {x : Wave} (hx : ReadyOne x) {a b t s : ℝ}
    (hs : s ∈ Set.Icc a b) (ht : arc t s ≤ cuff / 4) :
    atTime (trim a b x) t = atTime x t := by
  suffices h : quiltFn (belt a b) t = 1 by rw [slice_trim hx, h, one_smul]
  rw [arc_comm] at ht
  exact quiltFn_one fun i hi => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, s, hs, by linarith only [arc_triangle s t (mark i), hi, ht, hc]⟩

/-- L² cost on a short interval (also used with negative spatial weights). -/
theorem trim_bill (hc : 4 ≤ cuff) (hwid : 3*cuff ≤ Period.len) {a b C : ℝ}
    (ha : a ≤ b) (hb : b ≤ a + cuff)
    {x : Wave} (hx : ReadyOne x) {w} (hw : w ≤ 1)
    (hs : ∀ t ∈ Set.Icc (a-cuff) (b+cuff), Ball w (atTime x t) C) :
    Ball (spread w) (trim a b x) (cuff * C) := by
  let v := trim a b x
  have hv : ReadyOne v := ((quilt_shutter _).full_maps 1).ap hx
  have hsw : spread w ≤ 1 := fun _ => hw _
  have h := (fits_one hv).wmono hsw
  set f := fun t => wnorm w (atTime v t) ^ 2
  have cf : Continuous f := (continuous_wnorm_atTime ((fits_temp_l1 hv).wmono
    ((mul_le_mul' hsw le_rfl).trans (one_mul _).le))).pow 2
  have e : wnorm (spread w) v ^ 2 = ∫ t in (a-cuff)..(b+cuff), f t := by
    have hz : (∫ t in (b+cuff)..(a-cuff+Period.len), f t) = 0 := by
      refine (integral_congr (g := fun _ => 0) ?_).trans (by simp)
      rw [Set.uIcc_of_le (by linarith only [hwid, hb])]
      intro t ht
      unfold f v
      rw [trim_zero hc hx ht, wnorm_zero]; simp
    have hp : Function.Periodic f Period.len := (atTime_per v).comp (fun z => wnorm w z ^ 2)
    rw [←add_zero (∫ t in (a-cuff)..(b+cuff), f t), ←hz,
      integral_add_adjacent_intervals (cf.intervalIntegrable ..) (cf.intervalIntegrable ..),
      time_integral hp ((tl2_atTime h).integrable)]
    exact wnorm_sq_eq_atTime h
  have hab : a-cuff ≤ b+cuff := by linarith only [ha, hc]
  have hu : (∫ t in (a-cuff)..(b+cuff), f t) ≤ (∫ _t in (a-cuff)..(b+cuff), C^2) :=
    integral_mono_on hab (cf.intervalIntegrable ..) intervalIntegrable_const fun t ht =>
      pow_le_pow_left₀ (wnorm_nonneg ..) (slice_trim_bill hx (hs t ht) a b).wnorm_le _
  rw [intervalIntegral.integral_const, smul_eq_mul] at hu
  have hp := (hs _ ⟨le_rfl, hab⟩).nonneg
  refine h.self.mono (le_of_sq_le_sq ?_ (mul_nonneg (by linarith only [hc]) hp))
  rw [e, mul_pow]
  exact hu.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hb, hc]) (sq_nonneg _))
end

theorem cuff_big : Ev (4 ≤ cuff) := by price []

theorem cuff_width : Ev (3*cuff ≤ Period.len) := by price [length_bounds]

namespace Coated

theorem ready (hx : Coated x) : Ev (ReadyOne x) := hx.fits

theorem slice (hx : Coated x) (t : Hy ℝ) : OBall coarse 1 (atTime x t) 1 := by
  wprice [hx.ready.mono fun h => slice_one h t, slice_bound (otemp hx le_rfl) t]

theorem trim (hx : Coated x) (a b : Hy ℝ) : Coated (Energy.trim a b x) := by
  have h : OMB coarse (full 1) (full 1) (quilt (I := WaveIx) (belt a b)) 1 :=
    (smooth_quilt _ (belt a b)).rough.shift.omb (show (1 : ℝ) + 0 ≤ 1 by norm_num)
  unfold Coated Energy.trim
  wprice [show OBall _ _ x _ from hx, h]

theorem B (hx : Coated x) : Coated (opB x) := by
  unfold Coated at *
  wprice [hx, opB_full 1]

end Coated

theorem trim_agree (hx : Coated x) (ht : Ev (t ∈ Set.Icc a b)) :
    Agree (trim a b x) x (paneAt t) := by
  apply (agree_iff_slice ((otemp (hx.trim a b) le_rfl).sub (otemp hx le_rfl))).mpr
  intro s hs
  have h : Ev (arc s t ≤ cuff / 4) := by
    have h₁ : Ev (arc (mark (paneAt t)) t ≤ 1) :=
      .of_forall <| (arc_comm ..).le.trans (arc_paneAt _)
    price [h₁, galaxy_paneAt_iff.mp hs, arc_tri_bound s (mark (paneAt t)) t]
  have he : Ev (wnorm 1 (atTime (trim a b x - x) s) = 0) := by
    filter_upwards [h, ht, hx.ready, cuff_big] with _ h ht hx hc
    rw [map_sub, Pi.sub_apply, trim_eq hc hx ht h, sub_self, wnorm_zero]
  price [he]

private theorem opB_agree (hx : Coated x) (hy : Coated y) {i : HPane} (h : Agree x y i) :
    Agree (opB x) (opB y) i :=
  h.op KitCost.b_deep (by wprice [opB_unit])
    (oone ((otemp hx le_rfl).sub (otemp hy le_rfl)))

private theorem opB_mismatch (hx : Coated x) (ht : Ev (t ∈ Set.Icc a b)) :
    RBall coarse.Little 1 (atTime (opB (trim a b x) - opB x) t) 1 := by
  have hb := (otemp (hx.trim a b).B le_rfl).sub (otemp hx.B le_rfl)
  have he := (agree_iff_slice hb).mp (opB_agree (hx.trim a b) hx (trim_agree hx ht)) t .rfl
  wprice [he, hb.fits.mono fun h => fits_atTime_one h t]

private theorem trim_leak (hx : Coated x) (hy : Coated y) (ht : Ev (t ∈ Set.Icc a b)) :
    ‖leak (trim a b x) (trim a b y) t - leak x y t‖ ≺[coarse] 1 := by
  have h : Ev (leak (trim a b x) (trim a b y) t - leak x y t =
      clink x (opB (trim a b y) - opB y) t - clink (opB (trim a b x) - opB x) y t) := by
    filter_upwards [ht, hx.ready, hy.ready, cuff_big] with _ ht hx hy hc
    rw [leak, leak, clink_sub_left, clink_sub_right]
    have hg : arc t t ≤ cuff / 4 := by rw [arc_self]; linarith only [hc]
    unfold clink
    rw [trim_eq hc hx ht hg, trim_eq hc hy ht hg]
    abel
  unfold clink at h
  wprice [h.mono fun h => congrArg norm h, opB_mismatch hx ht, opB_mismatch hy ht, hx.slice t, hy.slice t]

private theorem trim_flux (hx : Coated x) (hy : Coated y)
    (hab : Ev (a ≤ b)) (hw : Ev (b - a ≤ Period.len)) :
    ‖flux a b (trim a b x) (trim a b y) - flux a b x y‖ ≺[coarse] 1 := by
  have h : Ev (∃ t ∈ Set.Icc a b, ‖flux a b (trim a b x) (trim a b y) - flux a b x y‖ ≤
      (b-a) * ‖leak (trim a b x) (trim a b y) t - leak x y t‖) := by
    filter_upwards [hab, cont_leak hx.ready hy.ready,
      cont_leak (hx.trim a b).ready (hy.trim a b).ready] with _ hab hc hc'
    obtain ⟨t, ht, e⟩ := exists_intervalIntegral_le hab (hc'.sub hc).norm
    refine ⟨t, ht, ?_⟩
    rw [flux_eq _ _ hc', flux_eq _ _ hc,
      ←integral_sub (hc'.intervalIntegrable ..) (hc.intervalIntegrable ..)]
    exact (intervalIntegral.norm_integral_le_integral_norm hab).trans e
  obtain ⟨t, ht⟩ := ev_exists.mp h
  price [ht.mono (fun h => h.2), trim_leak hx hy (ht.mono fun h => h.1), hab, hw, length_bounds]

section
variable [UIdx]

private theorem slice_integral {a b : ℝ} {x : Wave} (hx : ReadyOne x)
    (hc : 4 ≤ cuff) (hw : 3*cuff ≤ Period.len) (hab : a ≤ b) (hb : b ≤ a + cuff) :
    (∫ t in a..b, wnorm 1 (atTime x t)) ≤ cuff * wnorm 1 x := by
  have h := integral_slice_sq_le (fits_temp_l1 hx) hab (by linarith only [hc, hw, hb])
  refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith only [hc]) (wnorm_nonneg ..))
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hc, hb]) (sq_nonneg _))

private theorem flux_integral {a b : ℝ} {x y : Wave}
    (hx : ReadyOne (opB x)) (hy : ReadyOne (opB y)) (h : Continuous (leak x y))
    (hc : 4 ≤ cuff) (hw : 3*cuff ≤ Period.len) (hab : a ≤ b) (hb : b ≤ a + cuff)
    (gx : ∀ t ∈ Set.Icc a b, Ball 1 (atTime x t) 1)
    (gy : ∀ t ∈ Set.Icc a b, Ball 1 (atTime y t) 1) :
    ‖flux a b x y‖ ≤ cuff * wnorm 1 (opB y) + cuff * wnorm 1 (opB x) := by
  rw [flux_eq _ _ h]
  have ix := (continuous_wnorm_atTime_one (fits_temp_l1 hx)).intervalIntegrable (μ := volume) a b
  have iy := (continuous_wnorm_atTime_one (fits_temp_l1 hy)).intervalIntegrable (μ := volume) a b
  refine le_trans ?_ (add_le_add (slice_integral hy hc hw hab hb) (slice_integral hx hc hw hab hb))
  rw [← integral_add iy ix]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (integral_mono_on hab (h.norm.intervalIntegrable ..) (iy.add ix) fun t ht =>
      (norm_sub_le ..).trans (add_le_add ?_ ?_))
  · exact ((gx t ht).pair_le_one (slice_one hy t).self).trans (one_mul _).le
  · exact ((slice_one hx t).self.pair_le_one (gy t ht)).trans (mul_one _).le

end

private theorem short_flux (hx : Coated x) (hy : Coated y)
    (hab : Ev (a ≤ b)) (hb : Ev (b ≤ a + cuff))
    (gx : Ev (∀ t ∈ Set.Icc (a-cuff) (b+cuff), Ball 1 (atTime x t) 1))
    (gy : Ev (∀ t ∈ Set.Icc (a-cuff) (b+cuff), Ball 1 (atTime y t) 1)) :
    Ev (‖flux a b x y‖ ≤ M ^ (0.48 : ℝ)) := by
  have h : Ev (‖flux a b (trim a b x) (trim a b y)‖ ≤
      cuff * (M ^ (0.49 : ℝ) * (cuff * 1)) + cuff * (M ^ (0.49 : ℝ) * (cuff * 1))) := by
    have sx := (hx.trim a b).ready
    have sy := (hy.trim a b).ready
    filter_upwards [opB_one sx, opB_one sy, cont_leak sx sy, hx.ready, hy.ready,
      gx, gy, cuff_big, cuff_width, hab, hb, opB_unit]
      with _ sx sy h hx hy gx gy hc hw hab hb hm
    have g : Set.Icc a b ⊆ Set.Icc (a-cuff) (b+cuff) :=
      Set.Icc_subset_Icc (by linarith only [hc]) (by linarith only [hc])
    refine (flux_integral sx sy h hc hw hab hb
      (fun t ht => slice_trim_bill hx (gx t (g ht)) a b)
      (fun t ht => slice_trim_bill hy (gy t (g ht)) a b)).trans ?_
    have tx := trim_bill hc hw hab hb hx le_rfl gx
    have ty := trim_bill hc hw hab hb hy le_rfl gy
    rw [spread_one] at tx ty
    have hp : 0 ≤ cuff := by linarith only [hc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hm.ap ty).wnorm_le hp)
      (mul_le_mul_of_nonneg_left (hm.ap tx).wnorm_le hp)
  have e : Ev (‖flux a b x y‖ = ‖flux a b (trim a b x) (trim a b y) -
      (flux a b (trim a b x) (trim a b y) - flux a b x y)‖) :=
    .of_forall (by intro; rw [sub_sub_cancel])
  wprice [e, h, trim_flux hx hy hab (by price [hb, cuff_width])]

private theorem trim_period (hx : Coated x) (hy : Coated y)
    (hw : Ev (b - a ≤ Period.len / 2)) :
    Ev (flux a b (trim a b x) (trim a b y) =
      -(flux (a-cuff) a (trim a b x) (trim a b y)) -
        flux b (b+cuff) (trim a b x) (trim a b y)) := by
  have h₁ := (hx.trim a b).ready
  have h₂ := (hy.trim a b).ready
  have hg : Ev (b + cuff ≤ a - cuff + Period.len) := by
    price [hw, show Ev (cuff ≤ Period.len / 4) from by price [length_bounds]]
  filter_upwards [hx.ready, hy.ready, cuff_big, hg, cont_leak h₁ h₂,
    whole_leak h₁ h₂ (a-cuff)] with _ hx hy hc hg h e
  let f := leak (trim a b x) (trim a b y)
  have hi := h.intervalIntegrable (μ := volume)
  have hz : (∫ t in (b+cuff)..(a-cuff+Period.len), f t) = 0 := by
    refine (integral_congr (g := fun _ => 0) ?_).trans (by simp)
    rw [Set.uIcc_of_le hg]
    intro t ht
    unfold f leak clink
    rw [trim_zero hc hx ht, trim_zero hc hy ht]
    simp
  rw [flux_eq _ _ h, flux_eq _ _ h, flux_eq _ _ h, eq_sub_iff_add_eq, ← add_eq_zero_iff_eq_neg,
    add_comm, integral_add_adjacent_intervals (hi a b) (hi ..)]
  rw [integral_add_adjacent_intervals (hi ..) (hi ..)]
  exact (add_eq_left.mpr hz).symm.trans
    ((integral_add_adjacent_intervals (hi ..) (hi ..)).trans e)

/-- Inputs for the flux estimate. The bound only needs to hold near endpoints. -/
structure Collar (a b : Hy ℝ) (x : Hy Wave) (C : Hy ℝ) : Prop where
  pos : Ev (0 < C)
  gross : OBall coarse (full 1) x C
  localize : ∀ s : Hy ℝ, (Ev (|s - a| ≤ halo) ∨ Ev (|s - b| ≤ halo)) →
    Ev (Ball 1 (atTime x s) C)

variable {A B : Hy ℝ}
namespace Collar

theorem flip (hx : Collar a b x A) : Collar b a x A :=
  ⟨hx.pos, hx.gross, fun s h => hx.localize s h.symm⟩

theorem slice (hx : Collar a b x A) : Ev (Ball 1 (atTime x b) A) :=
  hx.localize b (.inr (by price []))

theorem of_all (hp : Ev (0 < A)) (hg : OBall coarse (full 1) x A)
    (h : ∀ s : Hy ℝ, Ev (Ball 1 (atTime x s) A)) : Collar a b x A :=
  ⟨hp, hg, fun s _ => h s⟩

theorem sub (hx : Collar a b x A) (hy : Collar a b y B) {C : Hy ℝ}
    (h : Ev (A + B ≤ C)) : Collar a b (x - y) C := by
  refine ⟨by price [h, hx.pos, hy.pos], ?_, ?_⟩
  · wprice [hx.gross, hy.gross, hx.pos, hy.pos, h]
  · intro s hs
    filter_upwards [hx.localize s hs, hy.localize s hs, h] with _ hx hy h
    rw [map_sub, Pi.sub_apply]
    exact (hx.sub hy).mono h

theorem J (hx : Collar a b x A) : Collar a b (cJ x) A := by
  refine ⟨hx.pos, ?_, ?_⟩
  · wprice [hx.gross, show Ev (MBd (full 1) (full 1) cJ 1) from .of_forall (mbd_cJ _)]
  · intro s hs
    filter_upwards [hx.localize s hs] with _ h
    rw [slice_cJ]
    exact Bd.ap_same (mbd_sJ _) h

theorem unit (hx : Collar a b x A) : Collar a b (A⁻¹ • x) 1 := by
  refine ⟨by price [], ?_, ?_⟩
  · wprice [hx.pos, hx.gross]
  · intro s hs
    filter_upwards [hx.localize s hs, hx.pos] with _ h hp
    rw [LinearMap.map_smul_of_tower, Pi.smul_apply]
    exact (h.rsmul _).mono (by rw [abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])

private theorem ends (hx : Collar a b x 1) :
    Ev (∀ t ∈ Set.Icc (a-cuff-cuff) (a+cuff), Ball 1 (atTime (trim a b x) t) 1) ∧
    Ev (∀ t ∈ Set.Icc (b-cuff) (b+cuff+cuff), Ball 1 (atTime (trim a b x) t) 1) := by
  have g : Ev (2*cuff ≤ halo) := by price []
  have h (t : Hy ℝ) (ht : Ev (|t - a| ≤ halo) ∨ Ev (|t - b| ≤ halo)) :
      Ev (Ball 1 (atTime (trim a b x) t) 1) :=
    (hx.gross.fits.and (hx.localize t ht)).mono fun h => slice_trim_bill h.1 h.2 a b
  constructor
  · exact ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      h t (.inl (by price [ht.mono fun h => h.1, ht.mono fun h => h.2, g]))
  · exact ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      h t (.inr (by price [ht.mono fun h => h.1, ht.mono fun h => h.2, g]))

private theorem ordered (hx : Collar a b x 1) (hy : Collar a b y 1)
    (hab : Ev (a ≤ b)) (hw : Ev (b - a ≤ Period.len / 2)) :
    Ev (‖flux a b x y‖ ≤ M ^ (0.47 : ℝ)) := by
  have cx : Coated x := hx.gross
  have cy : Coated y := hy.gross
  have gl := short_flux (cx.trim a b) (cy.trim a b)
    (a := a-cuff) (b := a) (by price []) (by price []) hx.ends.1 hy.ends.1
  have gr := short_flux (cx.trim a b) (cy.trim a b)
    (a := b) (b := b+cuff) (by price []) (by price []) hx.ends.2 hy.ends.2
  have h := (trim_period cx cy hw).mono fun h => congrArg norm h
  have e : Ev (‖flux a b x y‖ = ‖flux a b (trim a b x) (trim a b y) -
      (flux a b (trim a b x) (trim a b y) - flux a b x y)‖) :=
    .of_forall (by intro; rw [sub_sub_cancel])
  wprice [gl, gr, h, e, trim_flux cx cy hab (by price [hw, length_bounds])]

private theorem normalized (hx : Collar a b x 1) (hy : Collar a b y 1)
    (hw : Ev (|b - a| ≤ Period.len / 2)) :
    Ev (‖flux a b x y‖ ≤ M ^ (0.47 : ℝ)) := by
  by_cases hab : Ev (a ≤ b)
  · exact hx.ordered hy hab (by price [hw])
  · have h := hx.flip.ordered hy.flip (by price [hab]) (by price [hw])
    exact h.mono fun h => by
      rw [flux, integ, LinearMap.sub_apply, norm_sub_rev]
      exact h

/-- The flux estimate. -/
theorem bound (hx : Collar a b x A) (hy : Collar a b y B)
    (hw : Ev (|b - a| ≤ Period.len / 2)) :
    Ev (‖flux a b x y‖ ≤ M ^ (0.47 : ℝ) * A * B) := by
  have h := hx.unit.normalized hy.unit hw
  simp only [flux_rsmul_left, flux_rsmul_right, norm_smul, Real.norm_eq_abs] at h
  price [h, hx.pos, hy.pos]

end Collar

variable [Pace] [Timing] [Span] [GoodSpan]

theorem edge (hx : Collar anchor t x A) (hy : Collar anchor t y B) (ht : Ev (t ∈ heart')) :
    Ev (‖flux anchor t x y‖ ≤ M ^ (0.47 : ℝ) * A * B) :=
  hx.bound hy (by price [heart_size ht, length_bounds])

end Energy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
