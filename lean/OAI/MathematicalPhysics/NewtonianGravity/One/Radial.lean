module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Specs
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Radial
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.One.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Radial speed limit: transfers and consequences

Paper I, SA.

1. From the speed limits, deduce bounds on the radius with logarithmic
   losses at the spatial powers 6/5 for five bodies and 3 for six.
2. Transfer joint speed limits to all the levels, with both sides
   and arbitrary mass normalization.
3. Sharpness, assuming the realization theorem.

For (1) we only use a general calculus bound on times of radial doubling,
so this does not depend on (2). In (2) we work with an explicitly measurable
form of the bound, applying disintegration to bounds in the centered frame.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.SA

open Filter MeasureTheory Real Set

/-! ## Statements -/

@[expose] public section
noncomputable section

/-- The three cases; `Pace n d p q` means `n` bodies, dimension `d`, and
radial-speed exponent `p/q`. We use the exponents as they occur in
our volume budget without necessarily reducing the fraction. -/
inductive Pace : ℕ → ℕ → ℕ → ℕ → Prop where
  | five : Pace 5 3 1 6
  | six : Pace 6 3 4 3
  | plane : Pace 5 2 2 2

/-- Power law with log factor. -/
def profile (α κ x : ℝ) : ℝ :=
  x ^ α * Real.log x ^ κ

variable {n d : ℕ} (m : Mass (Fin n)) (s : Side) (z : Phase (Fin n) d)

/-- Radius in the center-of-mass frame. -/
def distance (t : ℝ) :=
  m.radius (m.central ((m.vf d).flow (s.time t) z).1)

/-- Its rate of change (elapsed time going out this end). -/
def speed (t : ℝ) :=
  s.time (m.radSpeed (m.centralPhase ((m.vf d).flow (s.time t) z)))

/-- Eventual speed bound if anomalous. -/
def SpeedOK (α C : ℝ) : Prop :=
  m.Anomalous s z →
  ∀ᶠ t in (m.vf d).endFilter s z,
    0 < speed m s z t ∧
    speed m s z t ≤ profile α C (distance m s z t)

/-- Eventual radial speed bound (Paper I, theorem in SA). For either end
the speed is expressed in outgoing time so that an expanding
motion toward that end has positive speed. The log exponent depends
only on the masses. -/
def SpeedLimits : Prop :=
  ∀ {n} {m : Mass (Fin n)}, m.Pos →
    ∃ C, ∀ {d p q}, Pace n d p q → ∀ l : Level d,
      ∀ᵐ z ∂m.vol l, ∀ s, SpeedOK m s z ((p : ℝ) / q) C

/-! ### Interface within SA -/

/-- Radial upper bound for trajectories in their given frame. -/
def Bound (m : Mass (Fin n)) (α C : ℝ)
    (z : Phase (Fin n) d) : Prop :=
  m.Anomalous .future z →
  ∀ᶠ t in (m.vf d).endFilter .future z,
    let y := (m.vf d).flow t z
    m.radSpeed y ≤ profile α C (m.radius y.1)

/-- Radial upper bound on joint volumes. -/
def JointSpeeds : Prop :=
  ∀ {n d p q}, Pace n d p q → ∀ {m : Mass (Fin n)}, m.Pos → m.total = 1 →
    ∃ C, 0 ≤ C ∧ ∀ e (j : Biv d),
      ∀ᵐ z ∂m.vol (.joint e j), Bound m ((p : ℝ) / q) C z

end
end

/-! ## Consequences -/

variable {α β κ : ℝ}

/-! ### Power laws with logarithmic losses -/

namespace profile

variable {x y : ℝ}

lemma pos (hx : 1 < x) (α κ : ℝ) : 0 < profile α κ x :=
  mul_pos (rpow_pos_of_pos (one_pos.trans hx) _) (rpow_pos_of_pos (log_pos hx) _)

lemma log_eq (hx : 1 < x) (α κ : ℝ) :
    log (profile α κ x) = α * log x + κ * log (log x) := by
  have hp := one_pos.trans hx
  have hl := log_pos hx
  rw [profile, log_mul (rpow_pos_of_pos hp _).ne' (rpow_pos_of_pos hl _).ne',
    log_rpow hp, log_rpow hl]

lemma mono (ha : 0 ≤ α) (hk : 0 ≤ κ) (hx : 1 < x) (h : x ≤ y) :
    profile α κ x ≤ profile α κ y := by
  have hp := one_pos.trans hx
  exact mul_le_mul (rpow_le_rpow hp.le h ha)
    (rpow_le_rpow (log_pos hx).le (log_le_log hp h) hk)
    (rpow_nonneg (log_pos hx).le _) (rpow_nonneg (hp.le.trans h) _)

lemma zero (α x : ℝ) : profile α 0 x = x ^ α := by
  rw [profile, rpow_zero, mul_one]

lemma small (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x in atTop, a + b * log x ≤ c * x := by
  have h := (Asymptotics.isLittleO_const_id_atTop a).add (isLittleO_log_id_atTop.const_mul_left b)
  filter_upwards [h.def hc, eventually_ge_atTop 0] with x hx hx'
  rw [id_eq, norm_eq_abs (r := x), abs_of_nonneg hx'] at hx
  exact (le_abs_self _).trans hx

lemma compare {b : ℝ} (hb : 0 < b) (h : α < β) (κ κ' : ℝ) :
    ∀ᶠ x in atTop, b * profile α κ x ≤ profile β κ' x := by
  filter_upwards [tendsto_log_atTop.eventually (small (log b) (κ - κ') (sub_pos.mpr h)),
    eventually_gt_atTop 1] with x hz hx
  rw [← log_le_log_iff (mul_pos hb (pos hx _ _)) (pos hx _ _),
    log_mul hb.ne' (pos hx _ _).ne', log_eq hx, log_eq hx]
  est [hz]

lemma absorb {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) (hk : 0 ≤ κ) :
    ∀ᶠ x in atTop, b * profile α κ (a * x) ≤ profile α (κ + 1) x := by
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop a,
    (tendsto_id.const_mul_atTop ha).eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually
      (eventually_ge_atTop (log b + α * log a + κ * log 2))] with x hx hx' hy hz
  have hp := one_pos.trans hx
  rw [id_eq] at hy
  rw [Function.comp_apply] at hz
  have h : log (a * x) ≤ 2 * log x := by
    rw [log_mul ha.ne' hp.ne']
    est [log_le_log ha hx']
  have h' := log_le_log (log_pos hy) h
  rw [log_mul two_ne_zero (log_pos hx).ne'] at h'
  rw [← log_le_log_iff (mul_pos hb (pos hy _ _)) (pos hx _ _),
    log_mul hb.ne' (pos hy _ _).ne', log_eq hy, log_eq hx]
  est [hz, mul_le_mul_of_nonneg_left h' hk, congrArg (α * ·) (log_mul ha.ne' hp.ne')]

/-- Power-log inversion, on logs. -/
lemma inversion_aux (hb : 0 < β) (hk : 0 ≤ κ) {r : ℝ} (hr : 0 < r) (hx : 1 ≤ x)
    (hlarge : 2 * β ≤ x) (hsmall : 2 * β * κ * log r ≤ r) :
    (r ≤ x + ((1 - β⁻¹) * r + κ * log r) →
      r ≤ β * x + 2 * β * κ * log x) ∧
    (r ≤ -x + ((1 + β⁻¹) * r + κ * log r) →
      β * x + -(2 * β * κ) * log x ≤ r) := by
  have h := mul_inv_cancel_left₀ hb.ne' r
  have hp := zero_lt_one.trans_le hx
  rcases le_or_gt r (2 * β * x) with hi | hi
  · have hl := log_le_log hr (hi.trans (mul_le_mul_of_nonneg_right hlarge hp.le))
    rw [log_mul hp.ne' hp.ne'] at hl
    have hh := mul_le_mul_of_nonneg_left hl (mul_nonneg hb.le hk)
    constructor <;> intro he <;> est [h, hh, mul_le_mul_of_nonneg_left he hb.le]
  constructor
  · intro he
    exfalso
    est [h, hi, hsmall, mul_le_mul_of_nonneg_left he hb.le]
  · intro _
    est [hi, mul_pos hb hp, mul_nonneg (mul_nonneg hb.le hk) (log_nonneg hx)]

lemma inversion (hb : 0 < β) (hk : 0 ≤ κ) {F : Filter ℝ} {R X : ℝ → ℝ}
    (hr : Tendsto R F atTop) (hx : Tendsto X F atTop) :
    ∀ᶠ t in F,
      (R t ≤ X t * profile (1 - β⁻¹) κ (R t) → R t ≤ profile β (2 * β * κ) (X t)) ∧
      (R t ≤ (X t)⁻¹ * profile (1 + β⁻¹) κ (R t) → profile β (-(2 * β * κ)) (X t) ≤ R t) := by
  filter_upwards [hr.eventually (eventually_gt_atTop 1), hx.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp hr).eventually (small 0 (2 * β * κ) zero_lt_one),
    (tendsto_log_atTop.comp hx).eventually (eventually_ge_atTop (max 1 (2 * β)))]
    with t hr hx hsmall hlarge
  rw [zero_add, one_mul] at hsmall
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hlarge
  have rp := one_pos.trans hr
  have xp := one_pos.trans hx
  have ip := inv_pos.mpr xp
  rw [← log_le_log_iff rp (mul_pos xp (pos hr _ _)),
    ← log_le_log_iff rp (mul_pos ip (pos hr _ _)),
    ← log_le_log_iff rp (pos hx _ _), ← log_le_log_iff (pos hx _ _) rp,
    log_mul xp.ne' (pos hr _ _).ne', log_mul ip.ne' (pos hr _ _).ne', log_inv,
    log_eq hr, log_eq hr, log_eq hx, log_eq hx]
  exact inversion_aux hb hk (log_pos hr) h₁ h₂ hsmall

end profile

/-! ### Time needed for radial growth -/

section

open Topology

structure Control (R V : ℝ → ℝ) (α κ t : ℝ) : Prop where
  large : 1 < R t
  deriv : HasDerivAt R (V t) t
  lo : 0 < V t
  hi : V t ≤ profile α κ (R t)

variable {R V : ℝ → ℝ}

lemma increment (hα : 0 ≤ α) (hk : 0 ≤ κ) {a b d : ℝ}
    (h : ∀ t ∈ Icc a b, Control R V α κ t) (hab : a ≤ b) (hd : b - a ≤ d) :
    R b - R a ≤ d * profile α κ (R b) := by
  have hb := right_mem_Icc.mpr hab
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (profile.pos (h b hb).large _ _).le)
  obtain rfl | hlt := hab.eq_or_lt
  · rw [sub_self, sub_self, zero_mul]
  have hc : ContinuousOn R (Icc a b) := fun t ht =>
    (h t ht).deriv.continuousAt.continuousWithinAt
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
    (fun t ht => (h t (interior_subset ht)).deriv.hasDerivWithinAt)
    (fun t ht => (h t (interior_subset ht)).lo.le)
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope R V hlt hc
    fun t ht => (h t (Ioo_subset_Icc_self ht)).deriv
  rw [← div_le_iff₀' (sub_pos.mpr hlt), ← eq]
  have ht' := Ioo_subset_Icc_self ht
  exact (h t ht').hi.trans (profile.mono hα hk (h t ht').large (mono ht' hb ht'.2))

/-- Lower bound on time elapsed, absorbing constants into a log.
Use the increment above a fixed starting level. -/
lemma elapsed (hα : 0 ≤ α) (hk : 0 ≤ κ) (hr : Tendsto R atTop atTop)
    (h : ∀ᶠ t in atTop, Control R V α κ t) :
    ∀ᶠ t in atTop, R t ≤ t * profile α (κ + 1) (R t) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 0))
  have p := (ha a le_rfl).2
  filter_upwards [eventually_ge_atTop a, hr.eventually (eventually_ge_atTop (2 * R a)),
    hr.eventually (profile.absorb one_pos two_pos α hk)] with t ht high absorb
  rw [one_mul] at absorb
  apply le_trans _ (mul_le_mul_of_nonneg_left absorb (p.trans ht))
  have inc := increment hα hk (fun u hu => (ha u hu.1).1) ht (sub_le_self t p)
  est [high, inc]

/-- Lower bound on time remaining. Use the increment to a doubling. -/
lemma remaining (hα : 0 ≤ α) (hk : 0 ≤ κ) {T : ℝ} (hr : Tendsto R (𝓝[<] T) atTop)
    (h : ∀ᶠ t in 𝓝[<] T, Control R V α κ t) :
    ∀ᶠ t in 𝓝[<] T, R t ≤ (T - t) * profile α (κ + 1) (R t) := by
  obtain ⟨a, ha, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT ha,
    hr.eventually (profile.absorb two_pos one_pos α hk)] with t ht absorb
  rw [one_mul] at absorb
  apply le_trans _ (mul_le_mul_of_nonneg_left absorb (sub_nonneg.mpr ht.2.le))
  obtain ⟨c, high, htc, hc⟩ := ((hr.eventually (eventually_ge_atTop (2 * R t))).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.2))).exists
  have ctrl (u) (hu : u ∈ Icc t c) : Control R V α κ u :=
    h ⟨ht.1.trans_le hu.1, hu.2.trans_lt hc⟩
  have low : R t ≤ 2 * R t := le_mul_of_one_le_left
    (one_pos.trans (ctrl t (left_mem_Icc.mpr htc.le)).large).le one_le_two
  obtain ⟨b, hb, eq⟩ := intermediate_value_Icc htc.le
    (fun u hu => (ctrl u hu).deriv.continuousAt.continuousWithinAt) ⟨low, high⟩
  have inc := increment hα hk (fun u hu => ctrl u ⟨hu.1, hu.2.trans hb.2⟩) hb.1
    (sub_le_sub_right (hb.2.trans hc.le) t)
  rwa [eq, two_mul, add_sub_cancel_right, ← two_mul] at inc

end

/-! ### Centered distance along an end -/

variable {n d : ℕ} {m : Mass (Fin n)} {s : Side} {z : Phase (Fin n) d} {C : ℝ}

lemma filter_center (m : Mass (Fin n)) (s : Side) (z : Phase (Fin n) d) :
    (m.vf d).endFilter s (m.centralPhase z) = (m.vf d).endFilter s z :=
  congrArg endFilter (m.life_centralPhase s z)

lemma anomalous_center :
    m.Anomalous s (m.centralPhase z) ↔ m.Anomalous s z := by
  rw [Mass.Anomalous, m.centralPhase_eq, m.super_galilean, m.explosive_galilean, Mass.Anomalous]

section

variable [Nontrivial (Fin n)]

public lemma tendsto_distance (hm : m.Pos) (h : m.Anomalous s z) :
    Tendsto (distance m s z) ((m.vf d).endFilter s z) atTop := by
  have hr := (anomalous_center.mpr h).tendsto_radius hm
  simp only [filter_center, m.flow_centralPhase] at hr
  exact hr

/-- `speed` is outgoing rate of change of `distance`. -/
public theorem hasDerivAt_distance (hm : m.Pos) {t : ℝ} (ht : s.time t ∈ (m.vf d).times z) :
    HasDerivAt (distance m s z) (speed m s z t) t := by
  rw [← m.times_centralPhase] at ht
  have h := hm.hasDerivAt_radius ht
  simp only [m.flow_centralPhase] at h
  cases s
  · exact h
  · have hh : HasDerivAt Side.past.time (-1) t := (hasDerivAt_id t).neg
    have h' := h.scomp t hh
    rw [neg_one_smul] at h'
    exact h'

public lemma SpeedOK.mono (ok : SpeedOK m s z α C) (hm : m.Pos)
    (hab : α ≤ β) (hk : C ≤ κ) : SpeedOK m s z β κ := by
  intro h
  have high := tendsto_distance hm h
  filter_upwards [ok h, high.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp high).eventually (eventually_ge_atTop 1)] with t hv hr hl
  exact ⟨hv.1, hv.2.trans (mul_le_mul (rpow_le_rpow_of_exponent_le hr.le hab)
    (rpow_le_rpow_of_exponent_le hl hk) (rpow_nonneg (log_pos hr).le _)
    (rpow_nonneg (one_pos.trans hr).le _))⟩

lemma SpeedOK.ctrl (ok : SpeedOK m s z α C) (hm : m.Pos) (h : m.Anomalous s z)
    (hab : α ≤ β) :
    ∀ᶠ t in (m.vf d).endFilter s z, Control (distance m s z) (speed m s z) β |C| t := by
  filter_upwards [(tendsto_distance hm h).eventually (eventually_gt_atTop 1),
    ok.mono hm hab (le_abs_self _) h,
    (m.vf d).eventually_time_mem_times s h.mem] with t hr hv ht
  exact ⟨hr, hasDerivAt_distance hm ht.2, hv.1, hv.2⟩

omit [Nontrivial (Fin n)] in
lemma normal_distance (h : m.Normal s z) (hb : 1 < β) (κ : ℝ) :
    ∀ᶠ t in atTop, distance m s z t ≤ profile β κ t := by
  obtain ⟨v, hv⟩ := h.2.2
  have hr := (m.continuous_radius.tendsto _).comp ((m.central.continuous.tendsto v).comp hv)
  obtain ⟨b, hb'⟩ := exists_gt (m.radius (m.central v))
  filter_upwards [hr.eventually (ge_mem_nhds hb'), eventually_gt_atTop 0,
    profile.compare ((m.radius_nonneg _).trans_lt hb') hb 0 κ] with t hᵣ ht cmp
  rw [Function.comp_apply, Function.comp_apply, map_smul, m.radius_smul,
    abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht] at hᵣ
  rw [profile.zero, rpow_one, mul_comm] at cmp
  exact hᵣ.trans cmp

/-! ### Bounds on distance and powers -/

/-- For example, spatial five-body case, α = 1/6, β = 6/5. -/
public theorem SpeedOK.upper (ok : SpeedOK m s z α C) (hm : m.Pos)
    (h : m.Normal s z ∨ m.Super s z) (hb : 1 < β) (ha : α ≤ 1 - β⁻¹) :
    ∀ᶠ t in atTop, distance m s z t ≤ profile β (2 * β * (|C| + 1)) t := by
  rcases h with h | h
  · exact normal_distance h hb _
  have hr := tendsto_distance hm (Or.inl h)
  have ctrl := ok.ctrl hm (Or.inl h) ha
  rw [VF.endFilter, h.2.1, endFilter_top] at hr ctrl
  have nonneg := sub_nonneg.mpr (inv_le_one_of_one_le₀ hb.le)
  filter_upwards [elapsed nonneg (abs_nonneg C) hr ctrl,
    profile.inversion (one_pos.trans hb) (add_nonneg (abs_nonneg C) zero_le_one) hr tendsto_id]
    with t he hi using hi.1 he

/-- For example, spatial six-body case, α = 4/3, β = 3. -/
public theorem SpeedOK.lower (ok : SpeedOK m s z α C) (hm : m.Pos)
    (h : m.Explosive s z) (hb : 0 < β) (ha : α ≤ 1 + β⁻¹) :
    ∀ᶠ t in (m.vf d).endFilter s z,
      profile β (-(2 * β * (|C| + 1))) (m.endScale s z t) ≤ distance m s z t := by
  have hr := tendsto_distance hm (Or.inr h)
  have ctrl := ok.ctrl hm (Or.inr h) ha
  have hi := profile.inversion hb (add_nonneg (abs_nonneg C) zero_le_one)
    hr (m.endScale_tendsto s z)
  rw [VF.endFilter, endFilter_of_ne_top h.2.1] at hr ctrl hi ⊢
  filter_upwards [remaining (add_nonneg zero_le_one (inv_pos.mpr hb).le)
    (abs_nonneg C) hr ctrl, hi] with t he hi
  apply hi.2
  rw [Mass.endScale, ite_eq_right h.2.1, inv_inv]
  exact he

public theorem SpeedOK.lowerPower (ok : SpeedOK m s z α C) (hm : m.Pos)
    (h : m.Explosive s z) (hb : 0 < β) (ha : α ≤ 1 + β⁻¹) :
    (β : EReal) ≤ m.lowerPower s z := by
  by_contra! hf
  obtain ⟨γ, hlo, hγ⟩ := EReal.exists_between_coe_real hf
  apply hlo.not_ge
  apply Mass.le_lowerPower_of_eventually
  have hp := sqrt_pos.mpr hm.total_pos
  have cmp := profile.compare hp (EReal.coe_lt_coe_iff.mp hγ) 0 (-(2 * β * (|C| + 1)))
  filter_upwards [ok.lower hm h hb ha, (m.endScale_tendsto s z).eventually cmp] with t hr hc
  rw [profile.zero] at hc
  apply le_of_mul_le_mul_left _ hp
  apply (hc.trans hr).trans
  rw [Mass.endDiam, ← m.diameter_central]
  exact hm.radius_le_diameter (hm.cm_central _)

public theorem SpeedOK.upperPower (ok : SpeedOK m s z α C) (hm : m.Pos)
    (h : m.Super s z) (hb : 1 < β) (ha : α ≤ 1 - β⁻¹) :
    m.upperPower s z ≤ (β : EReal) := by
  by_contra! hf
  obtain ⟨γ, hγ, hhi⟩ := EReal.exists_between_coe_real hf
  apply hhi.not_ge
  refine limsup_le_of_le (h := ?_)
  have hd := (show m.Anomalous s z from .inl h).tendsto_diameter
  rw [VF.endFilter, h.2.1, endFilter_top] at hd ⊢
  have hp := div_pos two_pos (sqrt_pos.mpr hm.minMass_pos)
  filter_upwards [eventually_gt_atTop 1, hd.eventually (eventually_gt_atTop 0),
    ok.upper hm (.inr h) hb ha,
    profile.compare hp (EReal.coe_lt_coe_iff.mp hγ) (2 * β * (|C| + 1)) 0]
    with t ht hd hr hc
  rw [EReal.coe_le_coe_iff, Mass.power, Mass.endScale, ite_eq_left h.2.1,
    div_le_iff₀ (log_pos ht), ← log_rpow (one_pos.trans ht)]
  apply log_le_log hd
  rw [profile.zero] at hc
  apply le_trans _ ((mul_le_mul_of_nonneg_left hr hp.le).trans hc)
  rw [← m.diameter_central]
  exact hm.diameter_le_radius _

end

/-! ## Transfer -/

section

variable [Nontrivial (Fin n)]

/-- Undo the normalization of masses. -/
lemma scale_bound {m' : Mass (Fin n)} {a : ℝ} (u : UnitChange m m' a)
    (hc : 0 ≤ C) (ok : Bound m' α C (a • z)) :
    Bound m α (C + 1) z := by
  have pa := pow_pos u.pos 5
  let b := √(a ^ 5)
  have pb : 0 < b := sqrt_pos.mpr pa
  have sq : b * b = a ^ 5 := mul_self_sqrt pa.le
  have pair (x y : Config (Fin n) d) :
      m'.pairing (a • x) (a • y) = a ^ 5 * m.pairing x y := by
    rw [Mass.pairing_apply, Mass.pairing_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [u.eq, Pi.smul_apply, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  have r (x : Config (Fin n) d) : m'.radius (a • x) = b * m.radius x := by
    rw [Mass.radius, Mass.inertia, pair, sqrt_mul pa.le]
    rfl
  have v (y : Phase (Fin n) d) : m'.radSpeed (a • y) = b * m.radSpeed y := by
    rw [Mass.radSpeed, Prod.smul_fst, Prod.smul_snd, pair, r, ← sq, mul_assoc,
      mul_div_mul_left _ _ pb.ne', mul_div_assoc]
    rfl
  intro h
  have h' : m'.Anomalous .future (a • z) := by
    rw [Mass.Anomalous, u.super, u.explosive]
    exact h
  have high := h.tendsto_radius u.mass
  have ok' := ok h'
  rw [u.endFilter] at ok'
  filter_upwards [ok', high.eventually (profile.absorb pb (inv_pos.mpr pb) α hc)] with t good cmp
  dsimp only at good ⊢
  rw [(u.equations z).2, v, Prod.smul_fst, r] at good
  exact ((le_inv_mul_iff₀ pb).mpr good).trans cmp

lemma imp_measurable {X : Type} [MeasurableSpace X] {P Q : X → Prop}
    (hp : MeasurableSet {x | P x}) (hq : MeasurableSet {x : Subtype P | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  obtain ⟨s, hs, hs'⟩ := hq
  refine (hp.imp (p := P) (q := fun x => x ∈ s) hs).congr (Set.ext fun x => ?_)
  exact imp_congr_right (fun h => Set.ext_iff.mp hs' ⟨x, h⟩)

lemma measurable_bound (hm : m.Pos) (α C : ℝ) :
    MeasurableSet {z : Phase (Fin n) d | Bound m α C z} := by
  have ha : MeasurableSet {z : Phase (Fin n) d | m.Anomalous .future z} :=
    (m.measurableSet_super _).union (m.measurableSet_explosive _)
  let test (y : Phase (Fin n) d) :=
    (m.radSpeed y, profile α C (m.radius y.1))
  have cp : Continuous (fun y : Phase (Fin n) d => m.pairing y.1 y.2) :=
    (m.pairing.continuous.comp continuous_fst).clm_apply continuous_snd
  have cr : Continuous (fun y : Phase (Fin n) d => m.radius y.1) :=
    m.continuous_radius.comp continuous_fst
  have meas : Measurable test :=
    (cp.measurable.div cr.measurable).prodMk
      ((cr.measurable.pow_const α).mul (cr.measurable.log.pow_const C))
  have cont (y : Phase (Fin n) d) (hy : 1 < m.radius y.1) : ContinuousAt test y :=
    have cn := cr.continuousAt (x := y)
    have ne := (one_pos.trans hy).ne'
    (cp.continuousAt.div cn ne).prodMk
      ((cn.rpow_const (.inl ne)).mul ((cn.log ne).rpow_const (.inl (log_pos hy).ne')))
  refine imp_measurable ha ?_
  refine measurableSet_eventually_end
    (f := fun z t => test ((m.vf d).flow t (Subtype.val z)))
    (((m.vf d).measurable_life .future).comp measurable_subtype_coe)
    (fun t => meas.comp (((m.vf d).measurable_flow_const t).comp measurable_subtype_coe)) ?_
    (isClosed_le continuous_fst continuous_snd)
  rintro ⟨z, hz⟩
  filter_upwards [(m.vf d).eventually_time_mem_times .future hz.mem,
    (hz.tendsto_radius hm).eventually (eventually_gt_atTop 1)] with t ht hr
  exact (cont _ hr).comp (f := fun t => (m.vf d).flow t z)
    ((m.vf d).hasDerivAt_flow ht.2).continuousAt

omit [Nontrivial (Fin n)] in
lemma past_iff :
    SpeedOK m .past z α C ↔ SpeedOK m .future (reversePhase z) α C := by
  simp only [SpeedOK, VF.endFilter, m.life_reversePhase,
    Mass.Anomalous, m.super_reversePhase, m.explosive_reversePhase,
    speed, distance, m.flow_reversePhase, reversePhase_fst,
    Mass.radSpeed, Mass.centralPhase_fst, Mass.centralPhase_snd, reversePhase_snd,
    map_neg, neg_div]
  rfl

lemma future_iff (hm : m.Pos) :
    SpeedOK m .future z α C ↔ Bound m α C (m.centralPhase z) := by
  unfold SpeedOK Bound
  rw [← anomalous_center (z := z), ← filter_center _ _ z]
  simp only [m.flow_centralPhase]
  refine ⟨fun h a => (h a).mono fun _ => And.right, ?_⟩
  intro h a
  have pos := (a.tendsto_radSpeed hm).eventually (eventually_gt_atTop 0)
  simp only [m.flow_centralPhase] at pos
  exact pos.and (h a)

public theorem measurableSet_speedOK (hm : m.Pos) (s : Side) (α C : ℝ) :
    MeasurableSet {z : Phase (Fin n) d | SpeedOK m s z α C} := by
  have future : MeasurableSet {z : Phase (Fin n) d | SpeedOK m .future z α C} := by
    simp only [future_iff hm]
    exact (measurable_bound hm α C).preimage m.centralPhase.continuous.measurable
  cases s
  · exact future
  · simp only [past_iff]
    exact future.preimage reversePhase.continuous.measurable

lemma transfer_levels (hm : m.Pos) (hd : d = 2 ∨ d = 3)
    (joint : ∀ e (j : Biv d), ∀ᵐ z ∂m.vol (.joint e j), Bound m α C z) (l : Level d) :
    ∀ᵐ z ∂m.vol l, ∀ s, SpeedOK m s z α C := by
  have future (L : Level d) : ∀ᵐ z ∂m.vol L, SpeedOK m .future z α C := by
    rw [ae_iff]
    refine hm.vol_eq_zero hd L (measurableSet_speedOK hm _ α C).compl ?_ ?_
    · intro w z _
      apply not_congr
      rw [future_iff hm, hm.centralPhase_galilean, future_iff hm]
    · intro e j
      rw [← ae_iff]
      filter_upwards [m.ae_mem_locus (.joint e j), joint e j] with z hz ok
      rw [future_iff hm, hm.centralPhase_of_com_zero (m.mem_locus_joint.mp hz).2.1]
      exact ok
  filter_upwards [future l, (m.transform_reverse l).ae_vol_iff.mp (future l.reverse)] with z f p s
  cases s
  · exact f
  · exact past_iff.mpr p

end

public theorem JointSpeeds.limits (speeds : JointSpeeds) : SpeedLimits := by
  intro n m hm
  let I : Set (ℕ × ℕ × ℕ) := {i | Pace n i.1 i.2.1 i.2.2}
  have fin : I.Finite := by
    refine (Set.toFinite ({(3, 1, 6), (3, 4, 3), (2, 2, 2)} : Set (ℕ × ℕ × ℕ))).subset ?_
    rintro ⟨d, p, q⟩ pace
    change Pace n d p q at pace
    cases pace <;> simp
  suffices h : ∀ᶠ C in atTop, ∀ i ∈ I, ∀ l : Level i.1, ∀ᵐ z ∂m.vol l, ∀ s,
      SpeedOK m s z ((i.2.1 : ℝ) / i.2.2) C by
    obtain ⟨C, ok⟩ := h.exists
    exact ⟨C, fun {d p q} => ok (d, p, q)⟩
  apply fin.eventually_all.mpr
  rintro ⟨d, p, q⟩ pace
  change Pace n d p q at pace
  have hn : 2 ≤ n := by cases pace <;> decide
  have hd : d = 2 ∨ d = 3 := by cases pace <;> decide
  have := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨m', a, u, total⟩ := UnitChange.normalize hn hm
  obtain ⟨C, hc, good⟩ := speeds pace u.mass' total
  filter_upwards [eventually_ge_atTop (C + 1)] with C' le l
  refine (transfer_levels hm hd ?_ l).mono fun _ ok s => (ok s).mono hm le_rfl le
  exact fun e j => (u.ae (.joint e j) (good _ _)).mono fun _ => scale_bound u hc

/-! ## Sharpness -/

open Topology

variable {l : Level d}

lemma fail (real : RealizationAt m l) (p : Prescription) (hp : p.Valid n d)
    (bad : ∀ s (z : Phase (Fin n) d), p.Holds m s z → ∀ C, ¬SpeedOK m s z α C) :
    m.vol l {z | ∀ s C, ¬SpeedOK m s z α C} = ⊤ := by
  refine top_unique ((real p p hp hp).symm.trans_le (measure_mono ?_))
  intro z hz s
  cases s
  · exact bad _ _ hz.2
  · exact bad _ _ hz.1

lemma rat_valid {A : Set ℝ} {q : ℚ} (hq : (q : ℝ) ∈ A) {P : Prop} :
    (Law.finite q q).Valid n A P :=
  have alg : IsAlgebraic ℚ (q : ℝ) := isAlgebraic_algebraMap q
  ⟨hq, hq, le_rfl, .inl ⟨alg, alg⟩⟩

lemma fail_super [Nontrivial (Fin n)] (real : RealizationAt m l) (hm : m.Pos)
    {b : ℝ} (hb : 1 < b) (ha : α < 1 - b⁻¹) (sub : Ioo 1 b ⊆ superInterior n d) :
    m.vol l {z | ∀ s C, ¬SpeedOK m s z α C} = ⊤ := by
  have hid : Tendsto (fun x => x) (𝓝[<] b) (𝓝 b) := tendsto_id'.mpr nhdsWithin_le_nhds
  have ht := (hid.inv₀ (one_pos.trans hb).ne').const_sub 1
  obtain ⟨β, hα, hβ, hβ'⟩ := ((ht.eventually (le_mem_nhds ha)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hb))).exists
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hβ'
  apply fail real (.super (.finite q q)) (rat_valid (n := n) (P := True) (sub ⟨hβ.trans hq, hq'⟩))
  intro s z hz C ok
  exact hq.not_ge (EReal.coe_le_coe_iff.mp (hz.2.2.1.symm.trans_le
    (ok.upperPower hm hz.1 hβ hα)))

lemma fail_explosive [Nontrivial (Fin n)] (real : RealizationAt m l) (hm : m.Pos)
    {b : ℝ} (hb : 0 < b) (ha : α < 1 + b⁻¹) (sub : Ioi b ⊆ explInterior n d) :
    m.vol l {z | ∀ s C, ¬SpeedOK m s z α C} = ⊤ := by
  have hid : Tendsto (fun x => x) (𝓝[>] b) (𝓝 b) := tendsto_id'.mpr nhdsWithin_le_nhds
  have ht := (hid.inv₀ hb.ne').const_add 1
  obtain ⟨β, hα, hβ⟩ := ((ht.eventually (le_mem_nhds ha)).and eventually_mem_nhdsWithin).exists
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show b < β from hβ)
  apply fail real (.explosive (.finite q q) (Ioi 0))
    ⟨rat_valid (sub hq), subset_rfl, measurableSet_Ioi, by rw [volume_Ioi]; exact ENNReal.zero_lt_top⟩
  intro s z hz C ok
  exact hq'.not_ge (EReal.coe_le_coe_iff.mp
    ((ok.lowerPower hm hz.1 (hb.trans hβ) hα).trans_eq hz.2.1.1))

/-- Sharpness from realization. For any smaller speed exponent,
failure with every log power on a set of infinite volume.
-/
public theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.One.RealizationAt.sharp (real :
    RealizationAt m l) (hm : m.Pos)
    {p q : ℕ} (pace : Pace n d p q) (ha : α < (p : ℝ) / q) :
    m.vol l {z | ∀ s C, ¬SpeedOK m s z α C} = ⊤ := by
  cases pace with
  | five =>
    exact fail_super real hm (b := 6 / 5) (by norm_num) (ha.trans_eq (by norm_num)) subset_rfl
  | six =>
    exact fail_explosive real hm (b := 3) (by norm_num) (ha.trans_eq (by norm_num)) subset_rfl
  | plane =>
    have ha' : α < 1 - 0 := ha.trans_eq (by norm_num)
    obtain ⟨b, hb, ha⟩ := ((eventually_gt_atTop 1).and
      ((tendsto_inv_atTop_zero.const_sub 1).eventually (lt_mem_nhds ha'))).exists
    exact fail_super real hm hb ha (fun _ h => h.1)

public theorem measurableSet_sharp [Nontrivial (Fin n)] (hm : m.Pos) (α : ℝ) :
    MeasurableSet {z : Phase (Fin n) d | ∀ s C, ¬SpeedOK m s z α C} := by
  have iff (z : Phase (Fin n) d) (s) :
      (∀ C, ¬SpeedOK m s z α C) ↔ (∀ k : ℕ, ¬SpeedOK m s z α k) :=
    ⟨fun h k => h _, fun h C ok => h _ (ok.mono hm le_rfl (Nat.le_ceil C))⟩
  simp only [iff, ofPred_forall]
  exact .iInter fun s => .iInter fun k => (measurableSet_speedOK hm s α k).compl

end OAI.MathematicalPhysics.NewtonianGravity.One.SA
