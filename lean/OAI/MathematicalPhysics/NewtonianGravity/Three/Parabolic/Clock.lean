module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Radial clock

Use monopole parameter κ, reference binary period T (both positive), and clock
normalization c = κ/T. At scale ε = 2^(-j) a reduced state with radius r > 0 and
radial velocity p is described by scaled velocity v = p/ε (or -p/ε
on the inbound leg), energy e = v²/2 - κ/(ε²r), and angular record.
Under `Forward v e`, the clock replaces v by the radial-Kepler travel time from zero to those
data, divided by T/ε³.

This works across the turn. In particular at fixed e < 0, reversing
orientation just subtracts the clock from twice its value at v = 0. At
any regular point the v derivative of the clock is -c/(v²/2-e)²,
consistent with advance by ε³ over scaled time Tε³ in the radial model.
The clock of a physical state scales like ε³ when
changing units. This gives an affine leading recurrence on a leg,
and makes the matching equation for the turn very simple.

Real identities for the chart used in the dyadic legs. The analytic/NC part is
separate.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

open Set Filter
open scoped Topology

variable {v w e c t : ℝ}

namespace Forward

theorem pos (h : Forward v e) : 0 < denom v e := h.1

theorem of_neg (he : e < 0) : Forward v e :=
  ⟨sub_pos.mpr (lt_of_lt_of_le he (by positivity)), Or.inl he⟩

theorem zero (hv : 0 < v) : Forward v 0 :=
  ⟨by unfold denom; rw [sub_zero]; positivity, Or.inr hv⟩

theorem mono (hv : Forward v e) (hw : v ≤ w) : Forward w e := by
  rcases hv.2 with he | hpos
  · exact of_neg he
  exact ⟨lt_of_lt_of_le hv.pos (by unfold denom; gcongr), Or.inr (lt_of_lt_of_le hpos hw)⟩

theorem eventually (h : Forward v e) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (v, e), Forward p.1 p.2 := by
  have hd : ContinuousAt (fun p : ℝ × ℝ => denom p.1 p.2) (v, e) := by
    unfold denom
    fun_prop
  unfold Forward
  apply (hd.eventually (lt_mem_nhds h.pos)).and
  rcases h.2 with h | h
  · exact (continuous_snd.continuousAt.eventually (gt_mem_nhds h)).mono fun _ => Or.inl
  · exact (continuous_fst.continuousAt.eventually (lt_mem_nhds h)).mono fun _ => Or.inr

theorem eventually_left (h : Forward v e) : ∀ᶠ w in 𝓝 v, Forward w e :=
  (continuousAt_id.prodMk_nhds continuousAt_const).eventually h.eventually

end Forward

theorem denom_scale (s v e : ℝ) : denom (s * v) (s ^ 2 * e) = s ^ 2 * denom v e := by
  unfold denom; ring

theorem Forward.scale {s : ℝ} (h : Forward v e) (hs : 0 < s) :
    Forward (s * v) (s ^ 2 * e) :=
  ⟨(denom_scale ..).symm ▸ mul_pos (pow_pos hs _) h.pos,
    h.2.imp (mul_neg_of_pos_of_neg (pow_pos hs _)) (mul_pos hs)⟩

private def D (v e u : ℝ) := ((v - 1) * u + 1) ^ 2 / 2 - e * u ^ 2
private def g (v e u : ℝ) := u ^ 2 / D v e u ^ 2
private def f (e w : ℝ) := (denom w e ^ 2)⁻¹

theorem clock_denom_pos (h : Forward v e) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < ((v - 1) * u + 1) ^ 2 / 2 - e * u ^ 2 := by
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0]; norm_num
  have : v * u ≤ (v - 1) * u + 1 := by linarith only [hu.2]
  rw [mul_comm v u] at this
  rw [mul_comm e]
  exact ((h.scale h0).mono this).pos

private lemma g_cont (h : Forward v e) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (g v e) u := by
  have hn : D v e u ≠ 0 := ne_of_gt (clock_denom_pos h hu)
  exact (continuousAt_id.pow _).div
    (by unfold D; fun_prop) (pow_ne_zero _ hn)

private lemma f_cont (h : Forward v e) : ContinuousAt (f e) v :=
  ((by unfold denom; fun_prop : ContinuousAt (fun w => denom w e) v).pow _).inv₀
    (pow_ne_zero _ h.pos.ne')

private lemma substitute (h : Forward v e) (hw : v ≤ w) :
    (∫ x in v..w, f e x) = ∫ u in (w - v + 1)⁻¹..1, g v e u := by
  let p (x : ℝ) := (x - v + 1)⁻¹
  have pos x (hx : x ∈ uIcc v w) : 1 ≤ x - v + 1 :=
    le_add_of_nonneg_left (sub_nonneg.mpr ((uIcc_of_le hw) ▸ hx : x ∈ Icc v w).1)
  have ne x hx := (zero_lt_one.trans_le (pos x hx)).ne'
  have hd x (hx : x ∈ uIcc v w) : HasDerivAt p (-(p x) ^ 2) x := by
    have k := (((hasDerivAt_id' x).sub_const v).add_const 1).inv (ne x hx)
    simpa only [p, inv_pow, neg_div, one_div] using! k
  have hg : ContinuousOn (g v e) (p '' uIcc v w) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (g_cont h ⟨inv_nonneg.mpr (zero_le_one.trans (pos x hx)),
      inv_le_one_of_one_le₀ (pos x hx)⟩).continuousWithinAt
  have ider := intervalIntegral.integral_comp_mul_deriv' hd
    (fun x hx => (((hd x hx).continuousAt.pow _).neg).continuousWithinAt) hg
  change _ = ∫ u in p w..1, g v e u
  have pv : p v = 1 := by simp [p]
  rw [← pv, intervalIntegral.integral_symm (p v) (p w), ← ider, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  change f e x = -(g v e (p x) * -(p x ^ 2))
  have rat : (v - 1) * p x + 1 = p x * x := by
    dsimp [p]
    field_simp [ne x hx]
    ring
  have de : D v e (p x) = p x ^ 2 * denom x e := by
    unfold D
    rw [rat, mul_comm e, ← denom_scale]
    rfl
  rw [mul_neg, neg_neg, f, g, de, mul_pow]
  have hn : p x ≠ 0 := inv_ne_zero (ne x hx)
  field_simp

private theorem clock_lim (h : Forward v e) (c : ℝ) :
    Tendsto (fun w => c * ∫ x in v..w, f e x) atTop (𝓝 (clock c v e)) := by
  have hg : ContinuousOn (g v e) (uIcc 0 1) := fun _ hx =>
    (g_cont h (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hx)).continuousWithinAt
  have hm : Measurable (g v e) := by unfold g D; fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_left hg.intervalIntegrable
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (g_cont h (left_mem_Icc.mpr zero_le_one))
  have ht : Tendsto (fun w => (w - v + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simp only [sub_eq_add_neg]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ tendsto_id))
  exact ((hd.continuousAt.tendsto.comp ht).const_mul c).congr'
    ((eventually_ge_atTop v).mono fun _ hw => congrArg (c * ·) (substitute h hw).symm)

private lemma f_int (hv : Forward v e) (hw : Forward w e) :
    IntervalIntegrable (f e) MeasureTheory.volume v w :=
  ContinuousOn.intervalIntegrable fun x hx =>
    (f_cont (by
      rcases min_le_iff.mp hx.1 with h | h
      exact hv.mono h
      exact hw.mono h)).continuousWithinAt

private lemma clock_add (hv : Forward v e) (hw : Forward w e) (c : ℝ) :
    clock c v e = (c * ∫ x in v..w, f e x) + clock c w e := by
  apply tendsto_nhds_unique (clock_lim hv c)
  exact ((clock_lim hw c).const_add _).congr' ((eventually_ge_atTop w).mono fun x hx =>
    (mul_add ..).symm.trans (congrArg (c * ·)
      (intervalIntegral.integral_add_adjacent_intervals
        (f_int hv hw) (f_int hw (hw.mono hx)))))

theorem Forward.hasDerivAt_clock (hv : Forward v e) (c : ℝ) :
    HasDerivAt (fun v => clock c v e) (-c / denom v e ^ 2) v := by
  have hm : Measurable (f e) := by unfold f denom; fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_left (f_int hv hv)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (f_cont hv)
  rw [div_eq_mul_inv, neg_mul, ← mul_neg]
  exact ((hd.const_mul c).add_const (clock c v e)).congr_of_eventuallyEq
    (hv.eventually_left.mono fun _ hw => clock_add hw hv c)

private lemma clock_zero_lim (hv : Forward v e) (c : ℝ) :
    Tendsto (fun w => clock c w e) atTop (𝓝 0) := by
  rw [← sub_self (clock c v e)]
  exact (tendsto_const_nhds.sub (clock_lim hv c)).congr'
    ((eventually_ge_atTop v).mono fun _ hw => sub_eq_iff_eq_add'.mpr
      (clock_add hv (hv.mono hw) c))

theorem Forward.clock_pos (hv : Forward v e) (hc : 0 < c) :
    0 < clock c v e := by
  have one := right_mem_Icc.mpr (zero_le_one' ℝ)
  have hD : 0 < D v e 1 := clock_denom_pos hv one
  exact mul_pos hc (intervalIntegral.integral_pos zero_lt_one
    (fun _ h => (g_cont hv h).continuousWithinAt)
    (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
    ⟨1, one, div_pos (sq_pos_of_pos zero_lt_one) (sq_pos_of_pos hD)⟩)

theorem Forward.clock_lt (hv : Forward v e) (hc : 0 < c) (hw : v < w) :
    clock c w e < clock c v e := by
  rw [clock_add hv (hv.mono hw.le)]
  apply lt_add_of_pos_left
  refine mul_pos hc (intervalIntegral.integral_pos hw
    (fun _ h => (f_cont (hv.mono h.1)).continuousWithinAt)
    (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
    ⟨v, left_mem_Icc.mpr hw.le, inv_pos.mpr (sq_pos_of_pos hv.pos)⟩)

theorem Forward.eq_of_clock_eq (hv : Forward v e) (hw : Forward w e) (hc : 0 < c)
    (h : clock c v e = clock c w e) : v = w :=
  le_antisymm (le_of_not_gt fun h' => (hw.clock_lt hc h').ne h)
    (le_of_not_gt fun h' => (hv.clock_lt hc h').ne h.symm)

theorem Forward.clock_scale (hv : Forward v e) (c : ℝ) {s : ℝ} (hs : 0 < s) :
    clock c (s * v) (s ^ 2 * e) = clock c v e / s ^ 3 := by
  apply tendsto_nhds_unique ((clock_lim (hv.scale hs) c).comp
    (tendsto_id.const_mul_atTop hs))
  apply ((clock_lim hv c).div_const (s ^ 3)).congr
  intro w
  change (c * ∫ x in v..w, f e x) / s ^ 3 =
    c * ∫ x in s * v..s * w, f (s ^ 2 * e) x
  have fun_eq : (fun x => f (s ^ 2 * e) (s * x)) = fun x => f e x / s ^ 4 := by
    funext x
    rw [f, denom_scale, mul_pow, ← pow_mul, mul_inv_rev, f, div_eq_mul_inv]
  have eq := intervalIntegral.integral_comp_mul_left (a := v) (b := w) (f (s ^ 2 * e)) hs.ne'
  rw [fun_eq, intervalIntegral.integral_div, smul_eq_mul, ← div_eq_inv_mul] at eq
  rw [←(eq_div_iff hs.ne').mp eq]
  field_simp

theorem clock_neg (he : e < 0) (c v : ℝ) :
    clock c (-v) e = 2 * clock c 0 e - clock c v e := by
  have even : (fun x => f e (-x)) = f e := by
    funext x
    unfold f denom
    rw [neg_sq]
  have eq := intervalIntegral.integral_comp_neg (a := 0) (b := v) (f e)
  rw [even, neg_zero] at eq
  have h : ∀ x, Forward x e := fun _ => Forward.of_neg he
  rw [clock_add (h (-v)) (h 0), ← eq, clock_add (h 0) (h v)]
  ring

theorem critical_neg (hc : 0 < c) : critical c < 0 :=
  neg_lt_zero.mpr (Real.rpow_pos_of_pos ((Forward.of_neg <| neg_neg_of_pos one_pos).clock_pos hc) _)

theorem clock_critical (hc : 0 < c) : clock c 0 (critical c) = 1 := by
  have h : Forward 0 (-1) := Forward.of_neg (neg_neg_of_pos one_pos)
  have hp := h.clock_pos hc
  have he := h.clock_scale c (Real.rpow_pos_of_pos hp (1 / 3))
  rw [mul_zero, mul_neg_one, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le] at he
  norm_num at he
  exact he.trans (div_self hp.ne')

/-- Model turnaround energy as a function of turnaround clock. -/
def turnEnergy (c t : ℝ) := critical c / t ^ (2 / 3 : ℝ)

theorem turnEnergy_one (c : ℝ) : turnEnergy c 1 = critical c := by
  rw [turnEnergy, Real.one_rpow, div_one]

theorem turnEnergy_neg (hc : 0 < c) (ht : 0 < t) : turnEnergy c t < 0 :=
  div_neg_of_neg_of_pos (critical_neg hc) (Real.rpow_pos_of_pos ht _)

theorem clock_turnEnergy (hc : 0 < c) (ht : 0 < t) : clock c 0 (turnEnergy c t) = t := by
  have he := (Forward.of_neg (v := 0) (critical_neg hc)).clock_scale c
    (Real.rpow_pos_of_pos ht (-(1 / 3)))
  rw [mul_zero, clock_critical hc, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul_natCast ht.le,
    neg_mul, neg_mul, Real.rpow_neg ht.le, Real.rpow_neg ht.le] at he
  norm_num at he
  rwa [turnEnergy, div_eq_inv_mul]

theorem Forward.down (h : Forward v e) {e' : ℝ} (le : e' ≤ e) :
    Forward v e' :=
  ⟨lt_of_lt_of_le h.pos (sub_le_sub_left le _), h.2.imp_left (lt_of_le_of_lt le)⟩

theorem Forward.clock_mono (hv : Forward v e) {e' : ℝ} (le : e' ≤ e) (hc : 0 ≤ c) :
    clock c v e' ≤ clock c v e := by
  apply le_of_tendsto_of_tendsto (clock_lim (hv.down le) c) (clock_lim hv c)
  filter_upwards [eventually_ge_atTop v] with w hw
  apply mul_le_mul_of_nonneg_left _ hc
  exact intervalIntegral.integral_mono_on hw (f_int (hv.down le) ((hv.down le).mono hw))
    (f_int hv (hv.mono hw)) fun x hx =>
      inv_anti₀ (pow_pos (hv.mono hx.1).pos _)
        (pow_le_pow_left₀ (hv.mono hx.1).pos.le (sub_le_sub_left le _) _)

/-! ## Inverse -/

namespace Regular

theorem pos (h : Regular c t e) : 0 < c := h.1

private theorem spec (h : Regular c t e) :
    Forward (velocity c t e) e ∧ clock c (velocity c t e) e = t := by
  rw [velocity, dite_eq_left h]
  exact h.2.choose_spec

theorem forward (h : Regular c t e) : Forward (velocity c t e) e := h.spec.1

theorem clock_velocity (h : Regular c t e) : clock c (velocity c t e) e = t := h.spec.2

theorem time_pos (h : Regular c t e) : 0 < t :=
  (h.forward.clock_pos h.pos).trans_eq h.clock_velocity

theorem radius_pos (h : Regular c t e) {κ : ℝ} (hk : 0 < κ) : 0 < radius κ c t e :=
  div_pos hk h.forward.pos

theorem of_le (hc : 0 < c) (hv : Forward v e) (ht : 0 < t) (h : t ≤ clock c v e) :
    Regular c t e := by
  obtain ⟨w, hw, ht'⟩ := ((eventually_ge_atTop v).and
    ((clock_zero_lim hv c).eventually (gt_mem_nhds ht))).exists
  have cont : ContinuousOn (fun x => clock c x e) (Icc v w) := fun x hx =>
    ((hv.mono hx.1).hasDerivAt_clock c).continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hw cont ⟨le_of_lt ht', h⟩
  exact ⟨hc, x, hv.mono hx.1, he⟩

theorem zero (hc : 0 < c) (ht : 0 < t) : Regular c t 0 := by
  have h := Forward.zero (v := 1) one_pos
  have pos := div_pos (h.clock_pos hc) ht
  have hp := Real.rpow_pos_of_pos pos (1 / 3)
  have eq := h.clock_scale c hp
  rw [mul_one, mul_zero, ← Real.rpow_mul_natCast pos.le] at eq
  norm_num at eq
  rw [div_div_cancel₀ (h.clock_pos hc).ne'] at eq
  exact ⟨hc, _, Forward.zero hp, eq⟩

theorem band (hc : 0 < c) (he : e ∈ Icc (critical c / 4) 0) (ht : 0 < t) (hle : t ≤ 8) :
    Regular c t e := by
  rcases he.2.eq_or_lt with rfl | he'
  · exact zero hc ht
  apply of_le hc (Forward.of_neg (v := 0) he') ht
  refine le_trans ?_ ((Forward.of_neg he').clock_mono he.1 hc.le)
  have eq := (Forward.of_neg (v := 0) (critical_neg hc)).clock_scale c
    (show 0 < (2 : ℝ)⁻¹ by positivity)
  rw [mul_zero, clock_critical hc, inv_pow, ← div_eq_inv_mul] at eq
  norm_num at eq
  exact hle.trans_eq eq.symm

theorem of_profile {Z} {z : Z} {y} (hc : 0 < c) (hy : y ∈ profile c z) :
    Regular c y.1 y.2.2 :=
  band hc hy.2.2 (lt_of_lt_of_le (by norm_num) hy.1.1) hy.1.2

end Regular

namespace Forward

theorem regular (h : Forward v e) (hc : 0 < c) : Regular c (clock c v e) e :=
  ⟨hc, v, h, rfl⟩

theorem velocity_clock (h : Forward v e) (hc : 0 < c) :
    velocity c (clock c v e) e = v :=
  (h.regular hc).forward.eq_of_clock_eq h hc (h.regular hc).clock_velocity

end Forward

namespace Regular

theorem scale (h : Regular c t e) {s : ℝ} (hs : 0 < s) :
    Regular c (t / s ^ 3) (s ^ 2 * e) := by
  rw [← h.clock_velocity, ← h.forward.clock_scale c hs]
  exact (h.forward.scale hs).regular h.pos

theorem velocity_scale (h : Regular c t e) {s : ℝ} (hs : 0 < s) :
    velocity c (t / s ^ 3) (s ^ 2 * e) = s * velocity c t e := by
  have eq := (h.forward.scale hs).velocity_clock h.pos
  rw [h.forward.clock_scale c hs, h.clock_velocity] at eq
  exact eq

theorem radius_scale (h : Regular c t e) {s : ℝ} (hs : 0 < s) (κ : ℝ) :
    radius κ c (t / s ^ 3) (s ^ 2 * e) = radius κ c t e / s ^ 2 := by
  unfold radius
  rw [h.velocity_scale hs, denom_scale, mul_comm, div_mul_eq_div_div]

theorem turn (h : Regular c t e) (he : e < 0) :
    Regular c (2 * clock c 0 e - t) e := by
  rw [← h.clock_velocity, ← clock_neg he]
  exact (Forward.of_neg he).regular h.pos

theorem velocity_turn (h : Regular c t e) (he : e < 0) :
    velocity c (2 * clock c 0 e - t) e = -velocity c t e := by
  have eq := (Forward.of_neg (v := -velocity c t e) he).velocity_clock h.pos
  rw [clock_neg he, h.clock_velocity] at eq
  exact eq

theorem radius_turn (h : Regular c t e) (he : e < 0) (κ : ℝ) :
    radius κ c (2 * clock c 0 e - t) e = radius κ c t e := by
  unfold radius denom
  rw [h.velocity_turn he, neg_sq]

end Regular

/-! ## Scaling and turn in knot coordinates -/

variable {Z : Type} {y : Knot Z}

def scale (s : ℝ) (y : Knot Z) : Knot Z := (y.1 / s ^ 3, y.2.1, s ^ 2 * y.2.2)

def turn (c : ℝ) (y : Knot Z) : Knot Z := (2 * clock c 0 y.2.2 - y.1, y.2)

theorem turn_involutive (c : ℝ) (y : Knot Z) : turn c (turn c y) = y :=
  Prod.ext (sub_sub_cancel ..) rfl

theorem orient_orient (b : Bool) (x : ℝ) : orient b (orient b x) = x := by
  cases b
  exact neg_neg x
  rfl

theorem orient_sq (b : Bool) (x : ℝ) : orient b x ^ 2 = x ^ 2 := by
  cases b
  exact neg_sq x
  rfl

theorem toReduced_scale (h : Regular c y.1 y.2.2) {s : ℝ} (hs : 0 < s)
    (κ : ℝ) (b : Bool) (ε : ℝ) :
    toReduced κ c b (ε / s) (scale s y) = toReduced κ c b ε y := by
  dsimp only [toReduced, scale]
  rw [h.velocity_scale hs, h.radius_scale hs, div_pow, div_div_div_cancel_right₀
    (pow_ne_zero 2 hs.ne'), mul_comm s, mul_assoc, mul_div_cancel₀ _ hs.ne']

theorem toReduced_turn (h : Regular c y.1 y.2.2) (he : y.2.2 < 0)
    (κ : ℝ) (b : Bool) (ε : ℝ) :
    toReduced κ c (!b) ε (turn c y) = toReduced κ c b ε y := by
  dsimp only [toReduced, turn]
  rw [h.velocity_turn he, h.radius_turn he, neg_mul]
  cases b
  · rfl
  · rw [orient, ite_eq_right (by decide), neg_neg]
    rfl

/-! ## Changing coordinates -/

variable {κ ε : ℝ} {b : Bool}

-- Chart domain on the reduced side (assuming κ, c, ε positive).
def Out (κ : ℝ) (b : Bool) (ε : ℝ) (x : Reduced Z) : Prop :=
  let v := orient b x.2.2 / ε
  Forward v (v ^ 2 / 2 - κ / (ε ^ 2 * x.2.1))

theorem Regular.energy_eq
    (h : Regular c y.1 y.2.2) (hε : 0 < ε) (κ : ℝ) (b : Bool) :
    (toReduced κ c b ε y).2.1 * (toReduced κ c b ε y).2.2 ^ 2 / 2 - κ
    = radius κ c y.1 y.2.2 * y.2.2 := by
  have hn := h.forward.pos.ne'
  dsimp only [toReduced, radius]
  rw [orient_sq]
  field_simp
  unfold denom
  ring

theorem out_toReduced (h : Regular c y.1 y.2.2) (hκ : 0 < κ) (b : Bool) (hε : 0 < ε) :
    Out κ b ε (toReduced κ c b ε y) := by
  dsimp only [Out, toReduced, radius]
  rw [orient_orient, mul_div_cancel_right₀ _ hε.ne', mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne'),
    div_div_cancel₀ hκ.ne', denom, sub_sub_cancel]
  exact h.forward

theorem toKnot_toReduced (h : Regular c y.1 y.2.2) (hκ : 0 < κ) (b : Bool)
    (hε : 0 < ε) :
    toKnot κ c b ε (toReduced κ c b ε y) = y := by
  dsimp only [toKnot, toReduced, radius]
  rw [orient_orient, mul_div_cancel_right₀ _ hε.ne', mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne'),
    div_div_cancel₀ hκ.ne', denom, sub_sub_cancel, h.clock_velocity]

namespace Out

variable {x : Reduced Z}

theorem forward (h : Out κ b ε x) :
    Forward (orient b x.2.2 / ε) ((orient b x.2.2 / ε) ^ 2 / 2 - κ / (ε ^ 2 * x.2.1)) := h

theorem regular (h : Out κ b ε x) (hc : 0 < c) :
    Regular c (toKnot κ c b ε x).1 (toKnot κ c b ε x).2.2 :=
  h.forward.regular hc

theorem radial_pos (h : Out κ b ε x) (hκ : 0 < κ) : 0 < x.2.1 := by
  have p := h.forward.pos
  rw [denom, sub_sub_cancel] at p
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_left hκ).mp p) (sq_nonneg ε)

theorem of_pos (hr : 0 < x.2.1) (hv : 0 < orient b x.2.2) (hκ : 0 < κ) (hε : 0 < ε) :
    Out κ b ε x :=
  ⟨(by rw [denom, sub_sub_cancel]; positivity), Or.inr (div_pos hv hε)⟩

theorem toReduced_toKnot (h : Out κ b ε x) (hκ : 0 < κ) (hc : 0 < c) (hε : 0 < ε) :
    toReduced κ c b ε (toKnot κ c b ε x) = x := by
  dsimp only [toKnot, toReduced, radius]
  rw [h.forward.velocity_clock hc, denom, sub_sub_cancel, div_div_cancel₀ hκ.ne',
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hε.ne'), div_mul_cancel₀ _ hε.ne', orient_orient]

end Out

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
