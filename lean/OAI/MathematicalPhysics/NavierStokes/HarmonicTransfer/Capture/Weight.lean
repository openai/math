module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Capture.Wind
public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.StandardScale.Elem


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Capture

open Analysis.AsymptoticField MovingLoop Meridian Set Filter
open scoped Topology FastNormed FastCol FastAv

variable [Scale]

lemma log_cd {x : 𝓡} (hx : x ≠ 0) (v) : HasRegularDerivAlongAt x v clog (v / x) := by
  refine ⟨regularAt_clog hx, ?_⟩
  rw [dirDerivWithin_univ, fderiv_eq_smul_deriv,
    (hasDerivAt_clog hx).deriv, smul_eq_mul, div_eq_mul_inv]

lemma log_bound {r : ℝ} {x : 𝓡} (h : 0 < x) (lo : x⁻¹ ≤ cpowN r) (hi : x ≤ cpowN r) :
    |clog x| ≤ fixed r * clogN := by
  rw [← av_clog_cpowN, abs_le]
  refine ⟨?_, clog_le_clog h hi⟩
  rw [neg_le, ← clog_inv]
  exact clog_le_clog (inv_pos.mpr h) lo

variable {y : Pt}

lemma rad2_pos (hy : 0 ≤ y.1) : 0 < rad2 y := by unfold rad2; positivity

lemma rad_cd (hy : 0 ≤ y.1) (v) :
    HasRegularDerivAlongAt y v rad ((v.1 + y.2 * v.2) / rad y) := by
  refine ((rad2_cd y v).csqrt (rad2_pos hy)).of_eq ?_
  rw [← show rad y = csqrt (rad2 y) from rfl]
  ring

lemma rad_ni : NearlyInternal rad := rad2_regular.ni.csqrt

/-- Preserve positivity and size when adding an Archimedean-small perturbation. -/
lemma stout {s x y : 𝓡} (hx : 0 ≤ x) (h : s ≼ₐ x) (err : y - x ≺ₐ s) :
    0 < y ∧ s ≼ₐ y := by
  have p : -(y - x) < x := by ctrop [hx, h, err]
  exact ⟨by simpa using p, by ctrop [h, err]⟩

variable [Score]

lemma unit_pos (hy : 0 ≤ y.1) : 0 < unit y := pow_pos (rad_pos hy) _

lemma vc_two [Session] : (2 : 𝓡) < voice := by
  exact_mod_cast lt_of_lt_of_le (by decide : 2 < 200) Session.big

lemma vc_one : (voice : 𝓡) ≼ₐ 1 := by ctrop

lemma pot_cost (hy : 0 ≤ y.1) :
    Gust (rad y) y (pot voice) (unit y * rad y) := by
  rw [unit, ← pow_succ]
  exact gust_pot (rad_shell hy) (rad_pos hy).ne' _

omit [Score] in
/-- The unit-shell hypothesis for the potential test holds after
normalizing at any large radius. -/
lemma spherical (hy : 0 ≤ y.1) (h : 1 ≺ₐ rad y) :
    let x := dil (rad y)⁻¹ y
    0 ≤ x.1 ∧ 2 * x.1 + x.2 ^ 2 ∈ Ioo (1 / 2) 2 := by
  refine ⟨mul_nonneg (sq_nonneg _) hy, ?_⟩
  have nz := (rad_pos hy).ne'
  rw [show 2 * (dil (rad y)⁻¹ y).1 + (dil (rad y)⁻¹ y).2 ^ 2 =
      1 - 1 / (rad y) ^ 2 by
    dsimp [dil]
    field_simp
    linear_combination -rad_sq hy]
  have u : 1 / (rad y) ^ 2 < 1 / 2 := by ctrop [h]
  exact ⟨by linarith, (sub_le_self _ (by positivity)).trans_lt (by norm_num)⟩

/-- So the ascent test works on large shells. -/
lemma positive_test {ε : ℝ} (tol : Tolerance voice ε)
    {d} (small : |d - 1| ≤ fixed ε) (hy : 0 ≤ y.1) (h : 1 ≺ₐ rad y) :
    0 < heatD voice d y ∧ unit y ^ 2 ≼ₐ heatD voice d y := by
  have nz := (rad_pos hy).ne'
  have j := spherical hy h
  have low := tol.2 _ small _ j.1 j.2
  have eq := heatD_dil voice nz d (dil (rad y)⁻¹ y)
  rw [dil_cancel nz, ← unit] at eq
  rw [eq]
  exact ⟨mul_pos (pow_pos (unit_pos hy) _) (tol.1.1.trans_le low), by ctrop [tol.1, low]⟩

lemma heated [Session] (hy : 0 ≤ y.1) (h : 1 ≺ₐ rad y) :
    unit y ^ 2 ≼ₐ heat voice y := by
  rw [← heatD_one]
  obtain ⟨_, _, tol⟩ := tolerance voice
  have t : Tolerance _ _ := tol Session.even
  exact (positive_test t (by simpa using t.1.1.le) hy h).2

/-- Cubically weighted zonal. -/
def buoy (y : Pt) := rad y ^ 2 * pot voice y / unit y

lemma buoy_ni : NearlyInternalOn buoy {y | 0 ≤ y.1} :=
  (((rad_ni.pow _).mul (pot_regular voice).ni).mono (subset_univ _)).div
    ((rad_ni.pow _).mono (subset_univ _)) fun _ h => (unit_pos h).ne'

lemma buoy_fee (hy : 0 ≤ y.1) : buoy y ≼ₐ rad y ^ 3 := by
  unfold buoy; ctrop [(pot_cost hy).val]

variable [Session]

lemma buoy_cd (hy : 0 ≤ y.1) (v) :
    HasRegularDerivAlongAt y v buoy ((rad y ^ 2 * D (pot voice) y v -
      (voice - 2 : 𝓡) * pot voice y * (v.1 + y.2 * v.2)) / unit y) := by
  unfold buoy unit D
  have nz := (rad_pos hy).ne'
  have r := rad_cd hy v
  refine (((r.pow 2).mul ((pot_cost hy).reg.cdat _)).div
    (r.pow voice) (pow_ne_zero _ nz)).of_eq ?_
  rw [pow_sub₀ _ nz ((by decide : 1 ≤ 200).trans Session.big)]
  norm_num
  field_simp; ring

lemma buoy_at (hy : 0 ≤ y.1) : RegularAt buoy y := (buoy_cd hy 0).reg

lemma buoy_cost (hy : 0 ≤ y.1) {v : Pt} {k : 𝓡}
    (hv : v.1 ≼ₐ k * rad y ^ 2 ∧ v.2 ≼ₐ k * rad y) :
    D buoy y v ≼ₐ k * rad y ^ 3 := by
  rw [D, (buoy_cd hy _).eqn]
  ctrop [hv, (rad_shell hy).2,
    (pot_cost hy).dir (rad_pos hy).ne' hv, (pot_cost hy).val, vc_one]

lemma gust_buoy (hy : 0 ≤ y.1) {f a}
    (hf : Gust (rad y) y f a) :
    D buoy y (wind f y) ≼ₐ a * rad y ^ 2 := by
  refine Arch.trans (buoy_cost hy (k := a / rad y) ?_) (by ctrop)
  constructor <;> ctrop [hf.wind_cost hy, rad_pos hy]

/-- Corrector provides definitive gain on guard. Differentiation
of the weight costs at most `(voice - 2) / (voice + 1)` of the main term,
by Euler (`turn_eq`) and Cauchy–Schwarz (`turn_le`). -/
lemma buoy_heat (hy : 0 ≤ y.1) (h : 1 ≺ₐ rad y) :
    0 ≤ D buoy y (wind solo y) ∧ bill y ≼ₐ D buoy y (wind solo y) := by
  have w : turn voice y ^ 2 ≤ rad y ^ 2 * heat voice y :=
    (turn_le voice hy).trans (mul_le_mul_of_nonneg_right
      (by linarith [rad_sq hy]) (heat_nonneg _ hy))
  have a := sub_nonneg.mpr vc_two.le
  have n : 0 < (voice : 𝓡) + 1 := by positivity
  have bound : 3 * (rad y ^ 2 * heat voice y) ≤
      ((voice : 𝓡) + 1) * unit y * D buoy y (lead voice y) := by
    rw [D, (buoy_cd hy _).eqn, mul_assoc (((voice : 𝓡) + 1)), mul_div_cancel₀ _ (unit_pos hy).ne',
      ← heat, ← turn]
    rw [turn_eq] at w ⊢
    linear_combination mul_le_mul_of_nonneg_left w a
  have nn : 0 ≤ 3 * (rad y ^ 2 * heat voice y) :=
    mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (heat_nonneg _ hy))
  rw [wind_solo, D, dirDerivWithin_smul_dir, smul_eq_mul, ← D]
  exact ⟨mul_nonneg beta_ok.1.le
    (nonneg_of_mul_nonneg_right (nn.trans bound) (mul_pos n (unit_pos hy))),
    by ctrop [nn, bound, heated hy h, vc_one, beta_ok]⟩

/-- Near the axis the regular top points upward in flux. -/
lemma solo_axis (hy : 0 ≤ y.1) (h : 1 ≺ₐ rad y) (ax : y.1 ≺ₐ rad y ^ 2) :
    0 < solo y ∧ unit y ≼ₐ solo y := by
  let x := dil (rad y)⁻¹ y
  have hl : Limited x := shrink (rad_shell hy)
  have af : x.1 ≺ₐ 1 := by
    dsimp [x, dil]; ctrop [ax]
  have j := (spherical hy h).2.1.le
  change 1 / 2 ≤ 2 * x.1 + x.2 ^ 2 at j
  have z : 1 ≼ₐ x.2 := by ctrop [j, af]
  have δ := (top_av voice ((limited_zero : Limited (0 : 𝓡)).prod hl.snd)).anear
    (show x ≈ₛ (0, x.2) from by
      rw [ANear, show x - (0, x.2) = (x.1, 0) by ext <;> simp]
      actrop [af])
  rw [top_axis] at δ
  have topx := stout (Session.even.pow_nonneg x.2) (pow_high z voice)
    (show top voice x - x.2 ^ voice ≺ₐ 1 by actrop [δ])
  have sy : solo y = Session.beta * (unit y * top voice x) := by
    rw [unit, ← top_dil, show dil (rad y) x = y from dil_cancel (rad_pos hy).ne' y, solo, high]
  rw [sy]
  exact ⟨mul_pos beta_ok.1 (mul_pos (unit_pos hy) topx.1), by ctrop [beta_ok, topx]⟩

lemma gust_axis (hy : 0 ≤ y.1) {f k}
    (hf : Gust (rad y) y f k) :
    D buoy y (wind f y) - f y * dz buoy y ≼ₐ y.1 * k := by
  have nz := (rad_pos hy).ne'
  rw [show wind f y = (-y.1 * dz f y, y.1 * da f y) + f y • (0, 1) by
    rw [wind_eq hf.reg]; ext <;> simp [Cap.axial, add_comm]]
  rw [D, dirDerivWithin_add_dir, dirDerivWithin_smul_dir, smul_eq_mul, dz, add_sub_cancel_right, ← D]
  refine Arch.trans (buoy_cost hy (k := y.1 * k / rad y ^ 3) ?_) (by ctrop)
  dsimp
  constructor <;> ctrop [(hf.first nz).val, (hf.second nz).val, nz]

lemma axial_heat (hy : 0 ≤ y.1) (h : 1 ≺ₐ rad y) (ax : y.1 ≺ₐ rad y ^ 2) :
    0 ≤ dz buoy y := by
  have hi := solo_axis hy h ax
  refine nonneg_of_mul_nonneg_right ?_ hi.1
  rw [← sub_le_self_iff (D buoy y (wind solo y))]
  ctrop [gust_axis hy (solo_cost hy), buoy_heat hy h, ax, bills hy]

/-! ## Gain of corrected stream -/

variable [Params] [Sea]

/-- Radius large enough to absorb all lower-degree terms. -/
structure Hot (e : Event) : Prop extends Aboard e where
  high : 1 ≺ₐ ζ ^ 100 * rad e.2

omit [Session] in
lemma Hot.large {e} (h : Hot e) : 1 ≺ₐ rad e.2 := by ctrop [h.high, ζ_neg]

namespace Part

variable (p : Part) {e d : Event}

/-- Corrected negative stream. -/
def weight (e : Event) := ζ ^ 20 * buoy e.2 - p.stream e

/-- Its rate per unit program time (before errors). -/
def gain (e : Event) := ζ ^ 20 * D buoy e.2 (p.vel e) - p.dt e

lemma weight_ni : NearlyInternalOn p.weight {e | Aboard e} :=
  .sub (.mul (.const _) (buoy_ni.comp (.snd .id) fun _ h => (show Aboard _ from h).valid))
    (p.stream_reg.ni.mono fun _ h => ⟨trivial, (show Aboard _ from h).mem⟩)

lemma weight_at (he : Aboard e) : RegularAt p.weight e :=
  .sub (.mul (.const _) ((buoy_at he.valid).comp (.snd .id))) (p.stream_reg.regAt he.nhds)

lemma weight_shift (he : Aboard e) :
    p.weight e + p.stream e ≼ₐ ζ ^ 20 * rad e.2 ^ 3 := by
  rw [weight, sub_add_cancel]
  ctrop [buoy_fee he.valid]

lemma weight_cost (he : Aboard e) : p.weight e ≼ₐ ζ⁻¹ * bill e.2 := by
  ctrop [p.stream_cost he, p.weight_shift he, bills he.valid, costs]

lemma weight_err (h : p.Ride e d) :
    dirDerivWithin univ d p.weight e - d.1 * p.gain e ≼ₐ fee⁻¹ ^ 780 := by
  have er := ((((HasRegularDerivAlongAt.const (ζ ^ 20)).mul
    (HasRegularDerivAlongAt.id.snd.after _ (buoy_at h.valid))).sub
      ((p.stream_reg.regAt h.nhds).cdat d))).eqn
  rw [zero_mul, zero_add] at er
  change dirDerivWithin univ d p.weight e = ζ ^ 20 *
    D buoy e.2 d.2 - dirDerivWithin univ d p.stream e at er
  rw [er, p.actual e d, D, dirDerivWithin_add_dir,
    dirDerivWithin_smul_dir, smul_eq_mul, ← D, ← D, gain]
  convert show ζ ^ 20 * D buoy e.2 (p.miss e d) -
    (dirDerivWithin univ d p.stream e - d.1 * p.dt e) ≼ₐ _ from ?_ using 1
  · ring
  · have err := buoy_cost h.valid (v := p.miss e d) (k := fee⁻¹ ^ 800)
      (by constructor <;> ctrop [h.err, rad_one h.valid])
    ctrop [err, costs, h.stream_err, h.within]

lemma gain_cost (he : Aboard e) {k : 𝓡}
    (big : ζ ^ 15 * bill e.2 ≼ₐ k)
    (lo : ζ⁻¹ * bill e.2 ≼ₐ k * rad e.2) : p.gain e ≼ₐ k := by
  have j : D buoy e.2 (p.vel e) ≼ₐ _ := gust_buoy he.valid (p.F_cost he)
  unfold gain dt flux F1
  ctrop [big, lo, j, costs, he.within, bills he.valid, he.lid_ok.val, (p.lo1_cost e.1 he.valid).val]

lemma gain_tiny (he : Aboard e) (h : ζ ^ 100 * rad e.2 ≼ₐ 1) :
    |p.gain e| ≤ wall ^ 2 := by
  have g : p.gain e ≼ₐ ζ⁻¹ * bill e.2 :=
    p.gain_cost he (by ctrop [costs]) (by ctrop [rad_one he.valid])
  ctrop [costs, g, he.tiny h]

/-- Gain cheap on crossing stream scale. -/
lemma gain_upper (he : Aboard e) : p.gain e ≤ ζ ^ 13 * fee := by
  by_cases h : ζ ^ 100 * rad e.2 ≼ₐ 1
  · ctrop [p.gain_tiny he h, costs]
  ctrop [costs, he.within, p.gain_cost he (Arch.refl _) (by ctrop [h, costs])]

lemma Ride.weight_ge {p : Part} (h : p.Ride e d) :
    d.1 * p.gain e - fee⁻¹ ^ 500 ≤ dirDerivWithin univ d p.weight e := by
  rw [sub_le_comm, ← neg_sub]
  ctrop [p.weight_err h, costs]

lemma vel_split (h : Aboard e) :
    p.vel e = wind solo e.2 + wind (p.lo e.1) e.2 + wind (stroke e.1) e.2 := by
  have a := (solo_cost h.valid).reg
  have b := (p.lo_cost e.1 h.valid).reg
  have c := (stroke_cost h.toZone h.clock).reg
  exact (wind_add (a.add b) c).trans (by rw [wind_add a b])

omit [Session] in
lemma stroke_pos (he : Aboard e) : 0 ≤ stroke e.1 e.2 :=
  mul_nonneg (clock_ok he.clock).1.le he.lid_pos

/-- At sufficiently large radius, monotonicity paid jointly by
the weighted potential's gain under the guard and weakening of the cap. -/
lemma gain_hot (he : Hot e) :
    ζ ^ 21 * bill e.2 + mild / 2 * e.2.1 * lid e.2 ≤ p.gain e := by
  have peak := buoy_heat he.valid he.large
  have g : 0 ≤ mild / 2 * e.2.1 * lid e.2 :=
    mul_nonneg (mul_nonneg (half_pos mild_pos).le he.valid) he.lid_pos
  unfold gain dt flux F1
  rw [p.vel_split he.toAboard, D, dirDerivWithin_add_dir, dirDerivWithin_add_dir, ← D, ← D, ← D]
  -- The weighted potential gain covers the lower commands.
  have lp :
      ζ ^ 21 * bill e.2 + e.2.1 * p.lo1 e.1 e.2 -
      ζ ^ 20 * D buoy e.2 (wind (p.lo e.1) e.2)
        ≤ ζ ^ 20 * D buoy e.2 (wind solo e.2) := by
    ctrop [peak, he.high, bills he.valid, costs, (p.lo1_cost e.1 he.valid).val,
      gust_buoy he.valid (p.lo_cost e.1 he.valid)]
  -- Weakening pays cap interference: straightforward off-axis;
  -- near axis, the leading (pure axial) term already has good sign.
  have sp : -(ζ ^ 20 * D buoy e.2 (wind (stroke e.1) e.2)) ≤
      mild / 2 * e.2.1 * lid e.2 := by
    have sc := stroke_cost he.toZone he.clock
    have l := he.lid_lower he.large
    by_cases off : rad e.2 ^ 2 ≼ₐ e.2.1
    · ctrop [off, l, g, gust_buoy he.valid sc, costs, he.ratio_pos, bills he.valid]
    have z := mul_nonneg (stroke_pos he.toAboard) (axial_heat he.valid he.large off)
    have err := gust_axis he.valid sc
    refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left
      (sub_le_self _ z) (pow_pos ζ_pos _).le)) ?_
    ctrop [costs, l, g, err, he.ratio_pos, bills he.valid]
  linear_combination lp + sp

lemma gain_low (he : Hot e) :
    ζ ^ 21 * bill e.2 ≤ p.gain e :=
  (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (half_pos mild_pos).le he.valid) he.lid_pos)).trans (p.gain_hot he)

/-- The only rate loss can be at low radius, so is cheap. -/
lemma gain_floor (he : Aboard e) : -(wall ^ 2) ≤ p.gain e := by
  by_cases h : ζ ^ 100 * rad e.2 ≼ₐ 1
  · exact (abs_le.mp (p.gain_tiny he h)).1
  refine le_trans ?_ (p.gain_low ⟨he, h⟩)
  exact le_trans (neg_nonpos.mpr (sq_nonneg _))
    (mul_nonneg (pow_pos ζ_pos _).le (mul_nonneg (unit_pos he.valid).le (sq_nonneg _)))

end Part

/-! ## Gain on approach -/

namespace Part

variable (p : Part) {e : Event}

lemma F_axis (he : Hot e) (ax : e.2.1 ≺ₐ rad e.2 ^ 2) :
    0 < p.F e.1 e.2 ∧ unit e.2 ≼ₐ p.F e.1 e.2 := by
  have i := solo_axis he.valid he.large ax
  have lp := stout i.1.le i.2 (show (solo e.2 + p.lo e.1 e.2) - solo e.2 ≺ₐ unit e.2 by
    rw [add_sub_cancel_left]
    ctrop [he.high, bills he.valid, (p.lo_cost e.1 he.valid).val, costs])
  unfold F
  exact ⟨add_pos_of_pos_of_nonneg lp.1 (stroke_pos he.toAboard),
    by ctrop [lp, stroke_pos he.toAboard]⟩

/-- Natural scale when cap isn't dominant. -/
lemma F_shelf (he : Hot e) (r : ratio e.2 ≼ₐ 1) :
    Gust (rad e.2) e.2 (p.F e.1) (unit e.2) :=
  ((solo_cost he.valid).add ((p.lo_cost _ he.valid).raise
    (by ctrop [costs, he.high]))).add
    ((stroke_cost he.toZone he.clock).raise (by ctrop [r]))

/-- Rate of change of radial cube per unit program time. -/
def lift (e : Event) := 3 * rad e.2 * ((p.vel e).1 + e.2.2 * (p.vel e).2)

lemma vel_shelf (he : Hot e) (r : ratio e.2 ≼ₐ 1) :
    (p.vel e).1 ≼ₐ rad e.2 * unit e.2 ∧ (p.vel e).2 ≼ₐ unit e.2 :=
  (p.F_shelf he r).wind_cost he.valid

/-- Near the negative axis, buoyed by upward wind:
no radial increase (ideal rates). -/
lemma lift_nonpos (he : Hot e) (r : ratio e.2 ≼ₐ 1)
    (ax : e.2.1 ≺ₐ rad e.2 ^ 2) (z : e.2.2 ≤ 0) : p.lift e ≤ 0 := by
  have f := p.F_shelf he r
  have i := p.F_axis he ax
  have nz := he.positive.ne'
  have zz : rad e.2 ≼ₐ e.2.2 := by ctrop [he.large, rad_sq he.valid, ax]
  change 3 * rad e.2 * ((wind (p.F e.1) e.2).1 + e.2.2 * (wind (p.F e.1) e.2).2) ≤ 0
  rw [wind_eq f.reg]
  refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) he.positive.le) ?_
  change -e.2.1 * dz (p.F e.1) e.2 + e.2.2 * (p.F e.1 e.2 + e.2.1 * da (p.F e.1) e.2) ≤ 0
  rw [mul_add, add_comm (e.2.2 * p.F _ _), ← add_assoc, ← le_neg_iff_add_nonpos_right, ← neg_mul]
  ctrop [neg_nonneg.mpr z, i, zz, ax, (f.first nz).val, (f.second nz).val, bills he.valid]

/-- At final approach to the crossing radius we need a stronger
gain, coming from weakening, to pay for a net radial increase.
Cone protection enters through sign. -/
lemma ascent (he : Near e) (high : ‖wall‖ ≤ ‖rad e.2‖)
    (sign : e.2.1 ≺ₐ rad e.2 ^ 2 → e.2.2 ≤ 0) :
    ζ ^ 17 * p.lift e ≤ p.gain e := by
  have ht : Hot e :=
    ⟨he.toAboard, by ctrop (mode := fine) [high, costs, ζ_small]⟩
  have r : ratio e.2 ≼ₐ 1 := by ctrop [he.small]
  refine le_trans ?_ (p.gain_hot ht)
  refine le_add_of_nonneg_of_le
    (mul_nonneg (pow_pos ζ_pos _).le (mul_nonneg (unit_pos he.valid).le (sq_nonneg _))) ?_
  have g := mul_nonneg (mul_nonneg (half_pos mild_pos).le he.valid) he.lid_pos
  by_cases fat : rad e.2 ^ 2 ≼ₐ e.2.1
  · unfold lift
    ctrop [p.vel_shelf ht r, bills he.valid, he.edge high, g, he.lid_lower ht.large,
      fat, mild_eq, ζ_pos]
  exact (mul_nonpos_of_nonneg_of_nonpos (pow_pos ζ_pos _).le
    (p.lift_nonpos ht r fat (sign fat))).trans g

/-- Radial liability (small multiple of cube of radius)
minus corrected stream. -/
def award (e : Event) := ζ ^ 17 * rad e.2 ^ 3 - p.weight e

lemma award_ni : NearlyInternalOn p.award {e | Aboard e} :=
  .sub (.mul (.const _) ((rad_ni.after (.snd .id)).pow 3)) p.weight_ni

lemma award_at (he : Aboard e) : RegularAt p.award e :=
  .sub (.mul (.const _) (((rad_cd he.valid 0).reg.comp (.snd .id)).pow 3))
    (p.weight_at he)

/-- So we can pay even radial liability during the crossing approach;
errors affordable. -/
lemma Ride.award_le {p : Part} {d} (h : p.Ride e d) (he : Near e)
    (high : ‖wall‖ ≤ ‖rad e.2‖) (sign : e.2.1 ≺ₐ rad e.2 ^ 2 → e.2.2 ≤ 0) :
    dirDerivWithin univ d p.award e ≤ 1 := by
  have nz := h.positive.ne'
  let f := fun e : Event => ζ ^ 17 * rad e.2 ^ 3
  have c : HasRegularDerivAlongAt e d f (d.1 * (ζ ^ 17 * p.lift e) +
      ζ ^ 17 * (3 * rad e.2) * ((p.miss e d).1 + e.2.2 * (p.miss e d).2)) := by
    refine ((HasRegularDerivAlongAt.const _).mul
      (((rad_cd h.valid d.2).comp (.snd .id)).pow 3)).of_eq ?_
    rw [p.actual_a e d, p.actual_z e d, lift]
    dsimp
    field_simp; ring
  change dirDerivWithin univ d (fun x => f x - p.weight x) e ≤ 1
  rw [(c.sub ((p.weight_at he.toAboard).cdat d)).eqn]
  have er : ζ ^ 17 * (3 * rad e.2) * ((p.miss e d).1 + e.2.2 * (p.miss e d).2) +
      fee⁻¹ ^ 500 ≤ 1 := by ctrop [h.err, costs, h.within, bills h.valid]
  linear_combination er + h.weight_ge +
    mul_le_mul_of_nonneg_left (p.ascent he high sign) h.forward

end Part

/-! ## Capture -/

/-- A persistent gain threshold. -/
def cut := ζ ^ 18 * wall ^ 3

omit [Session] in
lemma cut_pos : 0 < cut := mul_pos (pow_pos ζ_pos _) (pow_pos wall_pos _)

lemma cut_big : wall ^ 2 ≺ₐ cut := by unfold cut; ctrop [costs]

namespace Part

/-- Capture: threshold reached while still low on crossing flux scale. -/
structure Caught (p : Part) (e : Event) : Prop extends Aboard e where
  won : cut ≤ p.weight e
  light : p.stream e ≺ₐ fee

namespace Caught

variable {p : Part} {e : Event}

lemma pos (h : Caught p e) : 0 < p.weight e := cut_pos.trans_le h.won

lemma hot (h : Caught p e) : Hot e := by
  refine ⟨h.toAboard, fun lo => ?_⟩
  ctrop [costs, cut_big, cut_pos, h.won, p.weight_cost h.toAboard, h.tiny lo]

lemma neg (h : Caught p e) : p.stream e < 0 := by
  rw [← add_lt_iff_neg_right (p.weight e)]
  apply lt_of_lt_of_le _ h.won
  rw [add_comm]
  unfold cut
  ctrop (mode := fine) [h.radius, p.weight_shift h.toAboard, costs, ζ_small]

lemma neg_F (h : Caught p e) : p.F e.1 e.2 < 0 :=
  neg_of_mul_neg_right h.neg h.valid

lemma fat (h : Caught p e) : rad e.2 ^ 2 ≼ₐ e.2.1 :=
  by_contra fun ax => h.neg_F.not_ge (p.F_axis h.hot ax).1.le

lemma off (h : Caught p e) : 0 < e.2.1 := lt_of_le_of_ne h.valid (by ctrop [h.fat, h.positive])

lemma shelf (h : Caught p e) : ratio e.2 ≼ₐ 1 := by
  -- Since the total profile is negative, the cap doesn't dominate.
  have sp := stroke_pos h.toAboard
  have q := h.neg_F
  rw [F, ← lt_neg_iff_add_neg'] at q
  unfold stroke at sp q
  ctrop [q, sp, h.lid_lower h.hot.large, clock_ok h.clock, (solo_cost h.valid).val,
    (p.lo_cost e.1 h.valid).val, h.hot.high, bills h.valid, costs]

lemma warm (h : Caught p e) : ζ ^ 21 * bill e.2 ≤ p.gain e :=
  p.gain_low h.hot

lemma safe (h : Caught p e) : rad e.2 ≼ₐ wall := h.inner h.shelf

lemma jet (h : Caught p e) : Gust (rad e.2) e.2 (p.F e.1) (unit e.2) :=
  p.F_shelf h.hot h.shelf

lemma vel (h : Caught p e) :
    (p.vel e).1 ≼ₐ rad e.2 * unit e.2 ∧ (p.vel e).2 ≼ₐ unit e.2 :=
  h.jet.wind_cost h.valid

lemma weight (h : Caught p e) : p.weight e ≼ₐ bill e.2 := by
  have j : p.stream e ≼ₐ _ := (h.jet.flux_cost h.valid).val
  ctrop [j, bills h.valid, p.weight_shift h.toAboard, costs]

/-- Useful prices after capture. -/
lemma ok (h : Caught p e) :
    0 < p.weight e ∧ 1 ≼ₐ p.weight e ∧ p.weight e ≼ₐ bill e.2 ∧
    bill e.2 ≼ₐ fee ∧ 0 < e.2.1 ∧ rad e.2 ^ 2 ≼ₐ e.2.1 :=
  ⟨h.pos, by ctrop [cut_big, costs, h.won, cut_pos], h.weight,
   by rw [bill_pow]; exact Arch.pow h.safe _, h.off, h.fat⟩

/-- Explicit time derivative gains weakening power. -/
lemma jet1 (h : Caught p e) : Gust (rad e.2) e.2 (p.F1 e.1) (ζ ^ 16 * unit e.2) :=
  ((p.lo1_cost _ h.valid).raise (by ctrop [h.hot.high, costs])).sub
    (((gust_const ..).mul h.lid_ok).mono (show _ ≼ₐ _ by ctrop [mild_eq, h.shelf]))

lemma dotVel (h : Caught p e) :
    (p.dotVel e).1 ≼ₐ rad e.2 * (ζ ^ 16 * unit e.2) ∧
      (p.dotVel e).2 ≼ₐ ζ ^ 16 * unit e.2 :=
  h.jet1.wind_cost h.valid

lemma dt (h : Caught p e) : p.dt e ≼ₐ ζ ^ 16 * bill e.2 := by
  have j : p.dt e ≼ₐ _ := (h.jet1.flux_cost h.valid).val
  ctrop [j]

/-- Cheaper still: weakening is affine. -/
lemma dtt (h : Caught p e) : p.dtt e ≼ₐ ζ ^ 80 * bill e.2 := by
  have j : p.dtt e ≼ₐ _ := ((p.lo2_cost _ h.valid).flux_cost h.valid).val
  ctrop [j, h.hot.high, costs]

end Caught
end Part

end HarmonicTransfer.Capture

end

end OAI.MathematicalPhysics.NavierStokes
