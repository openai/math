module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.Sphere

/-!
# Second-order radial price

To each spin-zero antipodal semicircle we associate a radial potential. It
will give the calibration on trips close to that semicircle. Think of the
"price" (its radial derivative) as the radial component of a supporting null
covector, evaluated along the circle.

The integral of its second-order term gives the split coefficient (`sharp`
integral) times squared axial momentum, up to a common term. Indeed the
oscillatory remainder is a derivative whose integral vanishes at a half-turn.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split

set_option autoImplicit false

@[expose] public noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

open scoped SmoothBranching.RealArith SmoothBranching.RealLinear

/-- A reference semicircle in the nonrotating limit, and an axis. -/
structure Circle where
  e : E
  p : E
  v : E
  axis : e ⬝ᵥ e = 1
  ortho : Ortho p v

lemma horizon_pos (a : ℝ) : 0 < horizon a :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _))

lemma horizon_zero : horizon 0 = 1/2 := by
  unfold horizon
  rw [show (1:ℝ) - 0^2 = 1 by rarith, sqrt_one]
  rarith

lemma horizon_cont : Continuous horizon := by
  unfold horizon
  exact Continuous.inv₀ (by fun_prop)
    fun _ => (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)).ne'

private lemma horizon_deriv : HasDerivAt horizon 0 0 := by
  have d : HasDerivAt (fun a : ℝ => 1 - a^2) 0 0 := by
    apply ((hasDerivAt_pow 2 (0:ℝ)).const_sub 1).congr_deriv
    simp
  have s := d.sqrt (by simp)
  apply ((s.const_add 1).fun_inv
    (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)).ne').congr_deriv
  rarith

lemma lim_horizon {ι : Type} {l : Filter ι} {a : ι → ℝ} (ha : Conv l a 0) :
    Conv l (fun i => horizon (a i)) (1/2) := horizon_zero ▸ ha.post horizon_cont

variable [Orbit]
open Orbit (b k)

/-- Extra angular sweep from horizon shift, per spin. -/
def over (a : ℝ) : ℝ := (prim T (horizon a) - π) / a

lemma over_mul (a : ℝ) : over a * a = prim T (horizon a) - π := by
  rcases eq_or_ne a 0 with rfl | h
  · rw [mul_zero, horizon_zero, Orbit.sweep, sub_self]
  exact div_mul_cancel₀ _ h

variable {ι : Type} {l : Filter ι} {a : ι → ℝ}

lemma lim_over (ha : Conv l a 0) : Conv l (fun i => over (a i)) 0 := by
  have d : HasDerivAt (fun a => prim T (horizon a)) 0 0 :=
    ((prim_deriv T_cont _).comp _ horizon_deriv).congr_deriv (mul_zero _)
  have h0 : over 0 = 0 := div_zero _
  have cont : ContinuousAt over 0 := by
    apply continuousWithinAt_compl_self.mp
    rw [ContinuousWithinAt, h0]
    have t := d.tendsto_slope
    rw [slope_fun_def_field] at t
    simp only [horizon_zero, Orbit.sweep, sub_zero] at t
    exact t
  exact h0 ▸ cont.tendsto.comp ha

/-- Swept angle as a function of radius. -/
def phase (w : ℝ) : ℝ := π - prim T w

lemma phase_zero : phase 0 = π := by rw [phase, prim_zero, sub_zero]
lemma phase_half : phase (1/2) = 0 := sub_eq_zero.mpr Orbit.sweep.symm

lemma phase_deriv (w : ℝ) : HasDerivAt phase (-T w) w :=
  (prim_deriv T_cont w).const_sub π

lemma phase_cont : Continuous phase := continuous_const.sub (prim_cont T_cont)

/-- Part of the second-order radial price common to all semicircles. -/
def common (w : ℝ) : ℝ := S w * G w ^ 2 / 2 - 1 / (4*S w)

lemma common_cont : Continuous common :=
  ((S_cont.mul (G_cont.pow 2)).div_const _).sub (continuous_const.div
    (continuous_const.mul S_cont) fun w => by rlinear [S_pos w])

/-- Reference cost, before the second-order gain. -/
def baseline (a : ℝ) : ℝ := b*π + horizon a - prim H (horizon a)

lemma baseline_cont : Continuous baseline :=
  (continuous_const.add horizon_cont).sub ((prim_cont H_cont).comp horizon_cont)

lemma W_S (w : ℝ) : W w * S w ^ 3 = k + 2*b*w^3 :=
  div_mul_cancel₀ _ (pow_pos (S_pos w) _).ne'

namespace Circle

variable (r : Circle)

/-- Axial momentum. -/
def ell : ℝ := b * ((r.e ⨯₃ r.p) ⬝ᵥ r.v)

def delta : ℝ := k * r.ell

/-- Impact parameter, through first order. -/
def impact (a : ℝ) : ℝ := b + a * r.delta

def point (w : ℝ) : E := arc r.p r.v (phase w)

def dir (w : ℝ) : E := vel r.p r.v (phase w)

def osc (w : ℝ) : ℝ :=
  ((r.e ⬝ᵥ r.dir w)^2 - (r.e ⬝ᵥ r.point w)^2) / (4*S w)

/-- Second-order radial price. -/
def second (w : ℝ) : ℝ := common w + r.ell^2 * sharp w + r.osc w

/-- Price (for use with temporal rather than retarded time, hence the `-1`). -/
def price (a w : ℝ) : ℝ :=
  H w - 1 + a * r.delta * T w + a^2 * r.second w

lemma point_dir (w : ℝ) : Ortho (r.point w) (r.dir w) := r.ortho.rotate _

lemma ell_here (w : ℝ) :
    r.ell = b * ((r.e ⨯₃ r.point w) ⬝ᵥ r.dir w) :=
  congrArg (b * ·) (axial r.p r.v (phase w) r.e).symm

lemma price_zero (w : ℝ) : r.price 0 w = H w - 1 := by unfold price; rarith
lemma impact_zero : r.impact 0 = b := by unfold impact; rarith

lemma second_cont : Continuous r.second := by
  have cp : Continuous r.point := (arc_cont _ _).comp phase_cont
  have cd : Continuous r.dir := (vel_cont _ _).comp phase_cont
  have dot {f : ℝ → E} (h : Continuous f) : Continuous (fun x => r.e ⬝ᵥ f x) :=
    continuous_iff_continuousAt.mpr fun x => lim_dot tendsto_const_nhds (h.tendsto x)
  have co : Continuous r.osc :=
    (((dot cd).pow 2).sub ((dot cp).pow 2)).div
      (continuous_const.mul S_cont) fun w => by rlinear [S_pos w]
  exact (common_cont.add (continuous_const.mul sharp_cont)).add co

lemma price_cont (a : ℝ) : Continuous (r.price a) :=
  ((H_cont.sub continuous_const).add (continuous_const.mul T_cont)).add
    (continuous_const.mul r.second_cont)

private lemma sharp_identity {w : ℝ} (hw : 0 ≤ w) :
    2 * S w * b^2 * sharp w =
      b^2 * ((S w ^ 2 * W w)^2 - (w^2 + 2*w^3)) + 1/2 := by
  let num := k^2 + 4*b*k*w^3 + b^2*w^4 - w^2 - 2*w^3
  have h : S w * (num / S w ^ 3) = (S w ^ 2 * W w)^2 - (w^2 + 2*w^3) := by
    apply mul_right_cancel₀ (pow_pos (S_pos w) 2).ne'
    have frac := div_mul_cancel₀ num (pow_pos (S_pos w) 3).ne'
    have ws := congrArg (· ^ 2) (W_S w)
    have sq := S_sq hw
    unfold B at sq
    unfold num at *
    rarith [frac, ws, sq * (w^2 + 2*w^3)]
  have t : S w * b^2 * (T w / (2*b^3)) = 1/2 := by
    apply mul_right_cancel₀ b_pos.ne'
    have bp : 0 < 2*b^3 := mul_pos (by rarith) (pow_pos b_pos _)
    rarith [div_mul_cancel₀ (T w) bp.ne' * S w, TS w]
  change 2 * S w * b^2 * ((num / S w ^ 3 + T w / (2*b^3))/2) = _
  rarith [h * (b^2), t]

/-- Identity giving second-order tangency to the cone. -/
lemma second_identity {w : ℝ} (hw : 0 ≤ w) :
    2 * S w * r.second w =
      (S w ^ 2 * W w * r.ell)^2 - (w^2 + 2*w^3) * r.ell^2 -
      (r.e ⬝ᵥ r.point w)^2 + (S w * G w)^2 := by
  rw [second, r.ell_here w]
  have nz : 4 * S w ≠ 0 := by rlinear [S_pos w]
  have osc : r.osc w * (4*S w) = (r.e ⬝ᵥ r.dir w)^2 - (r.e ⬝ᵥ r.point w)^2 :=
    div_mul_cancel₀ _ nz
  unfold common
  rarith [sharp_identity hw * (((r.e ⨯₃ r.point w) ⬝ᵥ r.dir w)^2),
    osc, div_mul_cancel₀ 1 nz, (r.point_dir w).parseval r.e, r.axis]

/-! ## Integrating the price -/

def ripple (w : ℝ) : ℝ := (r.e ⬝ᵥ r.point w) * (r.e ⬝ᵥ r.dir w) / (-4*b)

private lemma ripple_deriv (w : ℝ) : HasDerivAt r.ripple (r.osc w) w := by
  have p : HasDerivAt r.point ((-T w) • r.dir w) w :=
    (arc_deriv _ _ _).scomp w (phase_deriv w)
  have v : HasDerivAt r.dir ((-T w) • (-r.point w)) w :=
    (vel_deriv _ _ _).scomp w (phase_deriv w)
  rw [← hasDerivWithinAt_univ]
  apply (((deriv_const_dot r.e p.hasDerivWithinAt).fun_mul
    (deriv_const_dot r.e v.hasDerivWithinAt)).div_const (-4*b)).congr_deriv
  rw [dot_smul, dot_smul, dotProduct_neg, osc,
    div_eq_div_iff (by rlinear [b_pos]) (by rlinear [S_pos w])]
  rarith [TS w * ((r.e ⬝ᵥ r.dir w)^2 - (r.e ⬝ᵥ r.point w)^2)]

def secondPrim (w : ℝ) : ℝ :=
  prim common w + r.ell^2 * prim sharp w + (r.ripple w - r.ripple 0)

lemma secondPrim_zero : r.secondPrim 0 = 0 := by
  rw [secondPrim, prim_zero, prim_zero]
  rarith

lemma secondPrim_half :
    r.secondPrim (1/2) = prim common (1/2) + r.ell^2 * prim sharp (1/2) := by
  unfold secondPrim ripple point dir
  rw [phase_half, phase_zero, arc_zero, vel_zero, arc_pi, vel_pi,
    dotProduct_neg, dotProduct_neg]
  rarith

lemma secondPrim_deriv (w : ℝ) : HasDerivAt r.secondPrim (r.second w) w :=
  ((prim_deriv common_cont w).fun_add
    ((prim_deriv sharp_cont w).const_mul (r.ell^2))).fun_add
    ((r.ripple_deriv w).sub_const _)

/-- Potential vanishing at scri. -/
def bank (a w : ℝ) : ℝ :=
  prim H w - w + a * r.delta * prim T w + a^2 * r.secondPrim w

lemma bank_zero (a : ℝ) : r.bank a 0 = 0 := by
  rw [bank, prim_zero, prim_zero, r.secondPrim_zero]
  rarith

lemma bank_deriv (a w : ℝ) : HasDerivAt (r.bank a) (r.price a w) w :=
  (((prim_deriv H_cont w).fun_sub (hasDerivAt_id' w)).fun_add
    ((prim_deriv T_cont w).const_mul (a*r.delta))).fun_add
    ((r.secondPrim_deriv w).const_mul (a^2))

/-- Second-order gain for an endpoint at angular length `π - a^2 * β`. -/
def gain (a β : ℝ) : ℝ :=
  r.impact a * β + r.delta * over a + r.secondPrim (horizon a)

lemma budget (a β : ℝ) :
    r.impact a * (π - a^2 * β) - r.bank a (horizon a) =
      baseline a - a^2 * r.gain a β := by
  unfold bank baseline gain impact
  rarith [over_mul a * (a * r.delta)]

lemma gain_zero (β : ℝ) :
    r.gain 0 β = b * β + (prim common (1/2) + r.ell^2 * prim sharp (1/2)) := by
  rw [gain, r.impact_zero, over, div_zero, mul_zero, add_zero,
    horizon_zero, r.secondPrim_half]

lemma lim_price {w : ι → ℝ} {x : ℝ} (ha : Conv l a 0) (hw : Conv l w x) :
    Conv l (fun i => r.price (a i) (w i)) (H x - 1) := by
  rw [← r.price_zero]
  exact (((hw.post H_cont).sub_const _).add
    ((ha.mul_const _).mul (hw.post T_cont))).add
    ((ha.pow 2).mul (hw.post r.second_cont))

lemma lim_impact (ha : Conv l a 0) : Conv l (fun i => r.impact (a i)) b :=
  r.impact_zero ▸ (show Conv l _ (r.impact 0) from (ha.mul_const _).const_add _)

lemma lim_gain {β : ι → ℝ} {x : ℝ} (ha : Conv l a 0) (hβ : Conv l β x) :
    Conv l (fun i => r.gain (a i) (β i)) (r.gain 0 x) := by
  rw [gain, r.impact_zero, over, div_zero]
  have cont : Continuous r.secondPrim :=
    continuous_iff_continuousAt.mpr fun w => (r.secondPrim_deriv w).continuousAt
  exact (((r.lim_impact ha).mul hβ).add ((lim_over ha).const_mul _)).add
    ((ha.post horizon_cont).post cont)

end Circle

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split
