module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom.HGSpec
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.NewtonianGravity.Two.Hyp.Hyperbolic
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom
open Real Set Filter
open scoped Topology

lemma time_mul (s : Side) (x y : ℝ) : s.time (x * y) = s.time x * y := by
  cases s
  · rfl
  · exact (neg_mul x y).symm

lemma time_one (s : Side) (x : ℝ) : s.time 1 * x = s.time x := by
  rw [← time_mul, one_mul]

lemma time_twice (s : Side) (x : ℝ) : s.time (s.time x) = x := by
  cases s
  · rfl
  · exact neg_neg x

lemma time_sq (s : Side) (x : ℝ) : (s.time x)^2 = x^2 := by
  cases s
  · rfl
  · exact neg_sq x

/-- Homographic profile with a choice of parameter. R is square root of size;
V and S radial and tangential speed in units of b / R.
p records pacing: time derivative divided by 2R³/b. -/
structure Track where
  R : ℝ → ℝ
  V : ℝ → ℝ
  S : ℝ → ℝ
  p : ℝ → ℝ

namespace Track
variable (P : Track)

/-- Conditions on a profile at one point. -/
structure Reg (b h j t : ℝ) : Prop where
  hb : 0 < b
  pos : 0 < P.R t
  sq : (b * P.V t)^2 = rad b h j (P.R t)
  ang : j / P.R t = b * P.S t
  cp : ContinuousAt P.p t
  dR : HasDerivAt P.R (P.p t * (P.R t * P.V t)) t
  dV : HasDerivAt P.V (P.p t * ((P.V t)^2 + 2*(P.S t)^2 - 1)) t
  dS : HasDerivAt P.S (P.p t * (-(P.V t * P.S t))) t

/-- Valid between two parameter values. -/
def Arc (b h j a t : ℝ) : Prop :=
  ∀ x ∈ uIcc a t, ∀ᶠ y in 𝓝 x, P.Reg b h j y

/-- Global Sundman parameter. -/
structure Complete (b h j : ℝ) : Prop where
  reg (t : ℝ) : P.Reg b h j t
  one (t : ℝ) : P.p t = 1

/-- Crossing data for a cut. -/
structure Cut (t : ℝ) (s : Side) (ρ : ℝ) : Prop where
  radius : P.R t = ρ
  sign : 0 < s.time (P.V t)

/-- Rate of time and yaw. -/
def rate (b t : ℝ) : Pair :=
  P.p t • ((2 * P.R t ^ 3 / b, 2 * P.S t) : Pair)

def fee (b a t : ℝ) : Pair := ∫ x in a..t, P.rate b x

/-- A specific passage. -/
structure Span (b h j a t : ℝ) (s s' : Side) (ρ σ : ℝ) (δ : Pair) : Prop where
  arc : P.Arc b h j a t
  source : P.Cut a s ρ
  target : P.Cut t s' σ
  fee : P.fee b a t = δ

variable {P} {b h j a t x ρ σ : ℝ} {s s' : Side} {δ : Pair}

lemma Complete.arc (c : P.Complete b h j) (a t) : P.Arc b h j a t :=
  fun _ _ => Eventually.of_forall c.reg

lemma Arc.reg (d : P.Arc b h j a t) (hx : x ∈ uIcc a t) : P.Reg b h j x :=
  (d x hx).self_of_nhds

lemma Arc.start (d : P.Arc b h j a t) : P.Reg b h j a := d.reg left_mem_uIcc

lemma Arc.stop (d : P.Arc b h j a t) : P.Reg b h j t := d.reg right_mem_uIcc

lemma Arc.sub (d : P.Arc b h j a t) (hx : x ∈ uIcc a t) : P.Arc b h j a x :=
  fun _ hy => d _ (uIcc_subset_uIcc_left hx hy)

section
variable (d : P.Reg b h j t) (c : P.Cut t s ρ)
include d c

lemma Reg.pos_signed : 0 < s.time (b * P.V t) := by
  rw [mul_comm, time_mul]
  exact mul_pos c.sign d.hb

lemma Reg.radial : Radial b h j ρ := by
  rw [← c.radius]
  refine ⟨d.pos, ?_⟩
  rw [← d.sq, ← time_sq s]
  exact pow_pos (d.pos_signed c) _

lemma Reg.signed : s.time √(rad b h j ρ) = b * P.V t := by
  rw [← c.radius, ← d.sq, ← time_sq s,
    sqrt_sq (d.pos_signed c).le, time_twice]

end

lemma Span.radial_source (d : P.Span b h j a t s s' ρ σ δ) : Radial b h j ρ :=
  d.arc.start.radial d.source

lemma Span.radial_target (d : P.Span b h j a t s s' ρ σ δ) : Radial b h j σ :=
  d.arc.stop.radial d.target

/-! ## Integrating the fee -/

lemma fee_self (P : Track) (b t) : P.fee b t t = 0 :=
  intervalIntegral.integral_same

private lemma fee_deriv {f : ℝ → Pair}
    (hf : ∀ x ∈ uIcc a t, ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    HasDerivAt (fun u => ∫ x in a..u, f x) (f t) t := by
  have hc : ContinuousOn f (uIcc a t) :=
    fun _ hx => (hf _ hx).self_of_nhds.continuousWithinAt
  have he := hf _ right_mem_uIcc
  refine intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable ?_ he.self_of_nhds
  obtain ⟨u, hu, ho, ht⟩ := mem_nhds_iff.mp he
  exact ContinuousOn.stronglyMeasurableAtFilter ho
    (fun x hx => (show ContinuousAt f x from hu hx).continuousWithinAt) t ht

lemma Reg.cont_rate (d : P.Reg b h j t) : ContinuousAt (P.rate b) t :=
  d.cp.smul ((((d.dR.continuousAt.pow 3).const_mul 2).div_const b).prodMk
    (d.dS.continuousAt.const_mul 2))

lemma Arc.deriv (d : P.Arc b h j a t) :
    HasDerivAt (P.fee b a) (P.rate b t) t :=
  fee_deriv fun x hx => (d x hx).mono fun _ dy => dy.cont_rate

lemma Arc.cont_rate (d : P.Arc b h j a t) :
    ContinuousOn (P.rate b) (uIcc a t) :=
  fun _ hx => (d.reg hx).cont_rate.continuousWithinAt

lemma Complete.duration (c : P.Complete b h j) (hlt : a < t) :
    0 < (P.fee b a t).1 := by
  refine duration_pos .future hlt (c.arc a t).cont_rate fun x _ => ?_
  rw [rate, c.one, one_smul]
  exact div_pos (mul_pos zero_lt_two (pow_pos (c.reg x).pos _)) (c.reg x).hb

private lemma radialFee_deriv (s : Side) (hρ : Radial b h j ρ) (hσ : Radial b h j σ) :
    HasDerivAt (radialFee s b h j ρ) (radialRate s b h j σ) σ :=
  fee_deriv fun _ hx =>
    ((hρ.uIcc hσ hx).eventually tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds tendsto_id).mono fun _ hy => radialRate_continuousAt s hy

private lemma Reg.radial_deriv (d : P.Reg b h j t)
    (c : P.Cut t s (P.R t)) (hρ : Radial b h j ρ) :
    HasDerivAt (fun x => radialFee s b h j ρ (P.R x)) (P.rate b t) t := by
  refine ((radialFee_deriv s hρ (d.radial c)).scomp t d.dR).congr_deriv ?_
  have hv : P.V t ≠ 0 := by
    cases s
    · exact c.sign.ne'
    · exact neg_ne_zero.mp c.sign.ne'
  unfold radialRate rate
  rw [d.signed c, mul_smul]
  congr 1
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · field_simp
  · rw [(div_eq_iff d.pos.ne').mp d.ang]
    have := d.hb
    have := d.pos
    field_simp

/-- Integrate over a monotone branch. -/
lemma Arc.radial (d : P.Arc b h j a t) (ha : P.Cut a s ρ) (ht : P.Cut t s σ)
    (hs : ∀ x ∈ uIcc a t, 0 < s.time (P.V x)) :
    P.Span b h j a t s s ρ σ (radialFee s b h j ρ σ) := by
  refine ⟨d, ha, ht, ?_⟩
  have hρ := d.start.radial ha
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => (d.reg hx).radial_deriv (s := s) ⟨rfl, hs x hx⟩ hρ)
    d.cont_rate.intervalIntegrable
  rw [ht.radius, ha.radius, radialFee_self, sub_zero] at e
  exact e

/-! ## Direct radial profile -/

section
variable (s : Side)

private def speed (b h j t : ℝ) : ℝ :=
  s.time √(rad b h j t) / b

/-- Parametrize by radius itself between transverse cuts. -/
@[no_expose] def direct (b h j : ℝ) : Track where
  R := id
  V := speed s b h j
  S t := (j/b)/t
  p t := (t * speed s b h j t)⁻¹

variable (hb : 0 < b) (ht : Radial b h j t)
include ht hb

private lemma speed_sq : (b * speed s b h j t)^2 = rad b h j t := by
  rw [speed, mul_div_cancel₀ _ hb.ne', time_sq, sq_sqrt ht.2.le]

private lemma speed_pos : 0 < s.time (speed s b h j t) := by
  rw [speed, div_eq_mul_inv, time_mul, time_twice]
  exact mul_pos (sqrt_pos.2 ht.2) (inv_pos.2 hb)

omit hb in
private lemma speed_diff : DifferentiableAt ℝ (speed s b h j) t := by
  have dr : DifferentiableAt ℝ (rad b h j) t :=
    ((differentiableAt_const _).add ((differentiableAt_id.pow 2).const_mul _)).sub
      (((differentiableAt_const _).div differentiableAt_id ht.1.ne').pow 2)
  cases s
  · exact (dr.sqrt ht.2.ne').div_const b
  · exact (dr.sqrt ht.2.ne').neg.div_const b

omit ht in
private lemma direct_ang (t : ℝ) : j / t = b * ((j/b)/t) := by
  rw [← mul_div_assoc, mul_div_cancel₀ _ hb.ne']

private lemma speed_energy : speed s b h j t ^ 2 + ((j/b)/t)^2 = 1 + (2*h/b^2)*t^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
  rw [mul_add, ← mul_pow, speed_sq s hb ht, ← mul_pow, ← direct_ang hb,
    rad, sub_add_cancel, mul_add, mul_one, ← mul_assoc (b^2),
    mul_div_cancel₀ _ (pow_ne_zero 2 hb.ne')]

omit hb ht in
private lemma d_speed_aux {V S : ℝ → ℝ} {v l : ℝ}
    (r : 0 < t) (n : V t ≠ 0) (dV : HasDerivAt V v t) (dS : HasDerivAt S (-S t / t) t)
    (e : ∀ᶠ x in 𝓝 t, V x ^ 2 + S x ^ 2 = 1 + l*x^2) :
    v = (t * V t)⁻¹ * (V t ^ 2 + 2 * S t ^ 2 - 1) := by
  have he := ((dV.pow 2).add (dS.pow 2)).unique
    ((((hasDerivAt_id' t).pow 2).const_mul l).const_add 1 |>.congr_of_eventuallyEq e)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at he
  rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero r.ne' n)]
  est [he, e.self_of_nhds, r]

private lemma direct_reg : (direct s b h j).Reg b h j t := by
  let V := speed s b h j
  let S := fun t => (j/b)/t
  have dV := (speed_diff s ht).hasDerivAt
  have r := ht.1
  have n : V t ≠ 0 := by
    have := (speed_pos s hb ht).ne'
    cases s
    · exact this
    · exact neg_ne_zero.mp this
  have dS : HasDerivAt S (-S t / t) t :=
    ((hasDerivAt_const t (j/b)).div (hasDerivAt_id' t) r.ne').congr_deriv (by
      dsimp only [S]
      rw [zero_mul, zero_sub, mul_one, neg_div, neg_div, sq, div_mul_eq_div_div])
  refine ⟨hb, r, speed_sq s hb ht, direct_ang hb _, ?_, ?_, ?_, ?_⟩
  · exact (continuousAt_id.mul dV.continuousAt).inv₀ (mul_ne_zero r.ne' n)
  · exact (hasDerivAt_id' t).congr_deriv (inv_mul_cancel₀ (mul_ne_zero r.ne' n)).symm
  · refine dV.congr_deriv (d_speed_aux (l := 2*h/b^2) r n dV dS ?_)
    exact (ht.eventually tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_id).mono
      fun x hx => speed_energy s hb hx
  · refine dS.congr_deriv ?_
    change -S t / t = (t * V t)⁻¹ * -(V t * S t)
    field_simp

end

lemma direct_span (s : Side) (hb : 0 < b) (hρ : Radial b h j ρ) (hσ : Radial b h j σ) :
    (direct s b h j).Span b h j ρ σ s s ρ σ (radialFee s b h j ρ σ) := by
  refine Arc.radial ?_ ⟨rfl, speed_pos s hb hρ⟩ ⟨rfl, speed_pos s hb hσ⟩
    (fun x hx => speed_pos s hb (hρ.uIcc hσ hx))
  exact fun x hx => ((hρ.uIcc hσ hx).eventually tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds tendsto_id).mono fun _ => direct_reg s hb

/-! ## Complete profiles -/

/-- Parabolic radial profile. -/
def line (s : Side) (ρ : ℝ) : Track where
  R t := ρ * exp (s.time 1 * t)
  V _ := s.time 1
  S _ := 0
  p _ := 1

lemma line_complete (s : Side) (hb : 0 < b) (hρ : 0 < ρ) :
    (line s ρ).Complete b 0 0 := by
  refine ⟨fun t => ⟨hb, mul_pos hρ (exp_pos _), ?_, ?_, continuousAt_const, ?_, ?_, ?_⟩,
    fun _ => rfl⟩ <;> dsimp only [line]
  · rw [rad, mul_pow, time_sq]; est
  · est
  · exact (((hasDerivAt_id' t).const_mul (s.time 1)).exp.const_mul ρ).congr_deriv (by
      rw [one_mul, mul_one, mul_assoc])
  · exact (hasDerivAt_const t _).congr_deriv (by rw [time_sq]; est)
  · exact (hasDerivAt_const t _).congr_deriv (by est)

lemma line_span (s : Side) (hb : 0 < b) (hρ : 0 < ρ) (hσ : σ = ρ * exp t) :
    (line s ρ).Span b 0 0 0 (s.time t) s s ρ σ (radialFee s b 0 0 ρ σ) := by
  have hp : 0 < s.time (s.time 1) := (time_twice ..).symm ▸ zero_lt_one
  refine ((line_complete s hb hρ).arc _ _).radial ⟨?_, hp⟩ ⟨?_, hp⟩ (fun _ _ => hp) <;>
    dsimp only [line]
  · rw [mul_zero, exp_zero, mul_one]
  · rw [hσ, time_one, time_twice]

private lemma cosh_time (s : Side) (t : ℝ) : cosh (s.time t) = cosh t := by
  cases s
  · rfl
  · exact cosh_neg _

private lemma tanh_sign (ht : 0 < s.time t) : 0 < s.time (tanh t) := by
  rw [tanh_eq_sinh_div_cosh]
  cases s
  · exact div_pos (sinh_pos_iff.mpr ht) (cosh_pos _)
  · rw [Side.time_past, ← neg_div, ← sinh_neg]
    exact div_pos (sinh_pos_iff.mpr ht) (cosh_pos _)

private lemma time_uIcc (ha : 0 < s.time a) (ht : 0 < s.time t)
    (hx : x ∈ uIcc a t) : 0 < s.time x := by
  cases s
  · exact lt_of_lt_of_le (lt_min ha ht) hx.1
  · exact neg_pos.mpr (lt_of_le_of_lt hx.2 (max_lt (neg_pos.mp ha) (neg_pos.mp ht)))

/-- Parabolic turn. -/
def turn (b j : ℝ) : Track where
  R := turnRadius b j
  V := tanh
  S t := (cosh t)⁻¹
  p _ := 1

section
variable (hb : 0 < b) (hj : 0 < j)
include hb hj

lemma turn_complete : (turn b j).Complete b 0 j := by
  refine ⟨fun t => ?_, fun _ => rfl⟩
  have hc := cosh_pos t
  have hang : j / (j/b * cosh t) = b * (cosh t)⁻¹ := by field_simp
  refine ⟨hb, turnRadius_pos hb hj t, ?_, hang, continuousAt_const, ?_, ?_, ?_⟩ <;>
    dsimp only [turn, turnRadius]
  · rw [rad, hang, mul_zero, zero_mul, add_zero, mul_pow, mul_pow, eq_sub_iff_add_eq,
      ← mul_add, Hyp.tanh_sq_add_sech_sq, mul_one]
  · exact ((hasDerivAt_cosh t).const_mul (j/b)).congr_deriv (by
      rw [tanh_eq_sinh_div_cosh, one_mul, mul_assoc, mul_div_cancel₀ _ hc.ne'])
  · exact (Hyp.hasDerivAt_tanh t).congr_deriv (by est [Hyp.tanh_sq_add_sech_sq t])
  · rw [one_mul]
    exact (Hyp.hasDerivAt_sech t).congr_deriv (by est)

variable (hρ : j/b < ρ) (hσ : j/b < σ)

private lemma turn_cut (s : Side) (hr : j/b < ρ) :
    (turn b j).Cut (s.time (turnTime b j ρ)) s ρ := by
  have ht := turnTime_pos hb hj hr
  refine ⟨?_, tanh_sign (by rw [time_twice]; exact ht)⟩
  dsimp only [turn, turnRadius]
  rw [cosh_time]
  exact turnTime_cut hb hj hr

include hρ hσ

lemma turn_span :
    (turn b j).Span b 0 j (-turnTime b j ρ) (turnTime b j σ)
      .past .future ρ σ (turnFee b j ρ σ) := by
  refine ⟨(turn_complete hb hj).arc _ _, turn_cut hb hj .past hρ, turn_cut hb hj .future hσ, ?_⟩
  refine intervalIntegral.integral_congr fun x _ => ?_
  dsimp only [rate, turn]
  exact one_smul ℝ _

lemma turn_radial (s : Side) :
    (turn b j).Span b 0 j (s.time (turnTime b j ρ)) (s.time (turnTime b j σ))
      s s ρ σ (radialFee s b 0 j ρ σ) := by
  refine ((turn_complete hb hj).arc _ _).radial (turn_cut hb hj _ hρ) (turn_cut hb hj _ hσ)
    (fun x hx => tanh_sign (time_uIcc ?_ ?_ hx)) <;> rw [time_twice]
  · exact turnTime_pos hb hj hρ
  · exact turnTime_pos hb hj hσ

end

/-- Recollapse. -/
def collapse (B : ℝ) : Track where
  R t := B * (cosh t)⁻¹
  V t := -tanh t
  S _ := 0
  p _ := 1

section
variable {B : ℝ} (hb : 0 < b) (hB : 0 < B) (eq : 2*h*B^2 = -(b^2))
include hb hB eq in
lemma collapse_complete : (collapse B).Complete b h 0 := by
  refine ⟨fun t => ⟨hb, mul_pos hB (inv_pos.2 (cosh_pos _)), ?_, ?_, continuousAt_const,
    ?_, ?_, ?_⟩, fun _ => rfl⟩ <;> dsimp only [collapse]
  · rw [rad, zero_div, sq (0 : ℝ), mul_zero, sub_zero, mul_pow, neg_sq, mul_pow,
      ← mul_assoc (2*h), eq, neg_mul, ← sub_eq_add_neg, eq_sub_iff_add_eq,
      ← mul_add, Hyp.tanh_sq_add_sech_sq, mul_one]
  · rw [zero_div, mul_zero]
  · exact ((Hyp.hasDerivAt_sech t).const_mul B).congr_deriv (by est)
  · exact (Hyp.hasDerivAt_tanh t).neg.congr_deriv (by est [Hyp.tanh_sq_add_sech_sq t])
  · exact (hasDerivAt_const t 0).congr_deriv (by est)

lemma collapse_cut (s : Side) (hρ : 0 < ρ) (lt : ρ < B) :
    (collapse B).Cut (-s.time (arcosh (B/ρ))) s ρ := by
  have h1 := (one_lt_div hρ).mpr lt
  constructor <;> dsimp only [collapse]
  · rw [cosh_neg, cosh_time, cosh_arcosh h1.le, inv_div, mul_div_cancel₀ _ (hρ.trans lt).ne']
  · rw [tanh_neg, neg_neg]
    apply tanh_sign
    rw [time_twice]
    exact arcosh_pos h1

include hb eq

lemma collapse_span (hρ : 0 < ρ) (lt : ρ < B) :
    (collapse B).Span b h 0 (-arcosh (B/ρ)) (arcosh (B/ρ))
      .future .past ρ ρ ((collapse B).fee b (-arcosh (B/ρ)) (arcosh (B/ρ))) := by
  refine ⟨(collapse_complete hb (hρ.trans lt) eq).arc _ _,
    collapse_cut .future hρ lt, ?_, rfl⟩
  simpa only [Side.time_past, neg_neg] using collapse_cut .past hρ lt

lemma collapse_radial (s : Side)
    (hρ : 0 < ρ) (ltρ : ρ < B) (hσ : 0 < σ) (ltσ : σ < B) :
    (collapse B).Span b h 0 (-s.time (arcosh (B/ρ))) (-s.time (arcosh (B/σ)))
      s s ρ σ (radialFee s b h 0 ρ σ) := by
  refine ((collapse_complete hb (hρ.trans ltρ) eq).arc _ _).radial
    (collapse_cut s hρ ltρ) (collapse_cut s hσ ltσ) (fun x hx => ?_)
  dsimp only [collapse]
  rw [← tanh_neg]
  apply tanh_sign
  have hm : Antitone (fun x : ℝ => -x) := fun _ _ => neg_le_neg
  refine time_uIcc ?_ ?_ (hm.mapsTo_uIcc hx) <;> rw [neg_neg, time_twice]
  · exact arcosh_pos ((one_lt_div hρ).mpr ltρ)
  · exact arcosh_pos ((one_lt_div hσ).mpr ltσ)

end
end Track
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom
