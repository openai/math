module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Loom.PlaybackClocksAndContraction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Dynamics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Moment

/-!
# Meridians in the construction

The geometry changes dramatically between the two reels:

* `Round`: grows from the common loop into the long winding; each
  instantaneous `Wheel` has thickness and discrepancy control.
* `Narrow`: grows from the common loop into a thin neck pinpointed at
  label 0; each `Needle` has roughly constant ratio of radius-squared
  to inverse metric. Its length stays short — where the metric is
  large, arclength is nearly all upwards.

Always in **program time**, moving exactly to a polynomial velocity
(`Reel`). We use this without any control of the velocity's time derivatives;
after retiming, `Motion` will deduce full spacetime jet control.

The two geometries share a language of estimates for a single curve or
`Static` slice: unit period, radius and metric positive everywhere,
jet estimates in arclength units, etc. This is also the setting for
discrepancy, involving the state (position, unit tangent). The
estimates with subscript p allow losses polynomial in log N;
the ones in norm use a coarser valuation.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.MovingLoop.Loom

open Analysis.AsymptoticField Set Filter Meridian
open scoped FastCol Topology

variable [Scale]

local notation "Jet" => StandardScale.VJet VScale.poly

attribute [local instance 100000] instModelProd

abbrev Slice := 𝓡 → Plane
abbrev State := Plane × Plane

def speed (f : Slice) (x) := rad (deriv f x)
def unit (f : Slice) (x) := (speed f x)⁻¹ • deriv f x
def state (f : Slice) (x : 𝓡) : State := (f x, unit f x)

def total (f : Slice) := intervalIntegral 0 1 (speed f)
def meter (f : Slice) := fun x => intervalIntegral 0 x (speed f)
def back (f : Slice) := Function.invFun (meter f)
def rewind (f : Slice) : Slice := f ∘ back f

def band (f : Slice) (x) := {d | d * speed f x ≼ₚ 1}

structure Static (f : Slice) : Prop where
  reg : Regular f
  period : Function.Periodic f 1
  ball (x) : cmag (f x) ≤ 1000
  radius (x) : 0 < (f x).1
  wide (x) : 1 ≼ₚ speed f x
  jet (x) : Jet (band f x) f x 1
  jet_r (x) : Jet (band f x) (fun x => (f x).1) x (f x).1

abbrev soft : Set State := VScale.poly.ball 1

structure Test (j : State → 𝓡) : Prop where
  reg : Regular j
  jet {z} : z ∈ soft → Jet soft j z 1

def observe (f : Slice) (j : State → 𝓡) (x) := speed f x * j (state f x)

/-- Discrepancy condition, in the form: a test of mean zero against
arclength has arclength primitive bounded at polylog scale. -/
def Balanced (f : Slice) : Prop :=
  ∀ ⦃j⦄, Test j → intervalIntegral 0 1 (observe f j) = 0 →
    ∀ x, intervalIntegral 0 x (observe f j) ≼ₚ 1

namespace Static

variable {f : Slice} (hf : Static f)
include hf

lemma limited (x) : Limited (f x) := by actrop [hf.ball x]

lemma pos (x) : 0 < speed f x := (rad_nonneg _).lt_of_ne' (by
  show speed f x ≠ 0
  ctrop (mode := polylog) [hf.wide x])

lemma ne (x) : deriv f x ≠ 0 := rad_pos.mp (hf.pos x)

lemma regular_d : Regular (deriv f) := by
  rw [deriv_as_dirDerivWithin]
  exact hf.reg.cd uniqueDiffOn_univ _

lemma regular_s : Regular (speed f) := Asymptotic.RegOn.rad hf.regular_d (fun _ _ => hf.ne _)

lemma regular_u : Regular (unit f) := (hf.regular_s.inv (fun x _ => (hf.pos x).ne')).smul hf.regular_d

lemma unit_rad (x) : rad (unit f x) = 1 := by
  rw [unit, rad_smul, abs_of_pos (inv_pos.mpr (hf.pos x))]
  exact inv_mul_cancel₀ (hf.pos x).ne'

lemma period_d : Function.Periodic (deriv f) 1 := by
  rw [deriv_as_dirDerivWithin]; exact periodic_dirDerivWithin hf.period _

lemma period_s : Function.Periodic (speed f) 1 := fun x => congrArg rad (hf.period_d x)

lemma period_u : Function.Periodic (unit f) 1 := fun x => by
  rw [unit, hf.period_d, hf.period_s]; rfl

lemma band_mem (x) : (speed f x)⁻¹ ∈ band f x := by
  show _ ≼ₚ _
  ctrop [hf.pos x]

lemma unit_span (x) : VSpan .poly (band f x) (speed f x) 1 :=
  scalar_span (inv_ne_zero (hf.pos x).ne') (hf.band_mem x) (by ctrop)

lemma jet_d (x) : Jet (band f x) (deriv f) x (speed f x) := by
  rw [deriv_as_dirDerivWithin]
  simpa using (hf.jet x).offset.dirDerivWithin_span (hf.unit_span x)

lemma jet_s (x) : Jet (band f x) (speed f) x (speed f x) :=
  Asymptotic.VJet.rad (hf.jet_d x) (hf.ne x) (VScale.poly.refl _)

lemma jet_u (x) : Jet (band f x) (unit f) x 1 :=
  (((hf.jet_s x).inv (hf.pos x).ne' (by ctrop)).smul (hf.jet_d x)).mono (by ctrop)

lemma jet_state (x) : Jet (band f x) (state f) x 1 := (hf.jet x).prod (hf.jet_u x)

lemma soft (x) : state f x ∈ soft := (hf.jet_state x).eval

lemma limited_state (x) : Limited (state f x) :=
  (hf.limited x).prod (by ptrop [hf.unit_rad x])

lemma radius_slope (x) : (unit f x).1 ≼ₚ (f x).1 := by
  rw [unit, deriv_as_dirDerivWithin,
    Prod.smul_fst, ← (hf.reg.atPoint (x := x)).cdr.dirDerivWithin_fst,
    ← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]
  exact ((hf.jet_r x).cd (hf.band_mem x)).scalar

lemma total_pos : 0 < total f :=
  intervalIntegral_pos zero_lt_one (hf.regular_s.ni.onSet) (fun x _ => (hf.pos x).le)
    ⟨0, left_mem_Icc.mpr zero_le_one, hf.pos _⟩

variable {j : State → 𝓡}

lemma regular_observe (hj : Regular j) : Regular (observe f j) :=
  hf.regular_s.mul (hj.after (hf.reg.prod hf.regular_u))

lemma period_observe : Function.Periodic (observe f j) 1 := fun x => by
  simp [observe, state, hf.period x, hf.period_s x, hf.period_u x]

end Static

/-! Some integral estimates. -/

lemma weight_intervalIntegral {f g : 𝓡 → 𝓡} (hf : Regular f) (hg : Regular g) (hp : ∀ x, g x ≠ 0)
    (h : ∀ x, f x ≼ₚ g x) (x) :
    intervalIntegral 0 x f ≼ₚ intervalIntegral 0 x g := by
  obtain ⟨y, -, e⟩ := (ni_intervalIntegral_right hf.ni 0).onSet.cauchy_mvt (s := 0) (t := x)
    (ni_intervalIntegral_right hg.ni 0).onSet
    (fun _ _ => (hasDerivAt_intervalIntegral hf.ni ..).hasDerivWithinAt)
    (fun _ _ => (hasDerivAt_intervalIntegral hg.ni ..).hasDerivWithinAt)
  simp only [intervalIntegral_same, sub_zero] at e
  ctrop [h y, hp y, e]

namespace Static

variable {f : Slice} (hf : Static f)
include hf

lemma sub_total {x} (hx : x ∈ Icc 0 1) :
    intervalIntegral 0 x (speed f) ∈ Icc 0 (total f) := by
  have n {a b} (h : a ≤ b) := intervalIntegral_nonneg h
    (hf.regular_s.ni.onSet) (fun y _ => (hf.pos y).le)
  refine ⟨n hx.1, ?_⟩
  rw [total, ← intervalIntegral_add_adjacent (c := 1) (b := x) (hf.regular_s.ni.onSet)
    (hf.regular_s.ni.onSet)]
  exact le_add_of_nonneg_right (n hx.2)

lemma wide_total : 1 ≼ₚ total f := by
  have h := weight_intervalIntegral (RegularOn.const 1) hf.regular_s
    (fun x => (hf.pos x).ne') hf.wide 1
  rwa [intervalIntegral_const, sub_zero, one_smul] at h

lemma balanced (hs : total f ≼ₚ 1) : Balanced f := by
  intro j hj he x
  have hr := hf.regular_observe hj.reg
  obtain ⟨y, hy, e⟩ := exists_Ico_period (ni_intervalIntegral_right hr.ni 0)
    (intervalIntegral_right_periodic hr.ni hf.period_observe he _) zero_lt_one 0 x
  simp only [zero_add] at hy
  have h (z) : observe f j z ≼ₚ speed f z := by
    unfold observe
    ctrop [(hj.jet (hf.soft z)).scalar]
  have i := weight_intervalIntegral hr hf.regular_s (fun z => (hf.pos z).ne') h y
  obtain ⟨a, b⟩ := hf.sub_total (Ico_subset_Icc_self hy)
  ctrop [i, e, a, b, hs]

end Static

/-! ## Reels of meridians in disk and neck program time -/

open Meridian.Long (run)

abbrev Tape := 𝓡 → Slice

structure Reel {b} (p : Avg.Program b) (f : Tape) : Prop where
  reg : RegularOn (Function.uncurry f) (run ×ˢ univ)
  motion {t} : t ∈ run → ∀ x,
    HasRegularDerivAlongAt (t, x) (1, 0) (Function.uncurry f) (Chord.wind (p.cmd t, f t x))

lemma Reel.slice {b} {p : Avg.Program b} {f} (h : Reel p f) {t} (ht : t ∈ run) : Regular (f t) :=
  h.reg.comp ((RegularOn.const t).prod .id) (fun _ _ => ⟨ht, trivial⟩)

structure Wheel (t : 𝓡) (f : Slice) : Prop extends Static f where
  thick (x) : 1 ≼ₚ (f x).1
  balanced : Balanced f
  length : total f ≼ₚ Long.advance t
  length_lo : Long.advance t ≼ₚ total f
  twist (x y) :
    ‖unit f x - unit f y‖ ≤ ‖f x - f y‖ ∨ ‖unit f x + unit f y‖ ≤ ‖f x - f y‖
  upper (x) : speed f x ≼ₚ Long.advance (1.000001 * t)

structure Needle (t : 𝓡) (f : Slice) : Prop extends Static f where
  lower (x) : cexp (-t) ≼ₚ (f x).1 ^ 2
  area_hi (x) : speed f x * (f x).1 ^ 2 ≼ₚ 1
  area_lo (x) : 1 ≼ₚ speed f x * (f x).1 ^ 2
  upward {x} : (f x).1 ≺ₚ 1 → 0 < (unit f x).2
  isolated {x y} (d : ‖f x - f y‖ < 1) :
    ∃ k ∈ cInt, ‖x - y - k‖ < ‖speed f x‖⁻¹

def Spreads (f : Tape) :=
  ∀ ⦃t u⦄, t ∈ run → u ∈ run → t ≤ u → ∀ x, speed (f t) x ≼ₚ speed (f u) x

section
variable [Score] [Session]

structure Round [Base] (f : Tape) : Prop extends Reel Session.dp f where
  wheel {t} : t ∈ run → Wheel t (f t)
  spread : Spreads f
  threaded : ∃ w, Long.Winding w rounds ∧
    ∀ x, Chord.belt (f rounds x) = Base.atlas.place (Base.atlas.pillow.proj (w x))

structure Narrow [Params] [Capacity] (f : Tape) (T : 𝓡) : Prop extends Reel Session.np f where
  needle {t} : t ∈ run → Needle t (f t)
  spread : Spreads f
  span : Span T
  center : f T 0 = (Slot.rStar, 0)
  rank : FreeFlightSignal.FullRank degree (total (f T)) (rewind (f T))

end

class Tapes [Score] [Session] [Base] [Params] [Capacity] [ChargingGeometry.Selected] [Script] where
  wheel : Tape
  needle : Tape
  diskReel : Round wheel
  neckReel : Narrow needle σ.kn
  same : wheel 0 = needle 0

section
variable {f : Slice} {t : 𝓡}

lemma Static.norm_radius (hf : Static f) (x) : ‖(f x).1‖ ≤ 1 := by
  simpa using (hf.jet x).fst.cjet.norm

lemma Static.lag (h : Static f) (x) (up : (f x).1 ≺ₚ 1 → 0 < (unit f x).2) :
    1 - (unit f x).2 ≼ₚ (f x).1 ^ 2 := by
  have a := h.unit_rad x
  by_cases s : (f x).1 ≺ₚ 1
  · have e : (1 - (unit f x).2) * (1 + (unit f x).2) = (unit f x).1 ^ 2 := by
      have b := sq_rad (unit f x)
      rw [a, one_pow, rsq] at b
      linear_combination b
    have b : 1 ≤ 1 + (unit f x).2 := le_add_of_nonneg_right (up s).le
    ctrop [e, b, h.radius_slope x]
  · ptrop [s, a]

namespace Needle
variable (h : Needle t f)
include h

lemma area (x) : ‖speed f x‖ * ‖(f x).1‖ ^ 2 = 1 := by
  rw [← norm_pow, ← norm_mul]
  ctrop (mode := fine) [h.area_hi x, h.area_lo x]

/-- Length via MVT on the difference of the length and height primitives. -/
lemma short : total f ≼ₚ 1 := by
  have r := (ni_intervalIntegral_right h.regular_s.ni 0).sub h.reg.ni.snd
  obtain ⟨x, -, e⟩ := r.onSet.exists_deriv_eq zero_lt_one
    (f' := fun x => speed f x - (deriv f x).2) (fun x _ =>
      (hasDerivAt_intervalIntegral h.regular_s.ni 0 x).sub
        ((h.reg.atPoint (x := x)).diff.hasDerivAt.snd))
  have q : total f = speed f x * (1 - (unit f x).2) := by
    rw [unit, Prod.smul_snd, smul_eq_mul, mul_sub, mul_one, mul_inv_cancel_left₀ (h.pos x).ne', e]
    have p : f 1 = f 0 := by simpa using h.period 0
    simp [p, total]
  ctrop [q, h.area_hi x, h.toStatic.lag x (fun h' => h.upward h')]

lemma balanced : Balanced f := h.toStatic.balanced h.short

lemma norm_total : ‖total f‖ = 1 := by
  ctrop (mode := fine) [h.short, h.wide_total]

end Needle

namespace Wheel

open Meridian.Long (advance)

variable (h : Wheel t f)
include h

lemma norm_total : ‖total f‖ = ‖advance t‖ := by
  ctrop (mode := fine) [h.length, h.length_lo]

lemma norm_rad (x) : ‖(f x).1‖ = 1 := by
  ctrop (mode := fine) [h.norm_radius x, h.thick x]

lemma budget (ht : t ∈ run) (ht' : t ≤ rounds) (x) :
    ‖speed f x‖ ≤ scalePowerNorm 1e-5 * ‖total f‖ ∧ ‖speed f x‖ ≤ scalePowerNorm 1.2 := by
  have a := norm_mono (Long.advance_pos ht.1).le
    (Long.advance_mono rounds_stages.1.1 ht')
  rw [rounds_reach] at a
  have b : advance (1.000001 * t) = crpow (advance t) 1.000001 := by
    rw [crpow_def (Long.advance_pos ht.1).ne', fixed_ofScientific, Long.clog_advance ht.1]
    unfold advance; ring_nf
  have s : ‖speed f x‖ ≤ ‖crpow (advance t) 1.000001‖ := by
    rw [← b]
    ctrop (mode := fine) [h.upper x]
  rw [norm_crpow] at s
  rw [h.norm_total]
  constructor <;> trop [s, a]

end Wheel
end

/-! ## From area coordinates to radius and height -/

open Long (run clock)

def half (P : Plane) : Plane := (csqrt (2 * P.1), P.2)

variable {P : Plane}

lemma sq_half (h : 0 < P.1) : (half P).1 ^ 2 = 2 * P.1 := sq_csqrt (by positivity)
lemma half_pos (h : 0 < P.1) : 0 < (half P).1 := csqrt_pos.mpr (by positivity)
lemma belt_half (h : 0 < P.1) : Chord.belt (half P) = P :=
  Prod.ext (by simp [Chord.belt, sq_half h]) rfl

lemma half_belt (h : 0 < P.1) : half (Chord.belt P) = P := by
  refine Prod.ext ?_ rfl
  simp [half, Chord.belt, mul_div_cancel₀, csqrt_sq_eq_abs, abs_of_pos h]

lemma reg_half : RegularOn half {P | 0 < P.1} :=
  (((RegularOn.const 2).mul RegularOn.id.fst).csqrt fun _ h => mul_pos
    (by norm_num) h).prod RegularOn.id.snd

lemma ra_half (h : 0 < P.1) : RegularAt half P :=
  reg_half.regAt ((isOpen_lt continuous_const continuous_fst).mem_nhds h)

lemma ball_half (b : cmag P ≤ 100) : cmag (half P) ≤ 1000 := by
  rw [cmag_prod, max_le_iff] at *
  simp only [cmag_real] at b ⊢
  refine ⟨?_, b.2.trans (by norm_num)⟩
  simp only [half, abs_of_nonneg (csqrt_nonneg _)]
  rw [csqrt_le_left (by norm_num)]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans b.1) zero_le_two).trans (by norm_num)

lemma cd_push {b} (h : 0 < P.1) (c : Chord.Notes b) :
    HasRegularDerivAlongAt P (Chord.push (c, P)) half (Chord.wind (c, half P)) := by
  have e : (fun t => half (Chord.belt t)) =ᶠ[𝓝 (half P)] id :=
    (continuous_fst.continuousAt.eventually (eventually_gt_nhds (half_pos h))).mono
      fun _ h => half_belt h
  refine ⟨ra_half h, ?_⟩
  have d := ((Chord.cd_belt (half P) (Chord.wind (c, half P))).after half (by
    rw [belt_half h]; exact ra_half h)).eqn
  rw [← Chord.push_belt, belt_half h, dirDerivWithin_univ, e.fderiv_eq, fderiv_id] at d
  exact d.symm

/-- Preparation of a tape with a given label shift. -/
def wrap (y : Plane → Plane) (s : 𝓡) : Tape := fun t x => half (y (t, x + s))

lemma reel {b} {p : Avg.Program b} {y : Plane → Plane}
    (reg : RegularOn y (run ×ˢ univ))
    (pos : ∀ t ∈ run, ∀ x, 0 < (y (t, x)).1)
    (mot : ∀ t ∈ run, ∀ x, HasRegularDerivAlongAt (t, x) (1, 0) y (p.velocity t (y (t, x))))
    (s) : Reel p (wrap y s) where
  reg := (reg_half.comp reg (fun q h => pos _ h.1 _)).comp
    (RegularOn.id.fst.prod (RegularOn.id.snd.add (.const _))) (fun _ h => ⟨h.1, trivial⟩)
  motion {t} ht x := by
    refine ((cd_push (pos t ht (x + s)) (p.cmd t)).comp (mot t ht _)).comp (x := (t, x))
      (f := fun q : Plane => (q.1, q.2 + s)) ?_
    jets
    simp

lemma cd_run {y : Plane → Plane} (h : RegularOn y (clock ×ˢ univ)) {t} (ht : t ∈ run) {x v}
    (d : deriv (fun t => y (t, x)) t = v) : HasRegularDerivAlongAt (t, x) (1, 0) y v := by
  have r : RegularAt y (t, x) :=
    h.regAt (prod_mem_nhds (Long.Transit.clock_mem ht.1) univ_mem)
  have m := r.cdat (1, 0)
  rwa [← r.dirDerivWithin_left, ← deriv_as_dirDerivWithin, d] at m

end HarmonicTransfer.MovingLoop.Loom

end

end OAI.MathematicalPhysics.NavierStokes
