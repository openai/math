module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicAxial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicAntenna
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# One axial stage

Signal on the negative leg (slot 2), thin antenna and pump on
slots 0 and 1. A through interaction with high gain, paid for
by the thin antenna meeting each outgoing ray briefly. Results
in `Stage.Live` for the operation `op`:

* Takes arbitrary profiles in the inherited ball (width E.w).
  Closure is exactly what the thin-row rule gives, thanks to the
  localization achieved in Antenna.
* `pure`: output polarized. Tracks the positive read via a
  scalar axial operator; `axial_good` checks the kernel criteria of
  Axial.
* `flying`, `absorb`: plot preservation along label translations,
  with smoothing gain on the current axial direction.
* `twins` for locality and phase (conjugating).
* `deliver` for accuracy.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open scoped Dominance

open Scale
open Ep (K)
open scoped Relay

open MeasureTheory
open Relay (model)
open scoped ComplexConjugate

namespace Axle

/-! ## Event geometry

At index j: `event j x r` parametrizes points along a ray by
the induced axial displacement r, in logical frames:

* `event_out`: delivers logical label x.
* `event_leg`: reads the negative leg at logical label
  `x + r • axis j`.
* `event_θ`: reads the thin leg with last coordinate `r / b j`.

This geometry is linear; we also apply it to velocities.
-/

/-- Output label before the wire, for logical output point x. -/
def label (j : ℕ) (x : X 3) :=
  tx.A.inv.mv ((frame (j+1)).mv x)

/-- Ray time yielding axial increment r. -/
def time (j : ℕ) (y : X 3) (r : ℝ) :=
  -r / slope j + s * (y 0 + y 2) / (1 - s)

/-- Event point for logical output x and axial increment r. -/
def event (j : ℕ) (x : X 3) (r : ℝ) :=
  model.out.rayAt (label j x) (time j (label j x) r)

def leg (i : Fin 3) (j : ℕ) (x : X 3) (r : ℝ) :=
  (model.leaf i).proj.mv (event j x r)

variable (j : ℕ)

theorem label_eq (x : X 3) :
    tx.back ((frame (j+1)).mv x) = label j x := by
  rw [Tx.back, show tx.d = 0 from rfl, sub_zero]
  rfl

theorem event_θ (x : X 3) (r : ℝ) :
    b j * θ (event j x r) = r := by
  have h := denom
  have h' := slope_pos j
  rw [event, θ_rayAt, time, b]
  field_simp
  ring

theorem event_out (x : X 3) (r : ℝ) :
    tx.A.mv (model.out.proj.mv (event j x r)) = (frame (j+1)).mv x := by
  rw [event, model_ok.out.proj_rayAt, label, Mat.mv_inv_mv tx_ok.2.1.ne']

theorem event_leg (h : j < 3) (x : X 3) (r : ℝ) :
    leg 2 j x r = (frame j).mv (x + r • StableAttractors.axis (X 3) (axis j)) := by
  rw [leg, Mat.mv_add, ← sub_eq_iff_eq_add', signal, event_out, sub_self, Mat.mv_zero, zero_add,
    offset_frame h, ← Mat.mv_smul, smul_smul, mul_comm, event_θ]

theorem event_zero : event j 0 0 = 0 := by
  simp [event, label, time, Label.rayAt]

theorem leg_zero (i : Fin 3) : leg i j 0 0 = 0 := by
  simp [leg, event_zero]

theorem leg_shift (i : Fin 3) (x v : X 3) (r u t : ℝ) :
    leg i j (x + t • v) (r + t • u) = leg i j x r + t • leg i j v u := by
  have e (y z : X 3) :
      time j (y + t • z) (r + t • u) = time j y r + t * time j z u := by
    simp only [time, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold leg
  rw [← Mat.mv_smul, ← Mat.mv_add]
  congr 1
  simp only [event, label, Label.rayAt, Mat.mv_add, Mat.mv_smul, e]
  module

theorem leg_cont (i : Fin 3) :
    Continuous (Function.uncurry (leg i j)) := by
  unfold Function.uncurry leg event label Label.rayAt time Mat.mv
  fun_prop

theorem event_fine {a : ℝ} {x : ℋ (X 3)} {r : ℋ ℝ} (hx : K.Fine a x) (hr : K.Fine a r) :
    K.Fine a (event j x r) := by
  have hy : K.Fine a (label j x) :=
    (K.const_bd _).mvFine ((K.const_bd _).mvFine hx)
  have ht : K.Fine a (time j (label j x) r) := by
    unfold time
    dominance! only [hr, fine_coord hy 0, fine_coord hy 2]
  exact ((K.const_bd _).mvFine hy).add ((ht.smul_bd (K.const_bd _)).mono (sub_zero _).ge)

end Axle

namespace Stage
open scoped EvRW

def start (s : Stage) : End := ⟨s.src, Axle.frame s.index⟩
def finish (s : Stage) : End := ⟨s.dst, Axle.frame (s.index.val+1)⟩

/-- Filter coefficient in axial coordinates (wire and ray
coefficients, Jacobian and gain). -/
def coeff (s : Stage) : ℂ := (Axle.slope s.index)⁻¹ • hue model Axle.tx

variable [Epoch]

section
variable [Cur] (s : Stage)

/-- Thin-signal input. -/
def jab (f : LF) (k : ℤ) : Profile := s.thin.signal f (k - s.thin.fold.ticks)

def pump : Addr := s.filter.leaf [] 1
def feed (f : LF) (k : ℤ) := s.filter.fuel s.pump f k

def inputs (f : LF) (k : ℤ) (x : Profile) : Job.Trio :=
  ![s.jab f k, s.feed f k, x]

/-- The actual pared axial filter. Input epoch k. -/
def op (f : LF) (k : ℤ) (x : Profile) : Profile :=
  s.filter.act [] f k (s.inputs f k x)

/-- Central pump, with coefficient included. -/
def mask : Scalar := fun x => s.coeff * s.filter.goal s.pump x
def w : ℝ := K.val ^ (-s.d)

/-- Use rescaled axial coordinate t, precisely the antenna
argument (`arg`). -/
def leg (i : Fin 3) (x : X 3) (t : ℝ) :=
  Axle.leg i s.index x (s.w*t)

/-- Central operator. -/
def axial : Axial where
  i := Axle.axis s.index
  w := s.w
  ker x t := s.thin.aerial (s.leg 0 x t) * s.mask (s.leg 1 x t)

/-- Ray integrand in the axial coordinate. -/
def density (φ : Fin 3 → Scalar) (x : X 3) (t : ℝ) :=
  φ 0 (s.leg 0 x t) * (s.coeff * φ 1 (s.leg 1 x t)) * conj (φ 2 (s.leg 2 x t))

theorem scene : s.filter.scene [] = model := single_scene ..

theorem phase (p : X 4) : (s.filter.phase []).eval p = 0 := by
  change (0 : Quad4).eval p = _
  simp

theorem arg (x : X 3) (t : ℝ) : s.thin.arg (s.leg 0 x t) = t := by
  change Axle.b s.index * K.val ^ s.d *
    Axle.θ (Axle.event s.index x (s.w*t)) = t
  rw [mul_comm (Axle.b _), mul_assoc, Axle.event_θ, w, ← mul_assoc,
    ← Real.rpow_add K.pos, add_neg_cancel, Real.rpow_zero, one_mul]

theorem signal (x : X 3) (t : ℝ) :
    s.leg 2 x t = s.start.frame.mv (s.axial.point x t) :=
  Axle.event_leg _ s.index.isLt ..

omit [Epoch] in
theorem leg_cont (i : Fin 3) : Continuous (Function.uncurry (s.leg i)) := by
  have h : Continuous (fun xt : X 3 × ℝ => (xt.1, s.w * xt.2)) := by fun_prop
  have g := (Axle.leg_cont s.index i).comp h
  exact g

/-- Through-ray formula in rescaled axial coordinate. The
high gain cancels the small scale in the Jacobian; by design
we have no phase. -/
theorem ray (he : s.filter.gate.mismatch [] = (s.filter.phase []).eval)
    (z : Job.Trio) (x : X 3) :
    K.val ^ s.d • s.filter.ray [] z (s.finish.frame.mv x) =
      ∫ t, s.density (s.filter.sample [] z) x t := by
  have h := Axle.slope_pos s.index
  have hw : 0 < s.w := Real.rpow_pos_of_pos K.pos _
  let a := -(s.w / Axle.slope s.index)
  let y := Axle.label s.index x
  let b := Axle.s * (y 0 + y 2) / (1 - Axle.s)
  have ha : a < 0 := neg_lt_zero.mpr (by positivity)
  have jac : K.val ^ s.d * |a| = (Axle.slope s.index)⁻¹ := by
    rw [abs_of_neg ha]
    unfold a w
    rw [neg_neg, ← mul_div_assoc, ← Real.rpow_add K.pos, add_neg_cancel,
      Real.rpow_zero, one_div]
  have tx : s.filter.tx = Axle.tx := rfl
  have fr : s.finish.frame = Axle.frame (s.index.val+1) := rfl
  rw [Job.ray_eq, scene, tx, fr, Axle.label_eq, integral_affine _ a b ha.ne, ← integral_smul]
  congr 1
  funext t
  have time : a*t + b = Axle.time s.index y (s.w*t) := by
    unfold a b Axle.time; ring
  rw [time, ← Axle.event, smul_smul, jac, Job.density, he, phase, scene, tx]
  simp only [Job.bundle, Job.atLeaf, scene, Job.cubic, density, coeff, leg,
    Axle.leg, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.real_smul, ← starRingEnd_apply]
  ring

omit [Epoch] [Cur] in
theorem coeff_mul : s.coeff * Axle.amp s.index = 1 := by
  have h := hue_ne model_ok Axle.tx_ok
  have h' : (Axle.slope s.index : ℂ) ≠ 0 := by exact_mod_cast (Axle.slope_pos _).ne'
  rw [coeff, Axle.amp, Complex.real_smul, Complex.ofReal_inv]
  field_simp

end

/-- Installation and logical index data; i is the axis here. -/
structure Live (A : Audience) (E : Mode) (s : ℋ Stage) (i : Fin 3) : Prop where
  staged : Staged A s.plan
  scale : Ev (s.d = E.d)
  axis : Ev (Axle.axis s.index = i)

section
variable (s : ℋ Stage)
omit [Epoch]

theorem fixed_coeff : Fixed s.coeff :=
  (Fixed.finite s.index).map (fun j => (Axle.slope j)⁻¹ • hue model Axle.tx)

theorem event_fine {a : ℝ} {x : ℋ (X 3)} {r : ℋ ℝ} (hx : K.Fine a x) (hr : K.Fine a r) :
    K.Fine a (Axle.event s.index x r) := by
  obtain ⟨j, hj⟩ := Fixed.finite s.index
  evrw [hj]
  exact Axle.event_fine j hx hr

end

namespace Live
open scoped Price
variable {A : Audience} {E : Mode} {s : ℋ Stage} {i : Fin 3}
variable (H : Live A E s i)
include H

theorem width : Ev (s.w = K.val ^ (-E.d)) := by
  evt [H.scale] with h
  rw [w, h]

theorem leg_fine (k : Fin 3) {v : ℋ (X 3)} {u : ℋ ℝ} (hv : K.Fine E.d v) (hu : K.Fine 0 u) :
    K.Fine E.d (s.leg k v u) := by
  have r : K.Fine E.d (s.w * u) := by dominance only [H.width, hu]
  exact (K.const_bd _).mvFine (event_fine s hv r)

theorem armed : Job.Armed A s.filter := H.staged.right.job

theorem key : Job.Key A s.filter [] := H.armed.mono_key

theorem pumped : Ev (s.pump ∈ s.filter.pumps) := H.key.pumps 1

theorem antenna : Thin.Live A E s.thin :=
  ⟨(Fixed.finite s.index).map (fun j => Axle.b j), H.staged.left, H.scale⟩

/-! ## The central axial kernel -/

variable [Ladder]

omit H in
theorem d_pos (E : Mode) : 0 < E.d := lt_of_lt_of_le (by price only) E.ge

theorem leg_near (k : Fin 3) (x : ℋ (X 3)) (t : ℋ ℝ)
    (h : Cv x 0 ∧ ordinary.Dom t 1) :
    Cv (s.leg k x t) 0 := by
  obtain ⟨_, ht⟩ := h.2.exists_cv
  obtain ⟨j, hj⟩ := Fixed.finite s.index
  unfold leg
  evrw [hj, H.width]
  have hr : Cv (K.val ^ (-E.d) * t) 0 := by
    have hw := (K.pow_mag _).bd.cv_of_neg (neg_neg_of_pos (d_pos E))
    simpa only [zero_mul] using hw.mul ht
  rw [← Axle.leg_zero j k]
  have hp : Cv (x, K.val ^ (-E.d) * t) (0, 0) := h.1.prodMk_nhds hr
  have g := hp.post (Axle.leg_cont j k).continuousAt
  exact g

variable [Shop]

theorem calibration : Cal 1 s.mask := by
  have h : Cal (s.coeff * Axle.amp s.index) s.mask :=
    (H.armed.cal H.pumped).scale (fixed_coeff s)
  simpa only [coeff_mul] using h

/-- Kernel check: support inherited from the trimmed antenna;
weighted calibration from antenna times calibrated pump; arc
test from linear leg motion with fine velocities. -/
theorem axial_good : Axial.Good s.axial E.d i where
  pos := d_pos E
  index := H.axis
  width := H.width
  support := by
    refine ⟨_, .all s.thin.reach_pos.le, H.antenna.reach_bd, ?_⟩
    evt []
    intro x t ht
    change s.thin.aerial (s.leg 0 x t) * _ = 0
    rw [s.thin.outside, zero_mul]
    rw [arg]
    exact ht.le
  cont := by
    evt [H.antenna.cont, rapid_cont H.calibration.rapid] with ha hm
    exact (ha.comp (s.leg_cont 0)).mul (hm.comp (s.leg_cont 1))
  calibration x t := by
    have ha := (H.antenna.cal (s.leg 0 x t)).mono (H.leg_near 0 x t)
    have hm := (H.calibration.peak (s.leg 1 x t)).mono (H.leg_near 1 x t)
    simpa only [axial, arg, smul_mul_assoc, mul_one] using ha.mul hm
  trace {v u} hv hu x t := by
    have ha := H.antenna.trace (H.leg_fine 0 hv hu) (s.leg 0 x t)
    have hv' := (H.leg_fine 1 hv hu).mono (show max 0 0 ≤ E.d from max_le E.dlo E.dlo)
    have hm := plot_shift_band_all H.calibration.rapid.band (s.leg 1 x t) hv'
    refine (ha.mul hm).congr fun r _ => ?_
    evt []
    have e : s.w * (t + r • u) = s.w*t + r • (s.w*u) := by simp only [smul_eq_mul]; ring
    simp only [axial, leg, e, Axle.leg_shift]

/-! ## Sharp evaluation -/

variable {f : ℋ LF} {x y : ℋ Profile}

theorem jab_pure (hf : GoodLF E f) (k : ℋ ℤ) :
    Pure E E.d ⟨s.side, unit⟩ (s.jab f k) s.thin.aerial :=
  H.antenna.pure hf _

theorem feed_pure (hf : GoodLF E f) (k : ℋ ℤ) :
    Pure E E.d ⟨s.filter.src [] 1, unit⟩ (s.feed f k) (s.filter.goal s.pump) := by
  have p := H.armed.pure H.pumped hf k unit
  simp only [unit, Mat.one_mv] at p
  exact p

theorem ready (hf : GoodLF E f) (k : ℋ ℤ) (hx : Ball E E.w s.src x) :
    Job.Ready E E.w s.filter [] (s.inputs f k x) := by
  intro j
  fin_cases j
  · exact (H.jab_pure hf k).ball.mono E.relax le_rfl
  · exact (H.feed_pure hf k).ball.mono E.relax le_rfl
  · exact hx

/-- Jab localized in powers at the smoothing width. -/
theorem strip (hf : GoodLF E f) (k : ℋ ℤ) (p : ℋ (X 3))
    (hn : ¬ K.Negl (s.jab f k p)) :
    K.Bd (-E.d) (p 2) := by
  have ht : K.Bd 0 (s.thin.arg p) := by
    by_contra ht
    exact hn (H.antenna.localized hf _ ht)
  change K.Bd 0 (Axle.b s.index * K.val ^ s.d * p 2) at ht
  obtain ⟨j, hj⟩ := Fixed.finite s.index
  evrw [H.scale, hj] at ht
  dominance only [ht, Axle.b_pos j]

/-- Thinness: last coordinate on leg zero moves transversely. -/
theorem thin (hf : GoodLF E f) (k : ℋ ℤ) (x : ℋ Profile) :
    RowThin s.filter.gate [] E.d (s.filter.pack [] (s.inputs f k x)) := by
  refine ⟨s.filter.leaf [] 0, .all (Job.leaf_mem ..), Pi.single 2 1, ?_, ?_⟩
  · change K.Lo 0 ((Pi.single 2 1 : X 3) ⬝ᵥ (((s.filter.scene []).leaf 0).proj.mv
      (s.filter.scene []).out.ray))
    simpa [scene, Axle.ray, Axle.leaf0] using (K.const_mag (sub_ne_zero.mpr Axle.s_lt.ne)).lo
  · intro p hp
    simp only [Job.pack_leaf]
    by_contra hn
    exact hp (by simpa using H.strip hf k p hn)

theorem status (hf : GoodLF E f) (k : ℋ ℤ) (hx : Ball E E.w s.src x) :
    Job.Status E E.w s.filter [] (s.inputs f k x) (s.op f k x)
      (K.val ^ E.d • s.filter.ray [] (s.inputs f k x)) := by
  have hb : K.Bd E.w (s.filter.phase []) := Bd.zero
  obtain ⟨_, p, q⟩ := (Quad4.bd_iff ..).mp hb
  have g := SlowPhase.of_quad (E.dlo.trans E.relax) H.key.phase_eq p q
  exact H.key.thin hf H.scale (g.glideRow H.key.toValid.screen) k
    (H.ready hf k hx) (H.thin hf k x)

theorem ball (hf : GoodLF E f) (k : ℋ ℤ) (hx : Ball E E.w s.src x) :
    Ball E E.w s.dst (s.op f k x) :=
  (H.status hf k hx).ball

/-! ## Polarization and central comparison -/

/-- Antenna comparison survives the weight, even beyond
subpower t, by localization and rapid decay. -/
theorem jab_echo (hf : GoodLF E f) (k : ℋ ℤ) (p : ℋ (X 3)) (t : ℋ ℝ) :
    Echo (wt t • s.side.pos (s.jab f k) (s.leg 0 p t))
      (wt t • s.thin.aerial (s.leg 0 p t)) := by
  have a := H.jab_pure hf k
  by_cases h : K.Bd 0 t
  · simpa only [unit, Mat.one_mv] using (a.echo (s.leg 0 p t)).smul (wt_bd h)
  have hoff : ¬ K.Bd 0 (s.thin.arg (s.leg 0 p t)) := by simpa only [arg]
  have hn : K.Negl (wt t • s.side.pos (s.jab f k) (s.leg 0 p t)) :=
    wt_negl a.ball.rapid_pos (H.antenna.pos_local hf _ hoff)
      H.antenna.size.modt 2 (.all (s.arg p t).symm)
  refine ⟨hn _, ?_⟩
  evrw [H.antenna.off hoff]
  simpa only [smul_zero, sub_zero] using hn (-bonus)

theorem cont_density (hf : GoodLF E f) (k : ℋ ℤ) (hx : Ball E E.w s.src x)
    (p : ℋ (X 3)) :
    Ev (Continuous (s.density (s.filter.sample [] (s.inputs f k x)) p)) := by
  have hc (j : Fin 3) :
      Ev (Continuous (s.filter.sample [] (s.inputs f k x) j)) :=
    rapid_cont (H.ready hf k hx j).rapid_pos
  evt [hc 0, hc 1, hc 2] with h₀ h₁ h₂
  have hl (j : Fin 3) : Continuous (s.leg j p) := by
    have hh := (s.leg_cont j).comp
      (show Continuous (fun t : ℝ => (p, t)) from continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def, Function.uncurry] using hh
  unfold density
  exact ((h₀.comp (hl 0)).mul (continuous_const.mul (h₁.comp (hl 1)))).mul
    (h₂.comp (hl 2)).star

theorem density_echo (hf : GoodLF E f) (k : ℋ ℤ) (hx : Ball E E.w s.src x)
    {φ : ℋ Scalar} (hm : Match s.start x φ)
    (p : ℋ (X 3)) (t : ℋ ℝ) :
    Echo (wt t • s.density (s.filter.sample [] (s.inputs f k x)) p t)
      (wt t • s.axial.density φ p t) := by
  have h₀ := H.jab_echo hf k p t
  have h₁ := (Echo.same (fixed_coeff s).bd).mul ((H.feed_pure hf k).echo (s.leg 1 p t))
  simp only [unit, Mat.one_mv] at h₁
  have h₂ : Echo (s.src.pos x (s.leg 2 p t)) (φ (s.axial.point p t)) := by
    refine ⟨(hx.rapid_pos.pays _).mono neg_zero.le, ?_⟩
    refine (hm (s.axial.point p t)).congr ?_
    evt []
    rw [s.signal]
    rfl
  change Echo _ (wt t • ((s.thin.aerial (s.leg 0 p t) * _) * _))
  unfold density
  simp only [← smul_mul_assoc]
  exact (h₀.mul h₁).mul h₂.conj

/-- Output tracks the axial operator on matched positive input; the
other two slots already suffice to ensure polarization. Integrate
the pointwise Echo in the axial through-ray formula. -/
theorem pure (hf : GoodLF E f) (k : ℋ ℤ) (hx : Ball E E.w s.src x)
    {φ : ℋ Scalar} (hφ : Axial.Soft φ) (hm : Match s.start x φ) :
    Pure E E.w s.finish (s.op f k x) (s.axial.op φ) := by
  refine ((H.status hf k hx).pure ⟨(H.jab_pure hf k).neg, (H.feed_pure hf k).neg⟩
    s.finish.frame).change ?_
  intro p
  have h := Echo.integral (H.cont_density hf k hx p)
    ((H.axial_good.continuous hφ).mono fun h => h p) (H.density_echo hf k hx hm p)
  refine h.err.congr ?_
  evt [H.key.phase_eq, H.scale, H.axial_good.eq hφ] with he hs eq
  rw [Pi.sub_apply, Pi.smul_apply, eq, ← s.ray he, hs]

/-! ## Shift tests

Ask for output velocity v'; shift event/feed labels accordingly
with free axial increment r. This transports plots if the
signal flight has corresponding input velocity v, the event
shift fits the LF velocity constraint (fine at E.v, zero for
non-arc plots), and we can produce the antenna flight too.

* Same logical velocity through the stage: take r zero to keep
  antenna motion parallel to strip.
* Absorb an axial velocity increment fine at the smoothing
  scale, starting with v fine there too (arc test): take r minus
  the increment. Now antenna motion is fine at the smoothing
  scale instead, so its flight follows just by its cap from
  the zero-velocity flight.
-/

variable {T : Trail E} {c : ℋ (ℝ → Profile)} {v : ℋ (X 3)}

private theorem jab_flight (k : ℋ ℤ) {d : ℋ (X 4)}
    (hd : Velocity T.kind E.v d)
    (thin : Ev (Axle.θ d = 0) ∨ K.Fine E.d d) :
    Flight T E.d s.side ((model.leaf 0).proj.mv d) (fun t => s.jab (T.f t) k) := by
  rcases thin with he | hu
  · exact H.antenna.flight (hd.mv (K.const_bd _)) he _
  have hu' : Velocity T.kind E.d d := ⟨hu, hd.stop⟩
  have h : Flight T E.d s.side 0 (fun t => s.jab (T.f t) k) :=
    H.antenna.flight .zero (.all rfl) _
  exact ⟨h.ball, travels_cap (hu'.mv (K.const_bd _)) E.dlo
    (fun t ht => (h.ball t ht).rapid)
    ((travels_zero (.all rfl)).mp h.travels)⟩

private theorem event_flight (k : ℋ ℤ) {v' : ℋ (X 3)} (r : ℋ ℝ)
    (hd : Velocity T.kind E.v (Axle.event s.index v' r))
    (thin : Ev (Axle.θ (Axle.event s.index v' r) = 0) ∨
      K.Fine E.d (Axle.event s.index v' r))
    (he : Ev (v' + r • StableAttractors.axis (X 3) i = v))
    (hc : Flying T E.w s.start v c) :
    Flying T E.w s.finish v' (fun t => s.op (T.f t) k (c t)) := by
  refine ⟨fun t ht => H.ball (T.good t ht) k (hc.ball t ht), ?_⟩
  refine H.key.travels (c := fun t => s.inputs (T.f t) k (c t)) E.top hd ?_ ?_ k ?_
  · evt []
    rw [Job.atRay, scene]
    exact Axle.event_out ..
  · evt []
    intro p t
    simp [phase]
  intro j
  simp only [Job.atLeaf, scene]
  fin_cases j
  · exact (H.jab_flight k hd thin).mono E.relax
  · exact (H.armed.flight H.pumped (hd.mv (K.const_bd _)) k).mono E.relax
  · have e : Ev ((model.leaf 2).proj.mv (Axle.event s.index v' r) =
        s.start.frame.mv v) := by
      evt [H.axis, he] with hi he
      rw [← Axle.leg, Axle.event_leg _ s.index.isLt, hi, he]
      rfl
    change Flight T E.w s.src ((model.leaf 2).proj.mv _) c
    evrw [e]
    exact hc

theorem flying (hv : Velocity T.kind E.v v) (k : ℋ ℤ)
    (hc : Flying T E.w s.start v c) :
    Flying T E.w s.finish v (fun t => s.op (T.f t) k (c t)) := by
  refine H.event_flight k 0 ?_ (.inl ?_) (by evt []; simp) hc
  · refine ⟨event_fine s hv.fine .zero, fun h => ?_⟩
    evt [hv.stop h] with he
    rw [he, Axle.event_zero]
  · evt []
    exact (mul_eq_zero.mp (Axle.event_θ ..)).resolve_left (Axle.b_pos _).ne'

theorem absorb (ht : T.kind = .arc) (k : ℋ ℤ) {b : ℋ ℝ}
    (hv : K.Fine E.d v) (hb : K.Fine E.d b)
    (hc : Flying T E.w s.start v c) :
    Flying T E.w s.finish (v + b • StableAttractors.axis (X 3) i)
      (fun t => s.op (T.f t) k (c t)) := by
  have hd := event_fine s (hv.add (Axial.Good.axis_fine hb i)) hb.neg
  refine H.event_flight k (-b) ⟨hd.mono E.lag, fun h => (h ht).elim⟩ (.inr hd) ?_ hc
  evt []
  rw [neg_smul, add_neg_cancel_right]

/-! ## Locality for twins

A potential probe of the two inputs is tested at a contact. Non-negligibility
would require all three slots to meet. Slot 0 forces the event thin label to
be small on our scale; the axial geometry then puts slot 2 inside the agreed
region. No estimate by a central kernel is needed here.
-/

private theorem focus (hf : GoodLF E f) (k : ℋ ℤ)
    {X' : ℋ Job.Trio} (hX : Job.Ready E E.w s.filter [] X')
    (he : Ev (X' 0 = s.jab f k)) {p q : ℋ (X 3)}
    (hp : K.Bd (-E.d) (p - s.finish.frame.mv q))
    (hn : ¬ K.Negl (s.filter.act [] f k X' p)) :
    ∃ u : ℋ (X 3), K.Bd (-E.d) (u - s.start.frame.mv q) ∧ ¬ K.Negl (X' 2 u) := by
  obtain ⟨z, hw, hx⟩ := H.key.contact E.top hf hX hn
  simp only [Job.atRay, Job.atLeaf, scene] at hw hx
  have hl : -0.5 ≤ -E.d := neg_le_neg (E.le.trans (by price only))
  have ht : K.Bd (-E.d) (Axle.θ z) := by
    obtain ⟨v, hv, hv'⟩ := hx 0
    evrw [he] at hv'
    have h : K.Bd (-E.d) (v 2 - Axle.θ z) :=
      (hv.mono hl).mono_left (.all (norm_le_pi_norm (v - (model.leaf 0).proj.mv z) 2))
    simpa only [sub_sub_cancel] using (H.strip hf k v hv').sub h
  have hlabel : K.Bd (-E.d)
      (Axle.tx.A.mv (model.out.proj.mv z) - s.finish.frame.mv q) := by
    refine (hp.sub ((K.const_bd Axle.tx.A).mv₀ (hw.mono hl))).congr ?_
    evt []
    rw [show s.filter.tx = Axle.tx from rfl, Tx.back, show Axle.tx.d = 0 from rfl,
      sub_zero, Mat.mv_sub, Mat.mv_inv_mv Axle.tx_ok.2.1.ne', sub_sub_sub_cancel_left]
  have hsig : K.Bd (-E.d) ((model.leaf 2).proj.mv z - s.start.frame.mv q) := by
    have h := (K.const_bd Axle.step).mv₀ hlabel
    have ht' := (ht.smul (K.const_bd Axle.offset)).mono (add_zero _).le
    exact (h.add ht').congr (.all (Axle.signal s.index ..).symm)
  obtain ⟨u, hu, hu'⟩ := hx 2
  exact ⟨u, ((hu.mono hl).add hsig).congr (.all (sub_add_sub_cancel ..)), hu'⟩

variable {P : Pairing E} {k k' : ℋ ℤ}

/-- Slot agreements: global in powers for antenna and pump;
for signal just near the logical point. Thus in the row
difference test it suffices to probe slot 2. The output inherits
the local comparison, conjugating the signal scale factor. -/
theorem twins (hs : Shift P k k') {a : ℋ ℂ}
    (hx : Twins P E.w s.start k a x y) :
    Twins P E.w s.finish (k+δ) (star a) (s.op P.f k x) (s.op P.g k' y) := by
  refine ⟨H.ball P.left k hx.left, H.ball P.right k' hx.right,
    hx.bd.mono_left (.all (norm_star _).le), ?_⟩
  intro hk p hp
  have time := Relay.has_pred hk (clock.mono fun c => c.legal.1)
  let v : ℋ (Fin 3 → ℂ) := ![1, 1, a]
  have e : Ev (star a = Job.cubic v) := by
    evt []; simp [Job.cubic, v]
  evrw [e]
  refine H.key.probe E.top hs hk (H.ready P.left k hx.left)
    (H.ready P.right k' hx.right) ?_ {2} ?_ p ?_
  · intro j
    fin_cases j
    · exact K.const_bd 1
    · exact K.const_bd 1
    · exact hx.bd
  · intro j hj
    fin_cases j
    · change K.Similar (s.jab P.f k) ((1 : ℂ) • s.jab P.g k')
      simp only [one_smul]
      refine H.antenna.sync (hs.sub _) ?_
      simpa only [sub_add_cancel]
    · change K.Similar (s.feed P.f k) ((1 : ℂ) • s.feed P.g k')
      simp only [one_smul]
      exact H.armed.sync H.pumped hs time
    · simp at hj
  · intro j hj X' hX h₂ h₀
    simp only [Finset.mem_singleton] at hj
    subst j
    by_contra hn
    obtain ⟨u, hu, hu'⟩ := H.focus P.left k hX (h₀ 0 (by simp)) hp hn
    apply hu'
    evrw [h₂]
    exact hx.touch time u hu

/-! ## Comparison with a run -/

/-- Use the row ticket rule (pump on slot 1), now that we have
the antenna signal seen at the correct epoch. -/
theorem deliver {R : Performance E A} (h : Seen R E.w s.src k x) :
    Delivered R E.w s.dst (k+δ) (s.op R.r.lf k x) := by
  have h₀ := (H.antenna.deliver R (k - s.thin.fold.ticks)).seen
  simp only [sub_add_cancel] at h₀
  have h₁ := H.armed.seen H.pumped R k
  refine ⟨H.ball R.good k h.ball, H.key.settle_one R.plays H.key.mem Job.mono_only ?_⟩
  refine H.key.test (x := s.inputs R.r.lf k x) E.top ⟨1, H.pumped⟩ ?_
  intro j
  fin_cases j
  · exact ⟨h₀.ball.mono E.relax le_rfl, h₀.2⟩
  · exact ⟨h₁.ball.mono E.relax le_rfl, h₁.2⟩
  · exact h

end Live
end Stage

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
