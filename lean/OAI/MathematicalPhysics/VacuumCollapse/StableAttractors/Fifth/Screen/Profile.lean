module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Level
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Pixel modulation and admissibility

The A modulation is based on minus level, the B modulation is
the recorded screen eikonal. We verify `Pixel.Valid`, the path
test, and frequency facts (notably the conormal form of the
total phase, in `Seated.total`).

In particular we get the demodulation gain: subtracting linear
phase from modulation phase leaves an exponential with cheaper
derivative costs. The phase difference has zero label gradient
at the aim; localization gives the gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance Est EvRW Price VDom

open Ep (K l)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate EstAuto
open Ret (grad)
open scoped Topology

/-! ## The unit modulation

Throughout `i` indexes the beam (false = A). In the signed interaction,
modulation phase is ℓ times `ratio` times `motif`, and the phase
difference as above is the same with `remainder`. In the FlashAtom
itself both additionally use a sign to convert back to positive carrier.
-/

@[expose]
def ratio (ν : ℝ) : Bool → ℝ
  | false => ν
  | true => 1

theorem ratio_mag {ν : ℋ ℝ} (h : K.Mag 0 ν) (i : Bool) : K.Mag 0 (ratio ν i) := by
  cases i
  · exact h
  · change K.Mag _ (1 : ℋ ℝ)
    dominance

theorem sign_mag (s : ℋ Bool) : K.Mag 0 (sign s) := by
  have h : Ev (|sign s| = 1) := by
    evt []
    cases s <;> simp [sign]
  vdom [h]

variable [Epoch] {c : Tint}

@[expose] section
variable [Cur]

namespace Seat

variable (q : Seat c)

/-- Unit modulation phase on labels, with direction parameter. -/
def motif (i : Bool) (z : X 3 × X 3) : ℝ :=
  if i then q.beta z else q.imprint z.2

def remainder (i : Bool) (z : X 3 × X 3) :=
  q.motif i z - q.dir i ⬝ᵥ z.2

def onChart (i : Bool) (p : X 3 × X 4) :=
  q.motif i (p.1, (q.eye i).Y p.2)

/-- Gradient in spacetime, as function of both parameters. -/
def line (i : Bool) (p : X 3 × X 4) : X 4 :=
  fun j => pd (.inr j) (q.onChart i) p

variable (k : X 3) (b : Glyph) (σ : Bool) (ν : ℝ) (i : Bool)

theorem pix_beta (y : X 3) :
    (q.pix k b σ ν).beta i y = ratio ν i * q.motif i (Aim.dir k, y) := by
  cases i <;> simp [pix, ratio, motif]

theorem pix_freq :
    (q.pix k b σ ν).polar.freq i =
      grad (fun x => ratio ν i * q.onChart i (Aim.dir k, x)) := by
  change grad (fun x => (q.pix k b σ ν).beta i ((q.eye i).Y x)) = _
  simp only [pix_beta, onChart]

theorem pix_omega :
    let m := q.pix k b σ ν
    K.val ^ c.x * m.ω i = sign (m.positive i) * (ell k * ratio ν i) := by
  have h := ne_of_gt (Real.rpow_pos_of_pos K.pos c.x)
  cases i
  · exact mul_div_cancel₀ _ h
  · simpa [Pixel.positive, pix, ratio, sign] using mul_div_cancel₀ (ell k) h

theorem pix_p (y : X 3) :
    let m := q.pix k b σ ν
    (m.atom i).p y =
      ex ((sign (m.positive i) * (ell k * ratio ν i)) *
        q.motif i (Aim.dir k, y)) * m.amp i y := by
  intro m
  have a : (m.atom i).p y =
      turn (m.positive i) (ex ((ell k * ratio ν i) * q.motif i (Aim.dir k, y)) * m.amp i y) := by
    rw [mul_assoc (ell k), ← q.pix_beta k b σ ν i]
    unfold Pixel.atom turn
    split <;> rfl
  rw [a]
  unfold turn sign
  split
  · rw [one_mul]
  rename_i h
  have ha : star (m.amp i y) = m.amp i y := by
    cases i
    · exact Complex.conj_ofReal _
    · exact (h rfl).elim
  rw [star_mul', ha]
  simp [ex, ← Complex.exp_conj]

theorem pix_amp (y : X 3) :
    let m := q.pix k b σ ν
    (m.atom i).amp c (q.dir i) y =
      ex ((sign (m.positive i) * (ell k * ratio ν i)) *
        q.remainder i (Aim.dir k, y)) * m.amp i y := by
  unfold FlashAtom.amp FlashAtom.phase
  dsimp only
  rw [pix_p]
  unfold Pixel.atom
  rw [pix_omega]
  unfold ex remainder
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem pix_offset (x : X 4) :
    (q.pix k b σ ν).offset c i x = (ell k * ratio ν i) *
      q.remainder i (Aim.dir k, (q.eye i).Y x) := by
  let m := q.pix k b σ ν
  let y := (q.eye i).Y x
  change ell k * (q.pix k b σ ν).beta i y -
    sign (m.positive i) * ((K.val ^ c.x * (q.pix k b σ ν).ω i) * (q.dir i ⬝ᵥ y)) =
    (ell k * ratio ν i) * (q.motif i (Aim.dir k, y) - q.dir i ⬝ᵥ y)
  rw [pix_omega, pix_beta]
  unfold m sign
  split <;> ring

end Seat
end

variable {q : ℋ (Seat c)}

private theorem vanish (k : ℋ (X 3)) (b : ℋ Glyph) (σ : ℋ Bool) (ν : ℋ ℝ)
    (i : Bool) {y : ℋ (X 3)} (hy : ¬ K.Bd (-(c.h/2)) (y - q.label i)) :
    Ev (∀ᶠ z in 𝓝 y, (q.pix k b σ ν).amp i z = 0 ∧ ((q.pix k b σ ν).atom i).p z = 0 ∧
      ((q.pix k b σ ν).atom i).amp c (q.dir i) z = 0) := by
  evt [mask_germ hy] with h
  filter_upwards [h] with z hz
  have v : (q.pix k b σ ν).amp i z = 0 := by
    cases i <;> simp [Seat.pix, Seat.cut, hz]
  rw [v, Seat.pix_amp, Seat.pix_p, v]
  simp

variable [Ladder]

theorem rf_gap (c : Tint) : c.rf ≤ c.h/4 := by
  cases c <;> dsimp only [Tint.rf, Tint.h, Tint.r] <;> price

private theorem scale_hi (c : Tint) : c.x ≤ Ep.p := by
  cases c <;> dsimp only [Tint.x] <;> price

/-! ## Phase gradients -/

variable [ShortRoutes] [Ep.Photo] [Anchor] [Ep.TiltKit] [Ep.SightKit]

namespace Seated

variable (hq : Seated q)
include hq
variable (i : Bool)

theorem motif : Sends (q.motif i) (pole, q.label i) 0 := by
  cases i
  · exact hq.imprint.comp (Sends.id _).snd
  · exact hq.beta

private theorem motif_center :
    Ev (∀ v, fderiv ℝ (q.motif i) (q.aim.w, q.label i) (0, v) = q.dir i ⬝ᵥ v) := by
  cases i with
  | true => exact hq.beta_center
  | false =>
    evt [(hq.imprint.glide Around.refl).diff] with d
    intro v
    have t := Tangent.id (q.aim.w, q.label false) (0, v)
    exact (t.snd.push d).eqn.trans (imprint_dot q _ _)

theorem onChart : Sends (q.onChart i) (pole, 0) 0 := by
  have a := Sends.id (pole, (0 : X 4))
  exact ((hq.motif i).comp (a.fst.pair ((hq.Y_sends i).comp a.snd)) :)

theorem line_center :
    Ev (q.line i (q.aim.w, q.center) = q.part i) := by
  have d := ((hq.Y_sends i).glide hq.center_here.around).diff
  have f := ((hq.motif i).glide (hq.toReady.w_here.pair Around.refl)).diff
  evt [d, f, hq.motif_center i, hq.pull_dot i] with d f g h
  funext j
  unfold Seat.line pd
  rw [axis_inr]
  have t := Tangent.id (q.aim.w, q.center) (0, axis _ j)
  have s := ((t.fst.pair (t.snd.push d)).push f).eqn.trans (g _)
  refine s.trans ((h (axis _ j)).trans ?_)
  rw [axis_pi, dotProduct_single, mul_one]

theorem line_cap {p : ℋ (X 3 × X 4)} (hp : Around (pole, 0) p) :
    K.Sym Ep.z 0 (q.line i) p :=
  Gauge.Sym.pi fun j => ((hq.onChart i).glide hp).pd (.inr j)

theorem line_close {p : ℋ (X 3 × X 4)} (hp : Around (pole, 0) p) :
    K.Bd (-0.7*l) (q.line i p - q.part i) := by
  evrw [← hq.line_center i]
  exact cap_close hp (hq.toReady.w_here.pair hq.center_here.around) fun _ h => hq.line_cap i h

/-- Transversality persists on the ball. -/
private theorem line_transverse
    (v : ℋ (X 3 × X 4 → X 4))
    (hv : ∀ p : ℋ (X 3 × X 4), Around (pole, 0) p → K.Sym Ep.z 0 v p)
    (g : K.Lo 0 (q.trio.dot (q.part i) (v (q.aim.w, q.center))))
    {p : ℋ (X 3 × X 4)} (hp : Around (pole, 0) p) :
    K.Lo 0 ((metric c p.2).inv.bil (q.line i p) (v p)) := by
  let f : ℋ (X 3 × X 4 → ℝ) := fun p => (metric c p.2).inv.bil (q.line i p) (v p)
  have cap (p : ℋ (X 3 × X 4)) (h : Around (pole, 0) p) : K.Sym Ep.z 0 f p := by
    have m := metric_inv_glide c h.snd.here
    have a := ((Sends.id _).snd.glide h).kthen (m.cap (metric_inv_bd c h.snd.here))
    unfold f
    est [hq.line_cap i h, hv p h]
  have e := cap_close hp (hq.toReady.w_here.pair hq.center_here.around) cap
  evrw [← hq.line_center i] at g
  change K.Lo 0 (f (q.aim.w, q.center)) at g
  change K.Lo 0 (f p)
  dominance +defeq only [g, e]

/-! ## Cheap demodulation -/

private theorem remainder_glide {p : ℋ (X 3 × X 3)} (hp : Around (pole, q.label i) p) :
    Glide (q.remainder i) p :=
  ((hq.motif i).glide hp).sub (((Sends.id _).snd.glide hp).dot (hq.dir_bd i))

private theorem pd_center (j : Fin 3) :
    Ev (pd (.inr j) (q.remainder i) (q.aim.w, q.label i) = 0) := by
  evt [((hq.motif i).glide (hq.toReady.w_here.pair Around.refl)).diff, hq.motif_center i]
    with d g
  unfold pd Seat.remainder
  rw [axis_inr, fderiv_fun_sub d _, sub_apply, g,
    fderiv_dot (differentiableAt_const _) differentiableAt_snd]
  · simp [fderiv_snd]
  · fun_prop

/-- Demodulation: within cost `−r` in direction and labels, derivative
cost gains almost r (take d = x − r + z or larger). -/
private theorem demod {k : ℋ (X 3)} (hk : Wide q.page k)
    {a : ℋ ℝ} (ha : K.Bd c.x a)
    {r d : ℝ} (hr : 0.8*l ≤ r ∧ r ≤ c.h ∧ c.x - r + Ep.z ≤ d)
    {y : ℋ (X 3)} (hy : K.Bd (-r) (y - q.label i)) :
    K.Sym d 0 (fun z => ex (a * q.remainder i (Aim.dir k, z))) y := by
  let p : ℋ (X 3 × X 3) := (Aim.dir k, y)
  have h : K.Bd (-r) (p - (q.aim.w, q.label i)) :=
    ((hk.angle.mono (by price only [hr])).prodMk hy :)
  have hw := hq.toReady.w_here.pair (Around.refl (a := q.label i))
  have hp := hw.trans (h.mono (by price))
  have g := hq.remainder_glide i hp
  let f : ℋ (X 3 → ℝ) := fun y => q.remainder i (p.1, y)
  have hf : Glide f p.2 := by
    have t := ((Sends.const hp.fst).pair (Sends.id _)).glide hp.snd
    exact (t.kthenD g :)
  have cheap : K.Wander d (-c.x) f p.2 := by
    refine Gauge.Drift.kof_pd hf.uc fun j => ?_
    apply ((hf.pd j).drift.kpay (by price only [gaps c, hr]) (by price only [gaps c, hr])).ksym
    -- Higher derivatives paid. First derivative: center cancellation.
    have t := cap_lip hp hw (fun _ hb => (hq.remainder_glide i hb).pd (.inr j)) h
      (t := -c.x + d) (by price)
    refine t.congr ?_
    evt [hq.pd_center i j, g.diff] with e v
    rw [e, sub_zero]
    exact pd_inr j v
  exact (((cheap.ksmul ha).kmono (by price)).kcis :)

end Seated

/-! ## Pixels -/

namespace Seated

variable (hq : Seated q) {k : ℋ (X 3)} (hk : Wide q.page k)
variable (b : ℋ Glyph) (σ : ℋ Bool) {ν : ℋ ℝ}
include hq hk

theorem total {x : ℋ (X 4)} (hx : Here x) :
    Ev ((q.pix k b σ ν).polar.total x =
      ell k * (phi c (Aim.dir k, x) + (q.mu (Aim.dir k, x) - ν) * q.s x)) := by
  evt [hq.mismatch hk.dir_here hx] with h
  change ell k * (ν * q.imprint ((q.eye false).Y x)) +
    ell k * q.beta (Aim.dir k, (q.eye true).Y x) = _
  rw [h]
  unfold Seat.s
  ring

theorem frequency (i : Bool) {x : ℋ (X 4)} (hx : Here x) :
    Ev ((q.pix k b σ ν).polar.freq i x = ratio ν i • q.line i (Aim.dir k, x)) := by
  evt [((hq.onChart i).glide (hk.dir_here.pair hx.around)).diff] with h
  have g : DifferentiableAt ℝ (fun y => q.onChart i (Aim.dir k, y)) x :=
    h.comp x ((differentiableAt_const _).prodMk differentiableAt_id)
  rw [Seat.pix_freq]
  funext j
  rw [Pi.smul_apply, Seat.line, pd_inr _ h, grad, pd_mul _ (differentiableAt_const _) g,
    pd_const, zero_mul, zero_add, smul_eq_mul]

omit hk in
theorem center_gradient (i : Bool) :
    Ev (gradY ((q.pix q.aim.ξ b σ 1).beta i) (q.label i) = q.dir i) := by
  have hw : Around pole q.aim.w := hq.toReady.w_here
  evt [hq.motif_center i, ((hq.motif i).glide (hw.pair Around.refl)).diff] with h d
  have g : (q.pix q.aim.ξ b σ 1).beta i = fun y => q.motif i (q.aim.w, y) := by
    have : ratio 1 i = 1 := by cases i <;> rfl
    funext y
    rw [Seat.pix_beta, this, one_mul]
    rfl
  rw [g]
  funext j
  rw [gradY, ← pd_inr _ d, pd, axis_inr, h, axis_pi, dotProduct_single, mul_one]

variable (hv : K.Mag 0 ν)
include hv

theorem pix_label (i : Bool) : Sends ((q.pix k b σ ν).beta i) (q.label i) 0 := by
  have e : Ev ((q.pix k b σ ν).beta i = fun y => ratio ν i * q.motif i (Aim.dir k, y)) :=
    Ev.all (funext fun y => q.pix_beta k b σ ν i y)
  have g := (hq.motif i).comp ((Sends.const hk.dir_here).pair (Sends.id _))
  have h := (ratio_mag hv i).1
  evrw [e]
  constructor
  · intro y hy
    exact Here.around ((h.mul (g.go hy).here).mono (by price))
  · intro y hy
    exact (((g.glide hy).ksmul h).kmono (b := -Ep.z) (by price) :)

theorem polar_ok (reg : Base.Regular (Ep.nom c.sender)) :
    Polar.Ok c.x c.h (Ep.nom c.sender) (q.pix k b σ ν).polar where
  slow := by price only [gaps c]
  gap := by price only [gaps c]
  hi := scale_hi c
  reg := reg
  freq := hk.ell_mag
  eye := hq.eye_ok
  drift i _ hx :=
    ((hq.pix_label hk b σ hv i).glide ((hq.Y_sends i).go (Here.around hx))).pay
      (by price only [gaps c])
  cross _ hx := by
    simp only [nom_metric]
    exact hq.cross hx
  self i x hx := by
    have h : K.Lo 0 (q.trio.dot (q.part i) (q.line i (q.aim.w, q.center))) := by
      evrw [hq.line_center i]
      exact (hq.self_mag i).2
    have g := hq.line_transverse i (q.line i) (fun _ e => hq.line_cap i e) h
      (hk.dir_here.pair (Here.around hx))
    evrw [hq.frequency hk b σ (ν := ν) i hx]
    simp only [nom_metric, Mat.bil_smul_left, Mat.bil_smul_right]
    dominance +defeq only [ratio_mag hv i, g]
  across i x hx := by
    let v : ℋ (X 3 × X 4 → X 4) := fun p => (q.eye (!i)).cov p.2
    have hv' (p : ℋ (X 3 × X 4)) (hp : Around (pole, 0) p) : K.Sym Ep.z 0 v p :=
      ((Sends.id _).snd.glide hp).kthen (hq.cov_cap _ hp.snd.here)
    have g := hq.line_transverse i v hv' (hq.across_lo i) (hk.dir_here.pair (Here.around hx))
    evrw [hq.frequency hk b σ (ν := ν) i hx]
    simp only [nom_metric, Mat.bil_smul_left]
    change K.Lo 0 (ratio ν i • (metric c x).inv.bil (q.line i (Aim.dir k, x)) (v (Aim.dir k, x)))
    dominance +defeq only [ratio_mag hv i, g]

/-- Gain on whole patch. -/
theorem coarse (i : Bool) {x : ℋ (X 4)} (hx : Here x) :
    K.Sym (c.x - 0.5*l) 0 (fun x => ex ((q.pix k b σ ν).offset c i x)) x := by
  have hs := hq.Y_sends i
  have h : K.Bd (-(0.8*l)) ((q.eye i).Y x - q.label i) :=
    (hs.go hx.around).mono (by price only)
  have g := hq.demod i hk (a := ell k * ratio ν i)
    (by dominance only [hk.ell_mag, ratio_mag hv i])
    (d := c.x - 0.5*l) (by price only [gaps c]) h
  simp only [Seat.pix_offset]
  exact ((hs.glide hx.around).pay (by price only [gaps c])).kthen g

variable (hb : UnitInk c b)
include hb

omit hv in
theorem amp_cap (i : Bool) (y : ℋ (X 3)) :
    K.Sym c.h 0 ((q.pix k b σ ν).amp i) y := by
  have g : K.Sym c.h 0 (q.cut i) y :=
    (mask_cap _ _ _).kcost (by price only [gaps c])
  cases i
  · change K.Sym _ _ (fun y => (q.cut false y : ℂ)) y
    est
  by_cases hy : K.Bd (-(c.h/2)) (y - q.label true)
  · have m := hq.target.comp ((Sends.const hk.dir_here).pair (Sends.id _))
    have e := m.glide (hy.mono (by price only [gaps c]))
    exact g.ksmul₀ ((e.pay (by price only [gaps c])).kthen (hb _))
  · refine (Gauge.Sym.kfixed 0).congr ?_
    evt [vanish k b σ ν true hy] with h
    exact h.mono fun _ hz => hz.1

/-- Larger gain from label cutoff. -/
theorem atom_cap (i : Bool) (y : ℋ (X 3)) :
    K.Sym (c.x - c.rf) 0 (((q.pix k b σ ν).atom i).amp c (q.dir i)) y := by
  by_cases hy : K.Bd (-(c.h/2)) (y - q.label i)
  · have e : K.Bd c.x (sign ((q.pix k b σ ν).positive i) * (ell k * ratio ν i)) := by
      dominance +defeq only [hk.ell_mag, ratio_mag hv i, sign_mag ((q.pix k b σ ν).positive i)]
    have d := hq.demod i hk e (d := c.x - c.rf) (by price only [gaps c, rf_gap c]) hy
    have a := d.kmul₀ ((hq.amp_cap hk b σ (ν := ν) hb i y).kcost
      (by price only [gaps c, rf_gap c]))
    refine a.congr ?_
    evt []
    exact Filter.Eventually.of_forall fun z => q.pix_amp k b σ ν i z
  · refine (Gauge.Sym.kfixed 0).congr ?_
    evt [vanish k b σ ν i hy] with h
    exact h.mono fun _ hz => hz.2.2

private theorem atom_valid (i : Bool) :
    FlashAtom.Valid c (q.dir i) (q.label i) ((q.pix k b σ ν).atom i) where
  mag := by
    have h : K.Mag c.x (K.val ^ c.x * (q.pix k b σ ν).ω i) := by
      simp only [Seat.pix_omega]
      dominance only [hk.ell_mag, ratio_mag hv i, sign_mag ((q.pix k b σ ν).positive i)]
    change K.Mag _ ((q.pix k b σ ν).ω i)
    dominance only [h]
  sym y := (hq.atom_cap hk b σ hv hb i y).kmono (by price)
  support y hy := by
    have v : ¬ K.Bd (-(c.h/2)) (y - q.label i) := fun h =>
      hy (h.mono (by cases c <;> dsimp only [Tint.h, Tint.r] <;> price))
    have h : Ev (((q.pix k b σ ν).atom i).p y = 0) := by
      evt [vanish k b σ ν i v] with g
      exact g.self_of_nhds.2.1
    evrw [h]
    dominance

/-- Admissibility, in particular for Incident. -/
theorem valid (reg : Base.Regular (Ep.nom c.sender)) : Pixel.Valid (q.pix k b σ ν) c where
  ok := hq.polar_ok hk b σ hv reg
  ready := { hq.blank_ready with
    card := fun i => by
      simp only [Pixel.spot, Multiset.card_singleton, Nat.cast_one]
      dominance
    atom := fun i a ha => by
      have h : Ev (a = (q.pix k b σ ν).atom i) := ha.mono fun g => Multiset.mem_singleton.mp g
      evrw [h]
      exact hq.atom_valid hk b σ hv hb i
  }
  cost := hq.amp_cap hk b σ (ν := ν) hb
  beta i _ hx :=
    ((hq.pix_label hk b σ hv i).go ((hq.Y_sends i).go
      (Here.around hx))).here.mono (by price)
  coarse i _ hx := hq.coarse hk b σ hv i hx

end Seated

/-- Pixel support confines the generation to a very small spot. -/
theorem Seated.hit_near (hq : Seated q) {k : ℋ (X 3)} {b : ℋ Glyph} {σ : ℋ Bool}
    {ν : ℋ ℝ} {x : ℋ (X 4)} (hx : Here x)
    (h : Pixel.Hit (q.pix k b σ ν) x) :
    K.Bd (-2 * l) (x - q.center) := by
  have hc := hq.center_here
  have a (i : Bool) : K.Bd (-2*l) ((q.eye i).Y x - (q.eye i).Y q.center) :=
    (h i).mono (by price)
  have s : K.Bd (-2*l) (q.s x - q.s q.center) := by
    have v := hq.Y_sends false
    have g := hq.imprint.lip (v.go hx.around) (v.go hc.around) (a false)
    simp only [Seat.s]
    vdom [g]
  have e : K.Bd (-2*l) (q.record x - q.record q.center) :=
    ((a true).prodMk s :)
  have d := hq.recover.toSends.lip (hq.record.go hx.around) (hq.record.go hc.around) e
  evrw [hq.recover.left hx.around, hq.recover.left hc.around] at d
  exact d

/-! ## Frequency paths

With plot inputs we have plot estimates even in radial tests
(phases, not exponentials). Motif and target only see angle, and
the small angle changes along Tune move the payload argument by less
than the scale of the amplitude.
-/

namespace Seated

variable (hq : Seated q) {m : PlotKind} {k : ℋ (ℝ → X 3)} (hk : Tune q.page m k)
variable {b : ℋ (ℝ → Glyph)} (hb : InkPath c m b)
variable (σ : ℋ Bool) {ν : ℋ (ℝ → ℝ)}
variable (plot : K.Plot m ν)
variable (mag : ∀ t : ℋ ℝ, K.PlotDom m t → K.Mag 0 (ν t))
variable (close : ∀ t : ℋ ℝ, K.PlotDom m t → K.Fine 0 (ν t - ν 1))

include hq hk hb

private theorem amp_plot (i : Bool) {y : ℋ (X 3)} (hy : Around (q.label i) y) :
    K.Plot m (fun t => (q.pix (k t) (b t) σ (ν t)).amp i y) := by
  have v : K.Bd 0 (q.cut i y) := (mask_cap _ _ _).kval
  cases i
  · have h : K.Bd 0 (Complex.ofReal (q.cut false y)) := by dominance only [v]
    exact Scale.Plot.const_bd h
  · have g := hq.target.comp ((Sends.id _).pair (Sends.const hy))
    refine (Scale.Plot.const_bd v).smul (plot_eval b (q.target (Aim.dir (k 1), y))
      (hk.at_dir_sends g) ?_ (b := 0) (d := c.h)
      (fun t ht z _ => hb.unit t ht z) (fun z _ => hb.plot z))
    intro t ht
    obtain ⟨_, hd, d⟩ := (hk.fine_angle t ht).exists_bd
    have e := g.lip (hk.wide t ht).dir_here hk.base.dir_here d
    dominance +defeq only [hd, e]

include plot mag close

theorem path :
    Pixel.Path m (fun t => q.pix (k t) (b t) σ (ν t)) := by
  have pr (i : Bool) : K.Plot m (fun t => ratio (ν t) i) := by
    cases i
    · exact plot
    · exact K.plot_const _ (1 : ℝ)
  refine {
    polar := ⟨fun _ _ => Ev.all ⟨rfl, rfl⟩, hk.ell_plot, hk.inv_plot, ?_, ?_⟩
    same := fun _ _ => Ev.all ⟨rfl, rfl⟩
    amp := fun i _ hx => hq.amp_plot hk hb σ i ((hq.Y_sends i).go (Here.around hx))
    beta := ?_ }
  · intro i x hx
    have h : K.Plot m (fun t => q.line i (Aim.dir (k t), x)) := by
      refine hk.at_dir (fun d => q.line i (d, x)) (fun d hw => ?_)
      exact (((Sends.id _).pair (Sends.const (Here.around hx))).glide hw).kthen
        (hq.line_cap i (hw.pair (Here.around hx)))
    exact ((pr i).smul h).congr fun t ht =>
      (hq.frequency (hk.wide t ht) (b t) σ (ν := ν t) i hx).mono fun e => e.symm
  · intro i x hx t ht
    evrw [hq.frequency (hk.wide t ht) (b t) σ (ν := ν t) i hx,
      hq.frequency hk.base (b 1) σ (ν := ν 1) i hx]
    have y := hk.base.dir_here.pair (Here.around hx)
    have h := cap_close ((hk.wide t ht).dir_here.pair (Here.around hx)) y
      (fun _ h => hq.line_cap i h)
    have r : K.Fine 0 (ratio (ν t) i - ratio (ν 1) i) := by
      cases i
      · exact close t ht
      · simp only [ratio, sub_self]
        exact Scale.Fine.zero
    have u := r.smul_bd (hq.line_cap i y).kval
    have v := (ratio_mag (mag t ht) i).1.smul h
    rw [sub_self] at u
    refine (u.add (v.fine (by price))).congr ?_
    evt []
    rw [sub_smul, smul_sub]
    abel
  · intro i x hx
    have y := (hq.Y_sends i).go (Here.around hx)
    have h := hk.at_dir_sends ((hq.motif i).comp ((Sends.id _).pair (Sends.const y)))
    exact ((pr i).mul h).congr fun _ _ => Ev.all (Seat.pix_beta ..).symm

end Seated

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
