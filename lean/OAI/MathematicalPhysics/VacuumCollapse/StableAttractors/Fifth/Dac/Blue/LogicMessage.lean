module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicAccuracy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot

/-!
# Signals in Logic

Building the pared operation and central comparison by composition
along the blueprint. Here the meaning of a signal in a slot,
basic notation and operations, and pump (Master-bias)
signals. Through-component rules follow in Pass, Row, etc.

* `Ball`: split ball including width-label cap. Used at the
  coarse width through the axial filters only; thereafter
  and on auxiliary signals use actual smoothing width.
* `Pure`: cleans negative polarization and debris; read
  positive polarization along the logical frame. Computation
  then agrees (with a definite power gain) with a central one.
* `Flight`: plots / analytic covariance under translation.
* `Twins`: tracking local and time-causal dependence, with
  optional scaling, by coupling two computations.
* `Given`, `Delivered`: comparison with an actual run,
  with much higher accuracy than in central comparison.

The central pointwise operations are calibrated (`Cal`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue

set_option autoImplicit false

open scoped EvRW Price

open Scale
open Ep (K RefTime)
open Relay (topCap Light)
open scoped Relay

variable [Epoch]

/-- Fixed power gain for split approximation with central outputs. -/
@[price_unfold] def bonus := 10^(-8 : ℤ) * Ep.a

/-- Proof mode.
* LF width `v`, in labels (event cap shifted by the appropriate `Ep.a`).
* `d`: target smoothing width of the current path, e.g. m.
* `w`: coarse signal width, no worse than topCap.
  For the pared low-frequency calculation w=m, even when d is smaller.
* `sh`: split shift, extra suppression, e.g. of negative-helicity input at cut.
-/
structure Mode where
  v : ℝ
  d : ℝ
  w : ℝ
  sh : ℝ
  low : Low v
  ge : M ≤ d
  le : d ≤ Ep.m
  cap : (sh = 0 ∧ w = topCap) ∨ (sh = 0.95 ∧ w = Ep.m)

def GoodLF (E : Mode) (f : ℋ LF) := SharpLF E.v f

structure Trail (E : Mode) where
  kind : PlotKind
  f : ℋ (ℝ → LF)
  good (t : ℋ ℝ) : K.PlotDom kind t → GoodLF E (f t)
  plot : Ep.lfView.Plot kind f

structure Pairing (E : Mode) where
  f : ℋ LF
  g : ℋ LF
  left : GoodLF E f
  right : GoodLF E g
  τ : RefTime
  agrees : τ.Agrees Ep.lfView f g
  /-- focus point (logical labels) -/
  point : ℋ (X 3)

structure Performance (E : Mode) (A : Audience) where
  r : ℋ Run
  plays : A.allows r
  lf : FullLF E.v r.lf

/-- Unit ball in split pricing at cap w, split shift from mode. -/
abbrev Ball (E : Mode) (w : ℝ) (s : ℋ Socket) (x : ℋ Profile) := Fit s E.sh w 0 x

/-- Slot read versus central color, along the logical frame. -/
def Match (e : ℋ End) (x : ℋ Profile) (φ : ℋ Scalar) :=
  ∀ y : ℋ (X 3), K.Bd (-bonus) (e.socket.pos x (e.frame.mv y) - φ y)

structure Pure (E : Mode) (w : ℝ) (e : ℋ End) (x : ℋ Profile)
    (φ : ℋ Scalar) : Prop where
  ball : Ball E w e.socket x
  neg : K.Pays (bonus + E.sh) (e.socket.neg x)
  debris : K.Pays (bonus + E.sh + 0.01) (e.socket.debris x)
  read : Match e x φ

/-- Allowed translation velocity for a given kind of plot. -/
structure Velocity {n : ℕ} (m : PlotKind) (d : ℝ) (z : ℋ (X n)) : Prop where
  fine : K.Fine d z
  stop : m ≠ .arc → Ev (z = 0)

variable {E : Mode}

def Travels (m : PlotKind) (z : ℋ (X 3)) (x : ℋ (ℝ → Profile)) :=
  K.Plots m (fun t y => x t (y + t • z))

/-- A curve passes the translation test: ball at each parameter,
a plot after simultaneous shift of labels by t times velocity z. -/
structure Flight (T : Trail E) (w : ℝ) (s : ℋ Socket)
    (z : ℋ (X 3)) (x : ℋ (ℝ → Profile)) : Prop where
  ball (t : ℋ ℝ) : K.PlotDom T.kind t → Ball E w s (x t)
  travels : Travels T.kind z x

abbrev Flying (T : Trail E) (w : ℝ) (e : ℋ End) (z : ℋ (X 3)) :=
  Flight T w e.socket (e.frame.mv z)

/-- Comparing computations started at k, k'. -/
def Shift (P : Pairing E) (k k' : ℋ ℤ) := Ev (k' = k + P.τ.epochs)

/-- Two computations under paired LF. Conditional on LF agreement
horizon covering time k, related on a cell (logical focus point to
smoothing-scale accuracy), there differing by a factor a. -/
structure Twins (P : Pairing E) (w : ℝ) (e : ℋ End) (k : ℋ ℤ)
    (a : ℋ ℂ) (x y : ℋ Profile) : Prop where
  left : Ball E w e.socket x
  right : Ball E w e.socket y
  bd : K.Bd 0 a
  touch (hk : P.τ.has (Ep.mark k)) (z : ℋ (X 3))
      (hz : K.Bd (-E.d) (z - e.frame.mv P.point)) :
    K.Negl (x z - a • y z)

variable {A : Audience}

/-- Input signal, with guarantee of actual input across **all** tones. -/
structure Given (R : Performance E A) (w : ℝ) (s : ℋ Socket) (k : ℋ ℤ)
    (x : ℋ Profile) : Prop where
  ball : Ball E w s x
  input : Input R.r s k x

/-- Weaker: predicts only actual fundamental. -/
structure Seen (R : Performance E A) (w : ℝ) (s : ℋ Socket) (k : ℋ ℤ)
    (x : ℋ Profile) : Prop where
  ball : Ball E w s x
  head : Head R.r s k x

/-- As Given but at output. -/
structure Delivered (R : Performance E A) (w : ℝ) (s : ℋ Socket) (k : ℋ ℤ)
    (x : ℋ Profile) : Prop where
  ball : Ball E w s x
  sent : Sent R.r s k x

derive_ev GoodLF, Ball, Match, Pure
derive_ev Velocity, Travels, Flight, Flying, Shift, Twins
derive_ev Given, Seen, Delivered

/-! ## Widths -/

namespace Mode
variable (E : Mode)

theorem shift : 0 ≤ E.sh ∧ E.sh ≤ 0.95 := by
  rcases E.cap with h | h <;> rw [h.1] <;> norm_num

theorem vlo : 0 ≤ E.v := E.low.1

theorem lag : E.v ≤ E.d :=
  E.low.2.trans (le_trans (by
    unfold M
    have : 0 ≤ Ep.ε := (Epoch.tiny_pos _).le
    linarith) E.ge)

theorem dlo : 0 ≤ E.d := E.vlo.trans E.lag

variable [Ladder]

theorem relax : E.d ≤ E.w := by
  rcases E.cap with h | h
  · rw [h.2]
    exact E.le.trans (by price)
  · rw [h.2]
    exact E.le

theorem top : E.w ≤ topCap := by
  rcases E.cap with h | h <;> rw [h.2]
  price

theorem dtop : E.d ≤ topCap := E.relax.trans E.top
theorem vtop : E.v ≤ topCap := E.lag.trans E.dtop

theorem sharp {w : ℝ} (hw : w ≤ E.w) : SharpAt E.sh (E.v + Ep.a) w := by
  refine ⟨E.shift.1, E.shift.2, le_sub_iff_add_le.mp E.vtop, hw.trans E.top, ?_⟩
  rcases E.cap with h | h
  · exact .inl h.1
  rw [h.2] at hw
  exact .inr ⟨(add_le_add_left E.low.2 _).trans (by price), hw.trans (by price)⟩

theorem drive : Master.Allowed E.sh E.v := by
  refine ⟨E.vlo, le_sub_iff_add_le.mp E.vtop, ?_⟩
  rcases E.cap with h | h
  · exact .inl h.1
  · exact .inr ⟨h.1, (add_le_add_left E.low.2 _).trans (by price)⟩

theorem slow : 0 ≤ E.d ∧ E.d ≤ Ep.χ / 5 :=
  ⟨E.dlo, E.le.trans (by price)⟩

theorem screen : E.d ≤ Ep.χ / 4 := E.le.trans (by price)

end Mode

namespace GoodLF
variable {f : ℋ LF} (h : GoodLF E f)
include h

theorem light : Light E.v f := View.Band.mono h le_rfl le_rfl (by norm_num)

theorem slow : Light E.d f := h.light.weaken E.lag

variable [Ladder]

theorem screen : Light (Ep.χ / 4) f := h.slow.weaken E.screen

theorem top : Light topCap f := h.light.weaken E.vtop

theorem bank : Zone.bank.Good f := h.top.bank

theorem coarse : Ep.LFGood 0.051 1.001 f :=
  h.top.goodTop.mono le_rfl le_rfl (by norm_num)

end GoodLF

theorem GoodLF.zero (E : Mode) : GoodLF E 0 := View.Band.zero

def GoodLF.trail {f : ℋ LF} (hf : GoodLF E f) (m : PlotKind) : Trail E where
  kind := m
  f _ := f
  good _ _ := hf
  plot := by
    intro p hp
    have a := View.Band.bd hf p hp
    change K.g.Dom (f p) (1 * K.val ^ (-1.008 : ℝ)) at a
    simp only [one_mul] at a
    exact .const_bd (bd_iff_dom.mpr a)

theorem Performance.good [Ladder] (R : Performance E A) : GoodLF E R.r.lf :=
  sharp R.lf

variable {w w' : ℝ} {s : ℋ Socket} {e : ℋ End} {x y : ℋ Profile}

theorem Ball.top [Ladder] (h : Ball E w s x) (hw : w ≤ topCap) : Wide (-runBudget) x :=
  h.rapid.mono hw (by price)

theorem bonus_pos : 0 < bonus :=
  mul_pos (by positivity) Ep.a_pos

/-! ## Comparing pure signals -/

/-- Pointwise central comparison, specialized to cost zero. -/
abbrev Echo := Relay.Tracks 0 (-bonus)

namespace Echo
variable {a b c d : ℋ ℂ}

theorem right (h : Echo a b) : K.Bd 0 b := h.bd' (neg_nonpos.mpr bonus_pos.le)

theorem same (ha : K.Bd 0 a) : Echo a a := .refl ha

theorem mul (h : Echo a b) (h' : Echo c d) : Echo (a*c) (b*d) :=
  h.product h' (neg_nonpos.mpr bonus_pos.le)
    (zero_add _).le (add_zero _).le (zero_add _).le

end Echo

namespace Pure
variable {φ ψ : ℋ Scalar}

theorem echo (h : Pure E w e x φ) (y : ℋ (X 3)) :
    Echo (e.socket.pos x (e.frame.mv y)) (φ y) :=
  ⟨by simpa only [neg_zero] using h.ball.pos (e.frame.mv y), h.read y⟩

theorem change (h : Pure E w e x φ) (hh : K.Pays bonus (φ - ψ)) :
    Pure E w e x ψ :=
  ⟨h.ball, h.neg, h.debris, fun z => by
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using (h.read z).add (hh z)⟩

theorem split (h : Pure E w ⟨s, unit⟩ x φ) :
    Split s E.sh bonus (x - s.liftPos φ) where
  pos := by
    simp only [map_sub, Socket.pos_liftPos]
    intro y
    simpa only [Pi.sub_apply, unit, Mat.one_mv] using h.read y
  neg := by simpa only [map_sub, Socket.neg_liftPos, sub_zero] using h.neg
  debris := by simpa only [map_sub, Socket.debris_liftPos, sub_zero] using h.debris

theorem of_split (h : Ball E w s x)
    (hh : Split s E.sh bonus (x - s.liftPos φ)) (F : ℋ (Mat 3)) :
    Pure E w ⟨s, F⟩ x (fun y => φ (F.mv y)) := by
  refine ⟨h, ?_, ?_, ?_⟩
  · simpa only [map_sub, Socket.neg_liftPos, sub_zero] using hh.neg
  · simpa only [map_sub, Socket.debris_liftPos, sub_zero] using hh.debris
  intro y
  simpa only [Pi.sub_apply, map_sub, Socket.pos_liftPos] using hh.pos (F.mv y)

/-- When the error is small in split coordinates versus lifted TT. -/
theorem via (h : Ball E w e.socket x) (c : ℋ (X 3 → Amp))
    (hh : Split e.socket E.sh bonus (x - e.socket.mount c))
    (hn : K.Pays (bonus + E.sh) (fun z => c z .neg))
    (hp : ∀ y : ℋ (X 3), K.Bd (-bonus) (c (e.frame.mv y) .pos - φ y)) :
    Pure E w e x φ := by
  refine ⟨h, ?_, ?_, ?_⟩
  · simpa only [map_sub, Socket.neg_mount, sub_add_cancel] using hh.neg.add hn
  · simpa only [map_sub, Socket.debris_mount, sub_zero] using hh.debris
  intro y
  simpa only [map_sub, Socket.pos_mount, Pi.sub_apply, sub_add_sub_cancel] using
    (hh.pos (e.frame.mv y)).add (hp y)

theorem sub (h : Pure E w e x φ) (h' : Pure E w e y ψ) :
    Pure E w e (x-y) (φ-ψ) := by
  refine ⟨h.ball.sub h'.ball, ?_, ?_, ?_⟩
  · simpa only [map_sub] using h.neg.sub h'.neg
  · simpa only [map_sub] using h.debris.sub h'.debris
  intro z
  apply ((h.read z).sub (h'.read z)).congr
  evt []
  simp only [map_sub, Pi.sub_apply]
  ring

end Pure

/-! ## Paths, pairs, execution -/

namespace Velocity
omit [Epoch]
variable {n l : ℕ} {m : PlotKind} {z : ℋ (X n)}

theorem zero : Velocity m w (0 : ℋ (X n)) :=
  ⟨Fine.zero, fun _ => Ev.all rfl⟩

theorem arc (h : K.Fine w z) : Velocity .arc w z :=
  ⟨h, fun e => (e rfl).elim⟩

theorem mv (h : Velocity m w z) {F : ℋ (Mat l n)}
    (hf : K.Bd 0 F) : Velocity m w (F.mv z) := by
  refine ⟨hf.mvFine h.fine, fun hm => ?_⟩
  evt [h.stop hm] with hz
  rw [hz, Mat.mv_zero]

end Velocity

omit [Epoch] in
theorem travels_zero {m : PlotKind} {z : ℋ (X 3)}
    {x : ℋ (ℝ → Profile)} (hz : Ev (z = 0)) :
    Travels m z x ↔ K.Plots m x := by
  evrw [hz]
  simp only [Travels, smul_zero, add_zero]

omit [Epoch] in
theorem travels_cap {c : ℝ} {m : PlotKind} {z : ℋ (X 3)}
    (hz : Velocity m w z) (hw : 0 ≤ w)
    {x : ℋ (ℝ → Profile)} (hx : ∀ t : ℋ ℝ, K.PlotDom m t → K.Rapid w c (x t))
    (h : K.Plots m x) :
    Travels m z x := by
  by_cases hm : m = .arc
  · subst m
    exact twists_plain.mp (twists_of_rapid hx h hw hz.fine)
  · exact (travels_zero (hz.stop hm)).mpr h

variable {T : Trail E} {P : Pairing E} {k k' : ℋ ℤ} {a : ℋ ℂ}
variable {R : Performance E A}

theorem Shift.add (h : Shift P k k') (b : ℋ ℤ) :
    Shift P (k+b) (k'+b) := by
  evt [h]; rw [h, add_right_comm]

theorem Shift.sub (h : Shift P k k') (b : ℋ ℤ) :
    Shift P (k-b) (k'-b) := by
  evt [h]; rw [h, add_sub_right_comm]

theorem Flight.mono {z : ℋ (X 3)} {c : ℋ (ℝ → Profile)}
    (h : Flight T w s z c) (hw : w ≤ w') :
    Flight T w' s z c :=
  ⟨fun t ht => (h.ball t ht).mono hw le_rfl, h.travels⟩

theorem Twins.center {z : ℋ ℂ}
    (h : Twins P w ⟨s, unit⟩ k z x y)
    (hk : P.τ.has (Ep.mark k)) :
    K.Negl (x P.point - z • y P.point) :=
  h.touch hk P.point (by simp only [unit, Mat.one_mv, sub_self]; exact Bd.zero)

/-- Unscaled coupling, unit frame, from a plain local comparison. -/
theorem Twins.one (hx : Ball E w s x) (hy : Ball E w s y)
    (c : P.τ.has (Ep.mark k) → ∀ z : ℋ (X 3), K.Bd (-E.d) (z - P.point) →
      K.Negl (x z - y z)) :
    Twins P w ⟨s, unit⟩ k 1 x y :=
  ⟨hx, hy, K.const_bd _, by simpa only [unit, Mat.one_mv, one_smul] using c⟩

theorem Twins.compare {n : ℕ} (h : Twins P w ⟨s, unit⟩ k (1^n) x y)
    (hk : P.τ.has (Ep.mark k)) :
    K.Negl (x P.point - y P.point) := by
  simpa only [one_pow, one_smul] using h.center hk

def GoodLF.pair {f : ℋ LF} (hf : GoodLF E f) (p : ℋ (X 3)) : Pairing E :=
  ⟨f, f, hf, hf, .here, Relay.here_agrees, p⟩

theorem GoodLF.shift {f : ℋ LF} (hf : GoodLF E f)
    (p : ℋ (X 3)) (k : ℋ ℤ) :
    Shift (hf.pair p) k k :=
  Ev.all (add_zero _).symm

theorem Given.seen (h : Given R w s k x) : Seen R w s k x :=
  ⟨h.ball, h.input.head⟩

theorem Delivered.given (h : Delivered R w s k x)
    (hs : Ev (s.cut = false) := by exact Ev.all rfl) :
    Given R w s k x := ⟨h.ball, h.sent.input hs⟩

theorem Delivered.seen (h : Delivered R w s k x)
    (hs : Ev (s.cut = false) := by exact Ev.all rfl) :
    Seen R w s k x := (h.given hs).seen

/-! ## Calibration of masks -/

/-- Ordinary scalar calibration of x against target y. The limits
exist; in norm the actual is no larger than target. Moreover under
the focus condition p we want equal limits. In particular
`Fades True` simply means converging to the same limit. -/
def Fades (p : Prop) (x y : ℋ ℂ) :=
  ∃ a b, Cv x a ∧ Cv y b ∧ ‖a‖ ≤ ‖b‖ ∧ (p → a = b)

/-- Calibration of the central mask μ against multiplier a.
Multiplicative, even after frame pulls; useful e.g. to control operator bounds
of the central smoothing pass, not just calibrate it near zero. -/
def Peak (a : ℋ ℂ) (μ : ℋ Scalar) :=
  ∀ y : ℋ (X 3), Fades (Cv y 0) (μ y) a

structure Cal (a : ℋ ℂ) (μ : ℋ Scalar) : Prop where
  peak : Peak a μ
  rapid : K.Rapid 0 0 μ

omit [Epoch] in
@[ev_congr]
theorem cv_equiv {α : Type*} [TopologicalSpace α]
    {x y : ℋ α} {a : α} (h : Ev (x = y)) :
    Cv x a ↔ Cv y a :=
  ⟨fun hx => hx.congr_ev h, fun hy => hy.congr_ev (h.mono Eq.symm)⟩

derive_ev Fades, Peak, Cal

section
omit [Epoch]
variable {b : ℋ ℂ} {μ ν : ℋ Scalar}

namespace Fades
variable {p q : Prop} {u v : ℋ ℂ} {z : ℂ}

theorem full (ha : Cv a z) (hb : Cv b z) : Fades p a b :=
  ⟨_, _, ha, hb, le_rfl, fun _ => rfl⟩

theorem focus (h : Fades p a b) (hp : p) : ∃ z, Cv a z ∧ Cv b z := by
  obtain ⟨_, _, ca, cb, _, e⟩ := h
  cases e hp
  exact ⟨_, ca, cb⟩

theorem mono (h : Fades p a b) (hp : q → p) : Fades q a b := by
  obtain ⟨_, _, ca, cb, hm, e⟩ := h
  exact ⟨_, _, ca, cb, hm, e ∘ hp⟩

theorem bound (h : Fades p a b) {ε : ℝ} (he : 0 < ε) : Ev (‖a‖ - ‖b‖ ≤ ε) := by
  obtain ⟨_, _, ca, cb, hm, _⟩ := h
  exact (ca.norm.sub cb.norm).eventually (ge_mem_nhds ((sub_nonpos.mpr hm).trans_lt he))

theorem mul (h : Fades p a b) (g : Fades p u v) : Fades p (a*u) (b*v) := by
  obtain ⟨_, _, ca, cb, hab, e⟩ := h
  obtain ⟨_, _, cu, cv, huv, d⟩ := g
  refine ⟨_, _, ca.mul cu, cb.mul cv, ?_, fun hp => by rw [e hp, d hp]⟩
  rw [norm_mul, norm_mul]
  exact mul_le_mul hab huv (norm_nonneg _) (norm_nonneg _)

theorem conj (h : Fades p a b) : Fades p (star a) (star b) := by
  obtain ⟨_, _, ca, cb, hm, e⟩ := h
  exact ⟨_, _, ca.star, cb.star, by simpa, fun hp => by rw [e hp]⟩

theorem change (h : Fades p a b) (g : Cv (u - a) 0) : Fades p u b := by
  obtain ⟨_, _, ca, cb, hm, e⟩ := h
  exact ⟨_, _, by simpa only [zero_add, sub_add_cancel] using g.add ca, cb, hm, e⟩

end Fades

theorem Peak.center {t : ℂ} (h : Peak t μ)
    {y : ℋ (X 3)} (hy : Cv y 0) : Cv (μ y) t := by
  obtain ⟨_, hz, ht⟩ := (h y).focus hy
  cases tendsto_nhds_unique ht cv_const
  exact hz

theorem Peak.mul (h : Peak a μ) (h' : Peak b ν) : Peak (a*b) (μ*ν) :=
  fun y => (h y).mul (h' y)

theorem Peak.conj (h : Peak a μ) : Peak (star a) (star μ) :=
  fun y => (h y).conj

theorem Fixed.peak (h : Fixed a) : Peak a (fun _ => a) := by
  obtain ⟨z, h⟩ := h
  evrw [h]
  exact fun _ => .full cv_const cv_const

theorem Cal.mul (h : Cal a μ) (h' : Cal b ν) : Cal (a*b) (μ*ν) :=
  ⟨h.peak.mul h'.peak, Relay.rapid_times h.rapid h'.rapid⟩

theorem Cal.conj (h : Cal a μ) : Cal (star a) (star μ) :=
  ⟨h.peak.conj, h.rapid.star⟩

theorem Cal.scale (h' : Cal b ν) (h : Fixed a) :
    Cal (a*b) (fun y => a * ν y) :=
  ⟨h.peak.mul h'.peak, h'.rapid.smul_zero h.bd⟩

theorem Peak.change (h : Peak a μ)
    (g : ∀ y : ℋ (X 3), Cv (ν y - μ y) 0) :
    Peak a ν :=
  fun y => (h y).change (g y)

theorem peak_exp (w : X 3 → ℝ) (hc : Continuous w) (hn : ∀ x, 0 ≤ w x)
    (hz : w 0 = 0) : Peak 1 (fun x => Real.exp (-Real.pi * w x)) := by
  intro y
  let g (x : X 3) := Real.exp (-Real.pi * w x)
  have h (x : X 3) : g x ∈ Set.Icc 0 1 :=
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (hn x))⟩
  obtain ⟨r, hr, cr⟩ := exists_cv_mem isCompact_Icc (Ev.all (h y))
  refine ⟨_, 1, cr.ofReal, cv_const, ?_, fun hy => ?_⟩
  · simpa only [Complex.norm_real, norm_one, Real.norm_of_nonneg hr.1] using hr.2
  · have cg : Continuous g := by unfold g; fun_prop
    rw [tendsto_nhds_unique cr (hy.post cg.continuousAt)]
    simp [g, hz]

theorem gauss_peak : Peak 1 Relay.gaussian :=
  peak_exp (fun x => x ⬝ᵥ x) (by unfold dotProduct; fun_prop)
    (fun x => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by simp)

variable {F : ℋ (Mat 3)}

theorem Peak.mv (h : Peak a μ) (hf : Fixed F) :
    Peak a (fun y => μ (F.mv y)) := by
  obtain ⟨F, hf⟩ := hf
  evrw [hf]
  intro y
  refine (h (F.mv y)).mono fun hy => ?_
  have m : Continuous F.mv := by unfold Mat.mv; fun_prop
  simpa only [Mat.mv_zero] using hy.post m.continuousAt

theorem Framed.chart (h : Framed F) : Relay.Chart F := by
  refine ⟨h.fixed.bd, ?_⟩
  obtain ⟨G, g⟩ := h.fixed
  have pos : Frame G := Ev.const_iff.mp (by evt [g, h.positive]; rwa [← g])
  evrw [g]
  exact (K.const_mag (ne_of_gt pos)).lo

theorem Cal.mv (h : Cal a μ) (hf : Framed F) :
    Cal a (fun y => μ (F.mv y)) :=
  ⟨h.peak.mv hf.fixed, hf.chart.rapid le_rfl h.rapid⟩

end

theorem pump_cal {l : ℋ Layout} {p : ℋ Master.Supply}
    (ha : Fixed a)
    (h : Master.Provides l s (fun y => a * Relay.gaussian y) p) :
    Cal a p.goal := by
  refine ⟨?_, Relay.rapid_from_ordinary h.rapid⟩
  have m := ha.peak.mul gauss_peak
  simp only [mul_one] at m
  exact m.change h.approx

/-! ## Pumps in computing jobs -/

namespace Job

/-- Fundamental (positive-tone) pump profile. -/
def fuel [Cur] (j : Job) (a : Addr) (f : LF) (k : ℤ) : Profile :=
  (j.source a).output f k 1

def goal [Cur] (j : Job) (a : Addr) : Scalar := (j.source a).goal

namespace Armed

variable [Ladder] [Shop] {j : ℋ Job} (H : Armed A j)
    {b : ℋ Addr} (hp : Ev (b ∈ j.pumps)) {f : ℋ LF}
include H hp

theorem cal : Cal (j.feed b).amp (j.goal b) :=
  pump_cal (H.fixed_amp (hp.mono fun h => (Finset.mem_filter.mp h).1)) (H.power hp)

theorem low (hf : GoodLF E f) (k : ℋ ℤ) :
    Ball E E.v (j.socket b) (j.fuel b f k) :=
  ((H.power hp).fit E.drive hf.light k).one

theorem ball (hf : GoodLF E f) (k : ℋ ℤ) :
    Ball E E.d (j.socket b) (j.fuel b f k) :=
  (H.low hp hf k).mono E.lag le_rfl

theorem pure (hf : GoodLF E f) (k : ℋ ℤ) (F : ℋ (Mat 3)) :
    Pure E E.d ⟨j.socket b, F⟩ (j.fuel b f k) (fun y => j.goal b (F.mv y)) := by
  refine Pure.of_split (H.ball hp hf k) ?_ _
  have h := ((H.power hp).error E.drive hf.light k).plus
  simp only [Pi.sub_apply, fundamental_one] at h
  exact h.mono_cost (by price)

theorem flight {z : ℋ (X 3)} (hz : Velocity T.kind E.v z) (k : ℋ ℤ) :
    Flight T E.d (j.socket b) z (fun t => j.fuel b (T.f t) k) :=
  ⟨fun t ht => H.ball hp (T.good t ht) k,
    travels_cap hz E.vlo (fun t ht => (H.low hp (T.good t ht) k).rapid)
      ((H.power hp).plots (fun t ht => (T.good t ht).bank) T.plot k 1)⟩

theorem sync (hs : Shift P k k') (hk : P.τ.has (Ep.mark k)) :
    K.Similar (j.fuel b P.f k) (j.fuel b P.g k') := by
  unfold Shift at hs
  evrw [hs]
  exact (H.power hp).sync P.left.bank P.right.bank _
    (Relay.bank_agrees P.left.top P.right.top P.agrees) k hk 1

theorem twins (hs : Shift P k k') (F : ℋ (Mat 3)) :
    Twins P E.d ⟨j.socket b, F⟩ k 1 (j.fuel b P.f k) (j.fuel b P.g k') := by
  refine ⟨H.ball hp P.left _, H.ball hp P.right _, K.const_bd _, fun hk z _ => ?_⟩
  simp only [one_smul]
  exact H.sync hp hs hk z

theorem seen (R : Performance E A) (k : ℋ ℤ) :
    Seen R E.d (j.socket b) k (j.fuel b R.r.lf k) :=
  ⟨H.ball hp R.good k, H.pump_head R.plays hp _⟩

end Armed
end Job

/-! ## Nonzero calibration factors -/

omit [Epoch] in
theorem hue_ne {c : Collision 3} {t : Tx} (h : c.Ok) (ht : t.Ok) :
    hue c t ≠ 0 :=
  mul_ne_zero (ht.coeff_ne _) (h.coeff_cubic _)

omit [Epoch] in
theorem screen_ne {c : Collision 3} {t : Tx} (h : c.Ok) (ht : t.Ok) :
    screenGain c t ≠ 0 := by
  refine mul_ne_zero (hue_ne h ht) (norm_ne_zero_iff.mp ?_)
  rw [Label.norm_screenCoeff]
  exact inv_ne_zero (abs_ne_zero.mpr (dt_ray h.out).ne')

/-! ## Lower linear modulations -/

def wave (v y : X 3) : ℂ :=
  Complex.exp ((v ⬝ᵥ y : ℝ) * Complex.I)

def spin (v : X 3) : Profile → Profile :=
  times (wave v)

section
omit [Epoch]

theorem wave_cancel (v y : X 3) : wave (-v) y * wave v y = 1 := by
  simp [wave, ← Complex.exp_add]

theorem spin_cancel (v : X 3) (x : Profile) : spin (-v) (spin v x) = x := by
  funext y
  simp only [spin, times, smul_smul, wave_cancel, one_smul]

theorem spin_out (v : X 3) (x : Profile) : spin v (spin (-v) x) = x := by
  simpa only [neg_neg] using spin_cancel (-v) x

theorem spin_zero (x : Profile) : spin 0 x = x := by
  funext y; simp [spin, times, wave]

theorem wave_bd (v y : ℋ (X 3)) : K.Bd 0 (wave v y) := by
  intro c hc
  evt []
  rw [wave, Complex.norm_exp_ofReal_mul_I]
  exact Real.one_le_rpow K.one_lt.le hc.le

theorem wave_band {v : ℋ (X 3)} (hv : K.Bd w v) :
    (View.all K (X 3)).Band 0 w 0 (wave v) := by
  refine .of_sym fun u _ => ?_
  simp only [Real.rpow_zero, mul_one]
  refine Gauge.Drift.phase (Gauge.Drift.of_linear (dotCLM (Fin 3) v) (fun i => ?_))
  simp only [one_mul]
  exact ((hv.dot (K.const_bd (axis _ i))).mono (add_zero _).le).dom
end

section
variable {v : ℋ (X 3)}

theorem spin_split {p sh : ℝ} (h : Split s sh p x) :
    Split s sh p (spin v x) := by
  have h (z : ℋ (X 3)) : Split s sh p (wave v z • x) := by
    simpa only [sub_zero] using h.smul (wave_bd v z)
  exact ⟨fun z => (h z).pos z, fun z => (h z).neg z, fun z => (h z).debris z⟩

theorem Ball.wave (h : Ball E w s x) (hv : K.Bd w v) :
    Ball E w s (spin v x) := by
  refine ⟨spin_split h.toSplit, .of_decay fun n => ?_⟩
  exact ((h.rapid.decay n).smul_left (wave_band hv)).mono le_rfl le_rfl (zero_add _).le

theorem Pure.wave {φ : ℋ Scalar} (h : Pure E w e x φ) (hv : K.Bd w v) :
    Pure E w e (spin v x) (fun y => wave v (e.frame.mv y) * φ y) := by
  refine ⟨h.ball.wave hv, ?_, ?_, ?_⟩
  · intro z
    change K.Bd _ (e.socket.neg (Blue.wave v z • x) z)
    simp only [map_smul, Pi.smul_apply]
    exact ((wave_bd v z).smul (h.neg z)).mono (zero_add _).le
  · intro z
    change K.Bd _ (e.socket.debris (Blue.wave v z • x) z)
    simp only [map_smul, Pi.smul_apply]
    exact ((wave_bd v z).smul (h.debris z)).mono (zero_add _).le
  intro y
  change K.Bd _ (e.socket.pos (Blue.wave v (e.frame.mv y) • x) _ - _)
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub]
  exact ((wave_bd v _).mul (h.read y)).mono (zero_add _).le

omit [Epoch] in
theorem spin_negl (v z : ℋ (X 3)) {x y : ℋ (ER.Ten ℂ)}
    (h : K.Negl (x - y)) :
    K.Negl (wave v z • x - wave v z • y) := by
  intro c
  simpa only [zero_add, smul_sub] using (wave_bd v z).smul (h c)

theorem Twins.wave (h : Twins P w e k a x y) (hv : K.Bd w v) :
    Twins P w e k a (spin v x) (spin v y) := by
  refine ⟨h.left.wave hv, h.right.wave hv, h.bd, fun hk z hz => ?_⟩
  apply (spin_negl v z (h.touch hk z hz)).congr
  evt []
  rw [smul_comm _ a]
  rfl

omit [Epoch]
variable {m : PlotKind} {c : ℋ (ℝ → Profile)}

theorem plot_spin (v : ℋ (X 3)) (h : K.Plots m c) :
    K.Plots m (fun t => spin v (c t)) :=
  fun y => (Plot.const (wave_bd v y).modt).smul (h y)

theorem untwist {z : ℋ (X 3)}
    (h : K.Twists z (fun _ => v ⬝ᵥ z) c) :
    Travels .arc z (fun t => spin (-v) (c t)) := by
  intro y
  refine ((Plot.const (wave_bd (-v) y).modt).smul (h y)).congr (fun t _ => ?_)
  evt []
  simp only [smul_smul, spin, times, wave, ← Complex.exp_add, neg_dotProduct,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul]
  rw [mul_comm Complex.I, ← add_mul, mul_neg]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue
