module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Weft.Pattern.Paid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Bearing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Spinning lanterns

Cf. ADS rgeo on bridge and mate pencils.

Here:

* Choose our bulbs (`tube`) as recipes on print and ledger.
  Collect some language for the geometry; clear rounding and chime tests.
* Work out the crucial **depth variation** estimate.
* For a family of lanterns, get geometry and analyticity over
  the whole slab: columns, physical costs, guide readiness,
  analytic width and rendering.

Notations continue from `Bearing`; now also:

* `Inlet` = at a point in the unpadded slab.
* `depth` = input varying scaled radius. `Secant`: work with
  pairs of points along such a variation. `Sounding`: take
  derivative, apply variation estimates of round theory.
* `Helm`: family with ready guides, analyticity, and
  drift bound (under t and φ translations and spectator
  variation). `Post`: at a slab point in such a family.
  Thus e.g. `Post.response`: differentiate Cartesian position
  (`seen`) in spectator and guide label, writing the answer in
  plated coordinates (with scaled radius); and
  `Helm.shape`: the plate geometry.
* `Armada`: uniform assumptions giving readiness and analytic width
  (no drift requirements).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KRing ZoomCalc.ZMove KArith
section

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

open Weft
variable [Grain]

def slit : ℝ := 1e-10

structure Spindle (A : Type) where
  tau : A
  net : Weft.Pattern A

def Keel.blank
    {A : Type} [Field A] [Hall.Scalar A] [Ocean A]
    (k : Keel A) (d : Ledger A) (s : Spindle A) (x : Coord A → Vec4 A) :
    Blank A where
  win := ⟨x, 0, 0, s.tau⟩
  guide := k.guide d
  fringe := k.fringe d
  tau := s.tau
  port := Hall.Scalar.real slit
  ink := 0
  light := fun _ => 1
  shine := 0
  canvas := 0
  hinge := 0
  plus := 0
  minus := 0
  flag := 0
  mark := 0
  haze := 0
  knit := s.net.knit
  fine := s.net.fine
  q _ := Chirp.q 1 1
  p _ := Chirp.p 1 1 (-1/1000)

def Raw.bulb (k : Keel ℝ) (d : Ledger ℝ) (s : Spindle ℝ) : Bulb ℝ :=
  ⟨(k.blank d s (Raw.pos s.tau k d)).flyRaw, Raw.run s.tau k d, k.gain⟩

section
open scoped ZoomCalc.ZRead
variable [Zoom]

def Keel.half (k : Keel K) (d : Ledger K) (s : Spindle K) : Half K :=
  (k.blank d s (k.pos d)).fly

def Keel.bulb (k : Keel K) (d : Ledger K) (s : Spindle K) : Bulb K :=
  ⟨k.half d s, k.run d, k.gain⟩

structure Spindle.Link (s : Spindle K) (r : Hy (Spindle ℝ)) : Prop where
  tau : Reads s.tau r.tau
  net : s.net.Link r.net

section
omit [Grain]

omit [Zoom] in
lemma atTwo {P : Fin 2 → Prop} (a : P 0) (b : P 1) : ∀ i, P i :=
  Fin.forall_fin_two.mpr ⟨a, b⟩

lemma q_read : Reads (Chirp.q 1 1 : Mat2 K) (Chirp.q 1 1) := by
  simp only [Chirp.q, mix, inv_one, Matrix.transpose_one, one_mul, mul_one]
  apply atTwo <;> apply atTwo
  · exact Reads.zero (A := K)
  · exact Reads.zero (A := K)
  · exact Reads.zero (A := K)
  · exact Reads.one (A := K)

lemma p_read : Reads (Chirp.p 1 1 (-1/1000) : Mat2 K) (Chirp.p 1 1 (-1/1000)) := by
  simp only [Chirp.p, mix, inv_one, Matrix.transpose_one, one_mul, mul_one]
  have h : Reads (-1*(-1/1000)/2 : K) (-1*(-1/1000)/2) := by zread <;> karith
  apply atTwo <;> apply atTwo
  · exact Reads.zero (A := K)
  · exact h
  · exact h
  · exact Reads.zero (A := K)

lemma slit_cast : K.real slit = 1e-10 := by
  rw [show slit = (10000000000:ℝ)⁻¹ by unfold slit; norm_num, map_inv₀, map_ofNat]; karith

end

lemma Keel.Link.render [AxK.Theory] {k : Keel K} {s a : Hy ℝ} (w : k.Link s a)
    {d} {r : Hy (Ledger ℝ)} (h : Ledger.Link d r) {t} {l : Hy (Spindle ℝ)} (v : Spindle.Link t l)
    (pos : Models (k.pos d) (Raw.pos l.tau (k.raw s a) r))
    (run : Models (k.run d) (Raw.run l.tau (k.raw s a) r)) :
    Render (k.bulb d t) (Raw.bulb (k.raw s a) r l) where
  bare := {
    hit := .of_forall rfl
    tau := v.tau
    port := Reads.real slit
    window := v.tau
    origin := Reads.zero
    metric := h.nom
    guide_q := w.point d r
    guide_lead := w.lead d r
    guide_j := w.j h
    tile := w.tile h
    base := w.base h
    tilt := w.shade h
    focus := fun _ _ _ _ => Reads.zero
    bias := fun _ _ _ _ => Reads.zero
    pos := pos
    q := fun _ _ _ _ => q_read
    p := fun _ _ _ _ => p_read
    knit := v.net.knit
    fine := v.net.fine }
  run := run

/-- Basic epoch conditions for fitting a spindle to a gear. -/
structure Priced (t : Spindle K) (r : Gear) : Prop where
  tiled : r.tiled = true
  port : r.port = K.real slit
  ask : 0 ≤ ask r
  offset : 0 ≤ r.offset
  tau : 0 < t.tau
  tau_exact : ExactPrice r.pitch t.tau
  paid : t.net.Paid r.stitch (Relay.ask r)

namespace Keel
variable {k : Keel K} {s : Spindle K} {r : Gear} {d : K → Ledger K}

lemma baseFit (k : Keel K) (d : Ledger K) (h : Priced s r) :
    Half.BaseFit r (k.half d s) where
  hit := rfl
  origin := rfl
  window := rfl
  tau_pos := h.tau
  tau := h.tau_exact
  port := h.port.symm
  port_pos := by change 0 < K.real slit; rw [slit_cast]; karith
  port_small := by change K.real slit ≤ _; rw [slit_cast]; karith
  port_low := by
    change Low _ (K.real slit)
    apply Low.mono (ExactPrice.real (show slit ≠ 0 by unfold slit; norm_num)).low
    exact le_min h.ask (div_nonneg h.offset (by norm_num))
  plain := by rw [h.tiled]; simp
  bias _ := Price.zero

theorem Tuned.readyHalf [ArcTheory] [ElemTheory] [AxK.Theory]
    (o : k.Tuned d (bid r)) (h : Priced s r)
    (pos : UniformZ (ask r) (fun z : K × Coord K => k.pos (d z.1) z.2))
    (bright : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {q}, q ∈ k.g.slab 0 →
      ∀ v, BrightShot c₀ r (fun v => k.half (d v) s) v (k.label q)) :
    ReadyHalf k.g k.spin k.e r (fun v => k.half (d v) s) where
  fit _ := k.baseFit _ h
  grid _ := h.paid.grid rfl
  thread := h.paid.thread (fun _ => rfl) (.inl (fun _ => rfl))
  bright := bright

  platform := {
    tau := fun _ _ => Eq.refl s.tau -- explicit to avoid expensive private defeq across halves
    guide_q := (k.launch_lifts d).1
    guide_lead := (k.launch_lifts d).2
    guide_j := o.j.lifts
    tile := o.tile
    base := o.base
    tilt := o.tilt
    focus := ⟨.const _, fun _ => .const _⟩
    bias := ⟨.const _, fun _ => .const _⟩
    pos := pos
    q := ⟨.const _, fun _ => .const _⟩
    p := ⟨.const _, fun _ => .const _⟩
    knit := s.net.uniform_knit
    fine := s.net.uniform_fine }

end Keel

/-! ## Chime -/

/-- Mask shift per oriented longitude. -/
def offset (g : Plate) : ℝ := 9 * (g.pitch - slope g)

namespace Keel
variable (k : Keel K) (d d' : Ledger K) (s : Spindle K)

lemma offset_eq : K.real (offset k.g) = 9 * k.diff := by
  rw [offset, map_mul, map_ofNat, map_sub]; rfl

variable [AxK.Theory] [ArcTheory]

lemma shift_chime (t z : K) (l : Launch K)
    (a : k.angle d' (l + jump k.e t z) = k.angle d l) :
    Chime (k.half d s) (k.half d' s) l (l + jump k.e t z)
      (AxK.shiftT t ∘ AxK.rot z) (AxK.rotM z)
      (k.σ * k.gain * (t/K.sqrt 27 + k.deck * z))
      (K.real (offset k.g) * jump k.e t z 1) := by
  let e := jump k.e t z
  have g : k.gap (l+e) = k.gap l := by
    rw [gap, gap, Pi.add_apply, show e 2 = 0 from rfl, add_zero]
  have r : k.tilt (l+e) = k.tilt l := by rw [tilt, tilt, g]
  obtain ⟨point, lead⟩ := k.shift_launch d d' t z l
  refine ⟨point, lead, ?_, rfl, rfl, ?_, ?_, congrArg (· / k.gain) r, rfl, rfl⟩
  · change k.tilt (l+e) • vec3 1 (_+k.gap (l+e)) (k.angle _ _) = _
    rw [g, a, r]; rfl
  · change k.gain * k.song d' (l+e) - k.gain * k.song d l = _
    rw [song, song, g, a, Pi.add_apply, Pi.add_apply, show e 0 = k.σ * t / K.sqrt 27 from rfl,
      show e 1 = k.σ * z from rfl]
    karith
  · change 9*k.diff*((l 1 + e 1) - k.angle d' _ / beta) -
        9*k.diff*(l 1 - k.angle d _ / beta) = _ * e 1
    rw [offset_eq, a]; karith

lemma rev_chime (l : Launch K)
    (a : k.opp.angle d' l = k.angle d l) :
    Chime (k.half d s) (k.opp.half d' s) l l AxK.rev AxK.revM 0 0 := by
  obtain ⟨point, lead⟩ := k.rev_launch d d' l
  refine ⟨point, lead, ?_, rfl, rfl, sub_eq_zero.mpr ?_, sub_eq_zero.mpr ?_, rfl, rfl, rfl⟩
  · exact congrArg (fun v => k.tilt l • vec3 1 (k.deck + k.gap l) v) a
  · change k.gain * k.opp.song d' l = _
    rw [song, a]; rfl
  · exact congrArg (fun v => 9*k.diff*(l 1 - v / beta)) a

end Keel

/-! ## Rounding -/

section
variable {A : Type} [Field A] [Hall.Scalar A]
open Hall.Scalar (real sqrt)

def period : A := 2 * real Real.pi

def warp : Matrix (Fin 3) (Fin 3) A :=
  Matrix.diagonal (vec3 (sqrt 27 / period) (1 / period) 1)

def thread (g : Plate) (m r : A) : Knitting A where
  mesh := m
  frame := warp
  mask := vec3 0 (r * (real (offset g) * period)) 0

end

section
open scoped ZoomCalc.FPrice
omit [Grain]

lemma period_ne : (period : K) ≠ 0 := by
  change 2 * K.pi ≠ 0
  exact mul_ne_zero (by karith) K.pi_pos.ne'

lemma period_exact : ExactPrice 0 (period : K) := by
  change ExactPrice _ (2 * K.real _)
  fprice [ExactPrice.real Real.pi_ne_zero]

lemma period_read : Reads (period : K) period := (Reads.ofNat 2).mul (.real _)

lemma warp_read : Reads (warp (A := K)) warp := by
  unfold warp
  zread [period_read] <;> exact period_ne

lemma warp_price : Price 0 (warp (A := K)) := by
  have h : Price 0 (vec3 (K.sqrt 27 / period) (1 / period) 1) := by
    intro i; fin_cases i <;> simp <;> fprice [period_exact]
  intro i j
  rw [warp, Matrix.diagonal_apply]
  split
  · exact h.apply i
  · exact Price.zero

lemma warp_low : Low 0 (warp (A := K)).det := by
  rw [warp, Matrix.det_diagonal, Fin.prod_univ_three]
  change Low _ (K.sqrt 27 / period * (1 / period) * 1)
  fprice [period_exact]
  · karith
  · exact period_ne
  · exact period_ne

lemma warp_jump {t z : K} (ht : turned t z) (e : Bool) (i : Fin 3) :
    IntK ((warp *ᵥ jump e t z) i) := by
  have s : IntK (Wing.sign e : K) := by cases e; exact .one; exact IntK.one.neg
  rw [warp, Matrix.mulVec_diagonal]
  fin_cases i
  · change IntK (K.sqrt 27 / period * (Wing.sign e * t / K.sqrt 27))
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ s27.ne', mul_div_assoc]
    exact s.mul ht.1
  · change IntK (1 / period * (Wing.sign e * z))
    rw [div_mul_eq_mul_div, one_mul, mul_div_assoc]
    exact s.mul ht.2
  · change IntK (1 * 0 : K)
    rw [mul_zero]; exact .zero

end

lemma thread_link (g : Plate) {m r : K} {m' r' : Hy ℝ} (hm : Reads m m') (hr : Reads r r') :
    (thread g m r).Link (thread g m' r') :=
  ⟨warp_read, reads_vec3 .zero (hr.mul ((Reads.real _).mul period_read)) .zero, hm⟩

lemma thread_mask (g : Plate) (m r : K) (l : Launch K) :
    (thread g m r).mask ⬝ᵥ (warp *ᵥ l) = r * (K.real (offset g) * l 1) := by
  unfold dotProduct
  rw [Fin.sum_univ_three]
  simp only [warp, Matrix.mulVec_diagonal]
  dsimp [thread]
  kring +merge [period_ne]

/-! ## The choice of bulbs -/

variable [Request] [Design] [Forecast]

def threads {A : Type} [Field A] [Hall.Scalar A] (i : Stick) (l : Leaflet A) : Knitting A :=
  thread i.plate (l.mesh i.cell) (l.ratio i.cell)

namespace Raw

def tau (i : Stick) (p : Print) := p.year.leaflet.tau i.cell
def keel (i : Stick) (p : Print) (e : Bool) : Keel ℝ :=
  ⟨i.plate, e, p.hall.s, gain i.plate (tau i p)⟩

def spindle (i : Stick) (p : Print) : Spindle ℝ :=
  ⟨tau i p, (threads i p.year.leaflet).weft⟩

end Raw

/-- For a plate and with a prescribed value of spin
(usually read off the ticket linked to the print). -/
def keel (i : Stick) (p : Hy Print) (spin : K) (e : Bool) : Keel K :=
  ⟨i.plate, e, spin, tunedGain i.plate (Raw.tau i p)⟩

def spindle (i : Stick) (p : Hy Print) : Spindle K :=
  ⟨K.of (Raw.tau i p), woven (threads i p.year.leaflet)⟩

end

variable [Request] [Design] [Forecast]

@[instance_reducible] def tube : Tube where
  slope i := slope i.plate
  port _ := slit
  raw p d i e := Raw.bulb (Raw.keel i p e) d (Raw.spindle i p)
  fire p d i e := (keel i p (K.of p.hall.s) e).bulb d (spindle i p)

attribute [local instance] tube

variable [Zoom]

/-- Persistent keel with actual spin. -/
def stick (i : Stick) (t : Silo.Ticket) := keel i t.print t.hall.s

structure Date (i : Stick) (t : Silo.Ticket) : Prop where
  spin : Reads t.hall.s t.print.hall.s
  spin_pos : 0 < t.hall.s
  leaflet : t.slip.leaflet.Good t.slip.year
  tau : Reads (t.slip.leaflet.tau i.cell) (Raw.tau i t.print)
  thread : (threads i t.slip.leaflet).Link (threads i t.print.year.leaflet)

theorem date [Block] [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]
    {p : Province} (c : Conditions p.hall)
    (i : Stick) {a : Stagebill} (h : a.OK p) : Date i a.b.toTicket := by
  have l : a.b.slip.leaflet.Good a.b.slip.year := by
    rw [h.edition.slip]
    exact ⟨rfl, mon_pos _, ExactPrice.mon _⟩
  have s : 0 < a.b.hall.s := by rw [h.hall]; exact c.coins.s.pos
  have r := h.edition.date.leaflet
  exact ⟨h.edition.link.s, s, l, r.knob l _ _,
    thread_link _ (r.knob l _ _) (r.ratio l _)⟩

namespace Date
variable {i : Stick} {t : Silo.Ticket} (h : Date i t)
include h

lemma spindle_tau : (spindle i t.print).tau = t.slip.leaflet.tau i.cell := h.tau.of_eq

lemma spindle_link : (spindle i t.print).Link (Raw.spindle i t.print) where
  tau := by rw [h.spindle_tau]; exact h.tau
  net := woven_link h.thread (h.leaflet.knob_pos ..).ne'

lemma laces : Laces (spindle i t.print).net (threads i t.slip.leaflet) :=
  woven_laces h.thread (h.leaflet.knob_pos ..).ne'

lemma tempo' : Tempo i.plate (Raw.tau i t.print) (t.slip.leaflet.tau i.cell) :=
  tempo i.plate h.tau (h.leaflet.knob_pos ..)
    ⟨_, Year.width_pos .., (h.leaflet.knob ..).price⟩

lemma gain_one (e) : 1 ≤ (stick i t e).gain := h.tempo'.one
lemma gain_high (e) : High 0 ((stick i t e).gain - 1) := h.tempo'.high

lemma gain_mem (e) : (stick i t e).gain ∈ Set.Icc 0.5 2 := by
  have : (stick i t e).gain - 1 ≤ 1 := by zprice +sign [h.gain_high e]
  exact ⟨(by karith : (0.5:K) ≤ 1).trans (h.gain_one e), by karith [this]⟩

lemma link (e) :
    (stick i t e).Link t.print.hall.s (gain i.plate (Raw.tau i t.print)) where
  spin := h.spin
  gain := h.tempo'.read
  spin_ne := h.spin_pos.ne'
  gain_ne := (lt_of_lt_of_le zero_lt_one (h.gain_one e)).ne'

lemma priced (r : Toll) (hc : 0 ≤ r.charge) (hf : 0 ≤ r.fee) :
    Priced (spindle i t.print) (r.gear t.slip.year t.slip.leaflet i.cell (K.real slit) true) := by
  let g := r.gear t.slip.year t.slip.leaflet i.cell (K.real slit) true
  have u : 0 ≤ ask g := div_nonneg hc (by positivity)
  refine ⟨rfl, rfl, u, hf, ?_, ?_, ?_⟩
  · rw [h.spindle_tau]; exact h.leaflet.knob_pos ..
  · rw [h.spindle_tau]; exact h.leaflet.knob ..
  · exact h.laces.paid (Year.width_pos ..).le (h.leaflet.knob_pos ..) (h.leaflet.knob ..)
      (warp_price.mono (neg_nonpos.mpr u)) (warp_low.mono u)

lemma bulb_eq (d : K → Ledger K) (e : Bool) (v : K) :
    bulb i ⟨t, d⟩ e v = (stick i t e).bulb (d v) (spindle i t.print) := by
  change (keel i t.print (K.of t.print.hall.s) _).bulb _ _ = _
  rw [h.spin.of_eq]
  rfl

omit h in
def net (i : Stick) (t : Silo.Ticket) : Net where
  knit := (spindle i t.print).net.knit
  fine := (spindle i t.print).net.fine
  shift := K.real (offset i.plate)

lemma fits (d : K → Ledger K) : Net.Fits i ⟨t, d⟩ (net i t) where
  knit _ _ := rfl
  fine _ _ := rfl
  knit_add := Pattern.knit_add _
  fine_add := Pattern.fine_add _
  knit_int {τ z} g e j := by
    let p := (spindle i t.print).net
    have i := h.laces.knit (l := jump e τ z) (k := 0) (by rw [sub_zero]; exact warp_jump g e) j
    have : p.knit 0 = 0 := Matrix.mulVec_zero _
    rw [this, Pi.zero_apply, sub_zero] at i
    exact i
  mask_int {τ z} g e := by
    let p := (spindle i t.print).net
    have : p.fine 0 = 0 := by rw [Pattern.fine, Matrix.mulVec_zero, dotProduct_zero]
    rw [← sub_zero (_ + _), show (0:K) = 0 + p.fine 0 by rw [this, zero_add]]
    apply h.laces.fine (by rw [sub_zero]; exact warp_jump g e)
    rw [sub_zero, sub_zero]
    exact (thread_mask ..).symm

omit h in
lemma angle_eq {d d' : K → Ledger K} {e e' : Bool} {v w : K} {l l' : Launch K}
    (a : yaw i ⟨t, d⟩ e v l = yaw i ⟨t, d'⟩ e' w l') :
    (stick i t e').angle (d' w) l' = (stick i t e).angle (d v) l := by
  by_cases b : i.plate = .eq
  · simp only [yaw, b, ite_true] at a
    simp only [Keel.angle, stick, keel, b, ite_true]
    exact congrArg (fun x => -x/3) a.symm
  · simp only [Keel.angle, stick, keel, b, ite_false]
    rfl

lemma chimes' [ArcTheory] [AxK.Theory] (d d' : K → Ledger K) : Chimes i ⟨t, d⟩ ⟨t, d'⟩ := by
  refine ⟨net i t, h.fits _, h.fits _, fun e v w => ?_⟩
  simp only [h.bulb_eq]
  exact ⟨fun t' z l a => (stick i t e).shift_chime (d v) (d' w) _ t' z l (angle_eq a),
    fun l a => (stick i t e).rev_chime (d v) (d' w) _ l (angle_eq a)⟩

end Date

namespace Date
variable {i : Stick} {b : Brochure} (h : Date i b.toTicket)
include h

theorem bulb (e : Bool) :
    bulb i b e = fun v => (stick i b.toTicket e).bulb (b.ledger v) (spindle i b.print) :=
  funext (h.bulb_eq b.ledger e)

theorem chimes [ArcTheory] [AxK.Theory] {b' : Brochure} (e : b.toTicket = b'.toTicket) :
    Chimes i b b' := by
  change Chimes i ⟨b.toTicket, b.ledger⟩ ⟨b'.toTicket, b'.ledger⟩
  rw [← e]
  exact h.chimes' _ _

theorem pitch (e : Bool) (v j k : K) :
    IntK j → IntK k →
      IntK ((Bridge.bulb i b e v).gain * refrain i (j*(2*K.pi)) (k*(2*K.pi)) / Lantern.tau i b) :=
  h.tempo'.pitch j k

end Date
end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.tube

/-!
# Depth variation on the plate

The variation moving the scaled radius has to be resolved particularly
well for the bridge. We need both:

* in physical inputs, bounded cost (at price zero);
* in plate inputs, the sharp estimate: only the radial output has
  substantial variation, and its derivative is given (to high accuracy)
  by the trial model.

For the velocity at launch, we exploit small mixed radial entries
and small derivatives of those entries in this variation.
Then we are in the situation of small launch variations of the
round estimate.

-/

section

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

open ZoomCalc.Cart (size)
open Set Lake Matrix Filter

variable [Zoom]

lemma holRide [ArcTheory] [ShootAPI] {d : Guide K} {c : ℝ} {w : Geod.Scale} {a : Coord K}
    (r : d.Ready c w a) : HolAt d.ride a := by
  have h : HolAt (fun y => d.ride y - (d.Z a, 0)) a := r.ride_fair.holAt.fst
  simpa only [sub_add_cancel] using h.add (.const (d.Z a, 0))

/-! ## Reading estimates at a derivative -/

section
variable [GenericTheory]
variable {X A : Type} [Add X] [SMul K X] [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A]

lemma ev_close {ι : Type} {l : Filter ι} {f : ι → A} {y : A} (h : LimZ l f y)
    {r : K} (hr : 0 < r) : ∀ᶠ i in l, size (f i - y) < r := by
  obtain ⟨p, b⟩ := exists_low hr.ne'
  filter_upwards [h.high p] with i hi
  zprice +sign [Cart.high_size.mpr hi, hr, b]

variable {f : X → A} {x v : X} {a : A}

lemma derivative_est (d : HasDifZ f x v a) {r : K}
    (h : ∀ᶠ t in puncturedZ 0, size (f (x + t • v) - f x) ≤ |t| * r) :
    size a ≤ r := by
  by_contra! g
  obtain ⟨t, ht, h1, h2⟩ := (eventually_ne_puncturedZ.and
    (h.and (ev_close d.limZ (sub_pos.mpr g)))).exists
  have b : size (t⁻¹ • (f (x + t • v) - f x)) ≤ r := by
    rwa [Cart.size_smul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr ht)]
  rw [BigZ.size_sub_rev] at h2
  exact not_lt_of_ge b ((sub_lt_sub_iff_left _).mp ((BigZ.size_sub_size_le ..).trans_lt h2))

lemma eventually_est (d : HasDifZ f x v a) {r : K} (h : size a < r) :
    ∀ᶠ t in puncturedZ 0, size (f (x + t • v) - f x) ≤ |t| * r := by
  filter_upwards [eventually_ne_puncturedZ, ev_close d.limZ (sub_pos.mpr h)] with t ht h1
  rw [← inv_mul_le_iff₀ (abs_pos.mpr ht), ← abs_inv, ← Cart.size_smul]
  exact le_of_lt ((sub_lt_sub_iff_right _).mp ((BigZ.size_sub_size_le ..).trans_lt h1))

lemma ev_tiny {r : K} (hr : 0 < r) : ∀ᶠ t in puncturedZ 0, 0 < |t| ∧ |t| ≤ r := by
  filter_upwards [eventually_ne_puncturedZ, ev_close (LimZ.punctured (x := 0)) hr] with t ht h
  rw [Cart.size_k, sub_zero] at h
  exact ⟨abs_pos.mpr ht, h.le⟩

end

variable [Request] [Design] [Block] [Grain] [Lake] [GenericTheory]

namespace Keel

/-- Plate-scale input just moving depth. -/
def depth : K4 := Pi.single 2 1

/-- Interior point with a little room. -/
structure Inlet (k : Keel K) (l : Ledger K) (q : K4) : Prop extends k.Wet l q where
  interior : q ∈ k.g.slab 0

omit [GenericTheory] in
lemma Floats.inlet {k : Keel K} {l : Ledger K} (h : k.Floats l) {q}
    (g : q ∈ k.g.slab 0) : k.Inlet l q :=
  ⟨h.wet (by dip [g]), g⟩

namespace Inlet
variable {k : Keel K} {l : Ledger K} {q : K4} (h : k.Inlet l q)
include h

lemma room : ∀ᶠ r in nhdsZ q, r ∈ k.g.slab (-1e-5) := by
  filter_upwards [ev_close (LimZ.id (x := q)) (show (0:K)<1e-6 by dip)] with r hr
  dip [h.interior, hr] with [r 2 - q 2, K.real k.g.start + r 3 - (K.real k.g.start + q 3)]

lemma wet : ∀ᶠ r in nhdsZ q, k.Wet l r := h.room.mono fun _ g => h.toFloats.wet g

lemma depth_wet : ∀ᶠ (t : K) in puncturedZ 0, k.Wet l (q + t • depth) :=
  puncturedZ_le ((limZ_line q depth).tendsto.eventually h.wet)

end Inlet

/-! ## Nearby launches -/

section
omit [GenericTheory]

def Calm (η : K) : Prop := 0 < η ∧ η ≤ tide 646

lemma Calm.factor {η : K} (h : Calm η) :
    0 < η / tide 646 ∧ η / tide 646 ≤ 1 :=
  ⟨div_pos h.1 (by dip), (div_le_one (by dip)).mpr h.2⟩

lemma factorize (η : K) : η / tide 646 * tide 646 = η := div_mul_cancel₀ _ (by dip)

end

lemma Wet.bow_diff {k : Keel K} {l : Ledger K} {q r : K4} {η : K}
    (h : k.Wet l r) (c : Calm η) (d : size (k.pier r-k.pier q) ≤ η) :
    size (k.bow r-k.bow q) ≤ 1000 * η := by
  unfold Keel.bow; rw [← sub_mul]
  have a := polarJac_diff ⟨c.1, c.2.trans (by dip)⟩ (by dip [h.radius]) d
  dip aux c.factor [id a, k.units_diag, factorize η]

/-- Criterion for the launch estimate; two applications will be
depth secants and motion of the lanterns. -/
structure Nearby (k : Keel K) (l : Ledger K) (q : K4) (m : Ledger K) (r : K4) (η : K) : Prop where
  left : k.Wet l q
  right : k.Wet m r
  calm : Calm η
  pier : size (k.pier r-k.pier q) ≤ η
  anchor : size (k.anchor r-k.anchor q) ≤ 1000 * η
  yaw : |k.yaw m r - k.yaw l q| ≤ η
  gram : size (k.gram m r-k.gram l q) ≤ canopy^3 * η

namespace Nearby
variable {k : Keel K} {l m : Ledger K} {q r : K4} {η : K} (j : k.Nearby l q m r η)
include j

lemma bow : size (k.bow r-k.bow q) ≤ 1000 * η := j.right.bow_diff j.calm j.pier

lemma radial :
    |k.spin * r 2 / 10^5 - k.spin * q 2 / 10^5| ≤ η := by
  have h : |3+k.spin * r 2 - (3+k.spin * q 2)| ≤ η :=
    (BigZ.abs_apply_le_size _ 2).trans j.pier
  rw [add_sub_add_left_eq_sub] at h
  rw [← sub_div]
  dip aux j.calm.factor [id h, factorize η]

lemma aim : |k.aim r - k.aim q| ≤ η := by
  rw [Keel.aim, Keel.aim, add_sub_add_left_eq_sub]
  exact j.radial

lemma gap : |k.gap (k.label r).1 - k.gap (k.label q).1| ≤ η := by
  rw [j.right.gap, j.left.gap, add_sub_add_left_eq_sub]
  exact j.radial

lemma ratio : |k.ratio r - k.ratio q| ≤ η * canopy^31 := by
  dip aux j.calm.factor via [Keel.ratio, tilt]
    [j.gap, j.left.gap_mem, j.right.gap_mem, k.diff_band, factorize η]

lemma stem :
    size ((k.cylinder m r).stem - (k.cylinder l q).stem) ≤ η * canopy^32 := by
  rw [j.right.stem, j.left.stem]
  apply four; dsimp [fourLe]
  dip aux j.calm.factor
    [j.aim, j.yaw, j.ratio, j.left.aim, j.right.aim, j.left.pitch, j.left.yaw q, j.right.yaw r,
      j.left.ratio, j.right.ratio, factorize η]

variable [AxK.Theory]

lemma H :
    size ((k.cylinder m r).H - (k.cylinder l q).H) ≤ η * canopy^32 := by
  change size ((k.gram m r)⁻¹ - (k.gram l q)⁻¹) ≤ _
  dip aux j.calm.factor [j.gram, j.left.gram_det, j.right.gram_det, j.left.gram_flat, j.right.gram_flat,
    j.left.floor_size, factorize η]

lemma cylinder :
    size ((k.cylinder m r).p - (k.cylinder l q).p) ≤ η * canopy^33 ∧
    size ((k.cylinder m r).w - (k.cylinder l q).w) ≤ η * canopy^33 := by
  have b : η * canopy^32 ∈ Ioc 0 drop :=
    ⟨mul_pos j.calm.1 (by dip [j.left.spin]), by dip [j.calm.2]⟩
  dip aux j.calm.factor [j.left.neat.near b j.H j.stem, factorize η]

lemma lam : |k.lam m r - k.lam l q| ≤ η * canopy^33 := by
  rw [Keel.lam, Keel.lam, ← mul_sub, abs_mul, k.σ_abs, one_mul]
  exact (BigZ.abs_apply_le_size _ 0).trans j.cylinder.2

variable [ArcTheory]

lemma z :
    size (k.z m r - k.z l q) ≤ η * canopy^34 := by
  rw [BigZ.size_prod]
  simp only [Prod.fst_sub, Prod.snd_sub, Keel.z, Round.rescale, k.seed_p, k.seed_anchor]
  dip aux j.calm.factor [j.lam, j.left.lam, j.right.lam, j.cylinder.1, j.left.neat.bounds.1,
    j.right.neat.bounds.1, j.bow, j.left.bow, j.right.bow, j.left.bow_det, j.right.bow_det,
    j.anchor, factorize η]

end Nearby

/-! ## Smallness of depth derivatives at launch -/

variable [AxK.Theory] [ArcTheory] [Geod.Theory]

/-- Metric error in physical space. -/
def noise (l : Ledger K) (x : K4) := l.nom x - Round.schwarz x

/-- Radial secant between two labels, with the physical noise varying slowly. -/
structure Secant (k : Keel K) (l : Ledger K) (q r : K4) (t : K) : Prop where
  left : k.Wet l q
  right : k.Wet l r
  along : r = q + t • depth
  tiny : 0 < |t| ∧ |t| ≤ tide 900
  quiet : size (noise l (k.anchor r) - noise l (k.anchor q)) ≤ |t| * (k.spin * drop ^ 990)

def ray (k : Keel K) (q : K4) :=
  let u := AxK.unit (q 1) (k.σ*k.lat)
  vec4 0 (u 0) (u 1) (u 2)

namespace Wet
variable {k : Keel K} {l : Ledger K} {q : K4} (h : k.Wet l q)
include h

-- Shared assumptions through calculation.

set_option linter.unusedSectionVars false

lemma start_frame : Round.Frame k.spin l.nom (k.z l q) := by
  have := (h.service.read h.planted (t := 0) (by dip)).frame
  rwa [sail_zero] at this

lemma nom_hol : HolAt l.nom (k.anchor q) :=
  k.z_anchor l q ▸ h.start_frame.hol_g

lemma ref_hol : HolAt Round.schwarz (k.anchor q) := by
  have e : AxK.srad (k.anchor q) ≠ 0 := by dip [h.band]
  obtain ⟨_, a⟩ := exists_low e
  have r := (AxK.hol_srad a).at_disc mem_disc_self
  have v := (AxK.hol_dr a).at_disc mem_disc_self
  unfold Round.schwarz
  refine ((HolAt.const _).add (((HolAt.const _).div (r.sub (.const _)) (by dip [h.band])).smul
    ?_)).sub (((HolAt.const _).sub ((HolAt.const _).div r e)).smul (.const _))
  exact holAt_pi_iff.mpr fun i => holAt_pi_iff.mpr fun j => (v.apply i).mul (v.apply j)

lemma ray : size (k.ray q) ≤ 1 := by
  apply four; dsimp [fourLe, Keel.ray, AxK.unit]; dip

lemma pier_step (t : K) :
    k.pier (q + t • depth) = k.pier q + (t*k.spin) • depth := by
  apply ext4 <;> dsimp [pier, slice, Bridge.physical, depth, Pi.single, Function.update] <;> kring

lemma anchor_step (t : K) :
    k.anchor (q + t • depth) = k.anchor q + t • (k.spin • k.ray q) := by
  rw [anchor, anchor, h.pier_step, AxK.polar_eq, AxK.polar_eq]
  apply ext4 <;>
    dsimp [depth, pier, slice, Bridge.physical, Keel.ray, AxK.unit, Pi.single, Function.update] <;>
    simp only [mul_zero, add_zero] <;> kring +merge

end Wet

lemma Inlet.secant {k : Keel K} {l : Ledger K} {q : K4} (h : k.Inlet l q) :
    ∀ᶠ t in puncturedZ 0, k.Secant l q (q + t • depth) t := by
  have d := (h.nom_hol.hasDifZ (k.spin • k.ray q)).sub (h.ref_hol.hasDifZ _)
  rw [h.nom_hol.difZ_dir_smul, h.ref_hol.difZ_dir_smul, ← smul_sub] at d
  filter_upwards [h.depth_wet, ev_tiny (show 0 < tide 900 by dip),
    eventually_est d (r := k.spin * drop^990) (by dip [h.spin, h.slate.close_diff _ h.ray])]
    with t ht g j
  exact ⟨h.toWet, ht, rfl, g, by rw [h.anchor_step]; exact j⟩

namespace Secant
variable {k : Keel K} {l : Ledger K} {q r : K4} {t : K} (j : k.Secant l q r t)
include j

-- Shared assumptions through calculation.

set_option linter.unusedSectionVars false

lemma factor : 0 < |t| / tide 850 ∧ |t| / tide 850 ≤ 1 :=
  ⟨div_pos j.tiny.1 (by dip), (div_le_one (by dip)).mpr (by dip [j.tiny])⟩

lemma units : |t| = (|t| / tide 850) * tide 850 := (div_mul_cancel₀ _ (by dip)).symm

lemma step : size (r-q) ≤ |t| := by
  rw [j.along, add_sub_cancel_left]
  dip aux j.factor via [depth] [j.units]

lemma pier : size (k.pier r-k.pier q) ≤ |t| * k.spin := by
  rw [j.along, j.left.pier_step, add_sub_cancel_left]
  dip aux j.factor via [depth] [j.units, j.left.wind]

lemma anchor : size (k.anchor r-k.anchor q) ≤ |t| * k.spin := by
  rw [j.along, j.left.anchor_step, add_sub_cancel_left]
  dip aux j.factor [j.units, j.left.wind, j.left.ray]

lemma small : 0 < |t| * k.spin ∧ |t| * k.spin ≤ drop := by
  exact ⟨mul_pos j.tiny.1 j.left.pos, by dip [j.tiny, j.left.spin]⟩

lemma calm : Calm (|t| * k.spin) := ⟨j.small.1, by dip [j.tiny, j.left.spin]⟩

lemma bow : size (k.bow r-k.bow q) ≤ 1000 * (|t| * k.spin) :=
  j.right.bow_diff j.calm j.pier

lemma base : size (k.base r-k.base q) ≤ 100 * (|t| * k.spin) :=
  k.mirror_lip (by dip [j.left.cos0]) j.small (by dip [j.right.radius])
    (by dip [j.left.radius]) ((BigZ.abs_apply_le_size _ 2).trans j.pier)

lemma gram_noise :
    size ((k.gram l r-k.base r) - (k.gram l q-k.base q)) ≤ |t| * (k.spin * drop ^ 989) := by
  rw [j.right.gram_sub_base, j.left.gram_sub_base]
  dip aux j.factor via [noise]
    [j.quiet, j.left.slate.close, j.right.slate.close, j.bow, j.left.bow, j.right.bow,
      j.left.wind, j.units]

lemma stray : size (stray (k.gram l r) - stray (k.gram l q)) ≤ |t| * (k.spin * drop ^ 989) :=
  (stray_diff ..).trans j.gram_noise

lemma gram : size (k.gram l r - k.gram l q) ≤ |t| * (200*k.spin) := by
  rw [show k.gram l r - k.gram l q =
    (k.gram l r-k.base r - (k.gram l q-k.base q)) + (k.base r-k.base q) by abel]
  dip aux j.factor [j.gram_noise, j.base, j.left.wind, j.units]

lemma yaw : |k.yaw l r - k.yaw l q| ≤ tide 700 * |t| :=
  (j.left.steady r q).trans (mul_le_mul_of_nonneg_left j.step (by dip))

lemma nearby : k.Nearby l q l r (|t| * k.spin) := by
  refine ⟨j.left, j.right, j.calm, j.pier, ?_, ?_, ?_⟩ <;>
    dip aux j.factor [j.anchor, j.yaw, j.gram, j.left.wind, j.units]

lemma w2 :
    |(k.cylinder l r).w 2 - (k.cylinder l q).w 2| ≤ |t| * (k.spin * drop ^ 988) := by
  rw [j.left.w2, j.right.w2]
  dip aux j.factor [j.gram, j.left.radial, j.right.radial, j.stray, j.left.stray_bound,
    j.nearby.cylinder.2, j.left.neat.bounds.2, j.nearby.ratio, j.left.ratio, j.yaw,
    j.left.yaw q, j.left.wind, j.units]

lemma V0 :
    |k.V0 l r - k.V0 l q| ≤ |t| * drop ^ 987 := by
  rw [Keel.V0, Keel.V0, j.left.V, j.right.V]
  dip aux j.factor [j.nearby.lam, j.left.lam, j.right.lam, j.w2, j.left.w2_close, j.left.vel,
    j.left.wind, j.units]

lemma vEast_vNorth :
    |k.vEast l r - k.vEast l q| ≤ |t| * (canopy^34 * k.spin) ∧
    |k.vNorth l r - k.vNorth l q| ≤ |t| * (canopy^34 * k.spin) := by
  dip aux j.factor via [vEast, vNorth]
    [j.nearby.cylinder.2, j.left.neat.bounds.2, j.nearby.lam, j.left.lam, j.right.lam,
     j.left.cos0, k.σ_abs, j.left.wind, j.units]

lemma rayPitch :
    |k.rayPitch l r - k.rayPitch l q| ≤ |t| * drop ^ 995 := by
  rw [Keel.rayPitch, Keel.rayPitch, j.left.pitch_eq, j.right.pitch_eq]
  dip aux j.factor via [E, length] [j.vEast_vNorth, j.left.vEast, j.left.vNorth,
    j.left.north0, j.left.east0,
    j.left.cos0, j.left.length, j.right.length, j.left.wind, j.units]

end Secant

/-! ## Using derivatives

All we ask for now is existence of derivatives at launch; in application
we will also need broad analyticity.
-/

variable (k : Keel K) (l : Ledger K) (q : K4)

/-- Derivatives for depth variation. -/
def dz := difZ (k.z l) q depth
def dlam := difZ (k.lam l) q depth
def dV := difZ (Round.V k.spin l.nom) (k.z l q) (k.dz l q)
def dP := difZ (Round.pitch k.spin l.nom) (k.z l q) (k.dz l q)

structure Sounding : Prop extends k.Inlet l q where
  has_z : HasDifZ (k.z l) q depth (k.dz l q)
  has_lam : HasDifZ (k.lam l) q depth (k.dlam l q)

namespace Sounding
variable {k l q} (h : k.Sounding l q)
include h

lemma dz : size (k.dz l q) ≤ canopy^34 * k.spin := by
  apply derivative_est h.has_z
  filter_upwards [h.secant] with t j
  rw [mul_comm (canopy^34), ← mul_assoc]; exact j.nearby.z

lemma dlam : |k.dlam l q| ≤ canopy^33 * k.spin := by
  rw [← Cart.size_k]
  apply derivative_est h.has_lam
  filter_upwards [h.secant] with t j
  rw [Cart.size_k, mul_comm (canopy^33), ← mul_assoc]; exact j.nearby.lam

lemma pitch_hol : HolAt (Round.pitch k.spin l.nom) (k.z l q) := by
  have n := h.start_frame.hol_n.comp (x := k.z l q) (f := Prod.fst) (HolAt.id.fst)
  have f := h.start_frame.hol.2.2.2
  unfold Round.pitch
  simp only [Round.axial, dotProduct, Fin.sum_univ_three]
  exact ((((n.apply 1).neg.mul (f.apply 0)).add ((n.apply 0).mul (f.apply 1))).add
    ((HolAt.const 0).mul (f.apply 2))).neg

lemma dP : |k.dP l q| ≤ drop^995 := by
  rw [← Cart.size_k, Keel.dP]
  apply derivative_est (h.has_z.comp h.pitch_hol)
  filter_upwards [h.secant] with t j
  rw [Cart.size_k]; exact j.rayPitch

lemma dV : |k.dV l q| ≤ drop^987 := by
  rw [← Cart.size_k, Keel.dV]
  apply derivative_est (h.has_z.comp h.start_frame.hol.2.1)
  filter_upwards [h.secant] with t j
  rw [Cart.size_k]; exact j.V0

lemma start_pos : 0 < AxK.srad (k.z l q).1 := by dip [h.start_frame.band]

lemma radial :
    (AxK.dr (k.z l q).1 ⬝ᵥ (k.dz l q).1) / k.spin = 1 := by
  apply (has_R k.spin (f := fun r => (k.z l r).1) (x := q) h.start_pos h.has_z.fst).uniq
  apply ((HasDifZ.id (x := q) (v := depth)).apply 2).congr
  filter_upwards [h.toInlet.wet] with r hr
  rw [k.z_anchor, hr.R]

lemma varies : Round.Varies k.spin l.nom (k.z l q) (k.dz l q) 1 where
  pace := by
    have p : HolAt (Round.pace l.nom) (k.z l q) :=
      (h.start_frame.hol.1.apply 0).div (.const _) s27.ne'
    exact (h.has_z.comp p).uniq ((HasDifZ.const 1).congr
      (h.toInlet.wet.mono fun _ g => g.pace.symm))
  null := by
    have g := h.start_frame
    exact (h.has_z.comp (energy_deriv g.hol_g g.symm g.regular).1).uniq
      ((HasDifZ.const 0).congr (h.toInlet.wet.mono fun _ e => e.null.symm))
  rad := by rw [h.radial, abs_one]
  vel := h.dV.trans (by dip)

end Sounding

/-! ## At fixed normalized time -/

/-- Depth displacement of endpoint at fixed time. -/
def endShift := difZ (endpoint l.nom) (k.z l q, k.time l q) (k.dz l q, 0)
def dR := (AxK.dr (k.hop l q).1 ⬝ᵥ (k.endShift l q).1) / k.spin
def elapsed := Round.var (Round.tau l.nom) (k.z l q) (k.dz l q) (k.time l q)
def err := Round.var (Round.errR k.spin l.nom) (k.z l q) (k.dz l q) (k.time l q)

namespace Sounding
variable {k l q} (h : k.Sounding l q)
include h

lemma response : |k.elapsed l q| ≤ ballast * k.spin ∧ |k.err l q| ≤ drop := by
  obtain ⟨⟨a, _⟩, _, ⟨b, _⟩⟩ :=
    (h.service.respond h.planted h.t h.varies).small (by dip [h.dz, h.spin])
  rw [Cart.size_k, mul_one] at a b
  exact ⟨a, b⟩

lemma ends :
    HasDifZ (fun z => sail l.nom z (k.time l q)) (k.z l q) (k.dz l q) (k.endShift l q) := by
  have d := ((HasDifZ.id (x := k.z l q) (v := k.dz l q)).pair (.const (k.time l q))).comp h.read.wide
  exact d

lemma clock_var : HasDifZ (fun z => Round.tau l.nom z (k.time l q))
    (k.z l q) (k.dz l q) (k.elapsed l q) := by
  unfold elapsed Round.var Round.tau
  have d := (has_T h.ends.fst).sub (has_T (HasDifZ.id (x := k.z l q) (v := k.dz l q)).fst)
  rw [d.difZ]; exact d

variable [ElemTheory]

lemma err :
    k.err l q = k.dR l q -
      (k.dP l q +
       ((1-k.dP l q)*coshK (k.clock l q) +
        (q 2-k.rayPitch l q)*(sinhK (k.clock l q)*k.elapsed l q)) +
       (k.dV l q*sinhK (k.clock l q) +
        k.V0 l q*(coshK (k.clock l q)*k.elapsed l q))) := by
  have a : HasDifZ (fun z => Round.R k.spin (sail l.nom z (k.time l q)).1)
      (k.z l q) (k.dz l q) (k.dR l q) :=
    has_R (f := fun z => (Geod.sail l.nom z (k.time l q)).1)
      k.spin h.endpoint_pos h.ends.fst
  have b := has_R k.spin (f := Prod.fst) h.start_pos
    (HasDifZ.id (x := k.z l q) (v := k.dz l q)).fst
  rw [h.radial] at b
  have p := h.pitch_hol.hasDifZ (k.dz l q)
  have u := h.start_frame.hol.2.1.hasDifZ (k.dz l q)
  have c : |k.clock l q| ≤ 100 := by dip [h.clock_short]
  have d := (a.sub ((p.add ((b.sub p).mul (cosh_dif h.clock_var c))).add
    (u.mul (sinh_dif h.clock_var c)))).difZ
  rw [k.z_anchor, h.R] at d
  exact d

lemma precise : |k.dR l q - coshK (k.lag l q)| ≤ 2 * drop := by
  have e := h.err
  rw [sub_mul, one_mul] at e
  -- Put only the excess over cosh on the right.
  have z : k.dR l q - coshK (k.lag l q) =
      k.err l q + k.dP l q +
      (coshK (k.clock l q) - coshK (k.lag l q) -
       k.dP l q*coshK (k.clock l q) +
       (q 2-k.rayPitch l q)*(sinhK (k.clock l q)*k.elapsed l q)) +
      (k.dV l q*sinhK (k.clock l q) +
       k.V0 l q*(coshK (k.clock l q)*k.elapsed l q)) := by karith [e]
  rw [z]
  dip [h.response, h.dP, h.dV, h.hyper_lag, hyper h.clock_short, h.rad, h.rayPitch, h.V0,
    h.pitch, h.vel, k.σ_abs, h.spin, load]

end Sounding

/-! ## At the plotted point -/

def duration := k.dlam l q * q 3
def dHop := difZ (endpoint l.nom) (k.z l q, k.time l q) (k.dz l q, k.duration l q)

namespace Sounding
variable {k l q} (h : k.Sounding l q)
include h

lemma hop : HasDifZ (k.hop l) q depth (k.dHop l q) := by
  have u := h.has_lam.mul ((HasDifZ.id (x := q)).apply 3)
  rw [show depth 3 = 0 from rfl, mul_zero, add_zero] at u
  have d := (h.has_z.pair u).comp h.read.wide
  exact d

lemma duration : |k.duration l q| ≤ canopy^34 * k.spin := by
  dip via [Keel.duration] [h.dlam, h.step, h.wind]

lemma hop_split :
    k.dHop l q = k.endShift l q + k.duration l q • ham l.nom (k.hop l q) := by
  have a : difZ (endpoint l.nom) (k.z l q, k.time l q) (0, 1) = ham l.nom (k.hop l q) :=
    (((HasDifZ.const (k.z l q)).pair (HasDifZ.id (x := k.time l q) (v := 1))).comp
      h.read.wide).uniq h.swing
  rw [dHop, show (k.dz l q, k.duration l q) = (k.dz l q, 0) + k.duration l q • (0, 1) by simp,
      h.read.wide.difZ_dir_add, h.read.wide.difZ_dir_smul, a]
  rfl

lemma endpoint_bound (v : Data) :
    size (difZ (endpoint l.nom) (k.z l q, k.time l q) v) ≤ ballast * size v := by
  have a : (difZ (Round.record l.nom) (k.z l q, k.time l q) v).1 =
      difZ (endpoint l.nom) (k.z l q, k.time l q) v :=
    (h.halo.hol.difZ_fst v).symm
  rw [← a]
  exact (BigZ.size_fst_le ..).trans (h.halo.diff v)

lemma hop_size : size (k.dHop l q) ≤ canopy^35 * k.spin := by
  apply (h.endpoint_bound _).trans
  dip [h.duration, h.dz, h.wind, load]

end Sounding

variable [ElemTheory]

namespace Wet
variable {k l q} (h : k.Wet l q)
include h

lemma polar_bounds :
    let M := AxK.polarJac (Bridge.physical k.spin (k.plot l q))
    size M ≤ 4 ∧ M.det ≤ -3 ∧ size M⁻¹ ≤ 1e6 := by
  have r := h.frame.band
  rw [← h.polar_plot, AxK.srad_polar h.patch.1] at r
  have a := polar_bound (x := Bridge.physical k.spin (k.plot l q)) (by dip [r])
  intro M
  have d : M.det ≤ -3 := by
    unfold M
    rw [AxK.det_polarJac]
    change -(_ * K.cos (k.plot l q 3)) ≤ _
    rw [h.lat_cos, ← Keel.cosine]
    dip [h.cosine, r]
  exact ⟨a, d, by unfold M at *; dip [a, d]⟩

lemma bodily (v : K4) :
    size (Bridge.bodily k.spin v) ≤ 1e7 * size (k.push l q v) := by
  let M := AxK.polarJac (Bridge.physical k.spin (k.plot l q))
  have b : M.det ≤ -3 ∧ size M⁻¹ ≤ 1e6 := h.polar_bounds.2
  rw [← leftInv (show M.det ≠ 0 by dip [b]) (Bridge.bodily k.spin v)]
  change size (M⁻¹ *ᵥ k.push l q v) ≤ _
  apply (BigZ.size_mulVec_le ..).trans
  rw [Fintype.card_fin, Nat.cast_ofNat, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by dip [b]) (Cart.size_nonneg _)

end Wet

def deepVec : K4 := Pi.single (2 : Fin 4) (coshK (k.lag l q))

namespace Sounding
variable {k l q} (h : k.Sounding l q)
include h

lemma deep_rad {v} (p : k.push l q v = (k.dHop l q).1) :
    v 2 = k.dR l q + k.duration l q * k.VEnd l q := by
  apply mul_left_cancel₀ h.pos.ne'
  rw [← h.push_dr, p, h.hop_split, Prod.fst_add, Prod.smul_fst, dotProduct_add, dotProduct_smul,
    mul_add, dR, VEnd, Round.V, mul_left_comm k.spin (k.duration l q),
    mul_div_cancel₀ _ h.pos.ne', mul_div_cancel₀ _ h.pos.ne']
  rfl

lemma deep_size {v} (p : k.push l q v = (k.dHop l q).1) :
    size (Bridge.bodily k.spin v) ≤ canopy^36 * k.spin := by
  apply (h.bodily _).trans
  rw [p]
  dip [h.hop_size, h.wind]

lemma deep_near {v} (p : k.push l q v = (k.dHop l q).1) :
    size (v - k.deepVec l q) ≤ 3 * drop := by
  have a : |v 2 - coshK (k.lag l q)| ≤ 3 * drop := by
    rw [h.deep_rad p, add_sub_right_comm]
    dip [h.precise, h.duration, h.slope, h.VEnd, k.σ_abs, h.spin]
  apply four
  dsimp [fourLe, deepVec, Pi.single, Function.update]
  simp only [sub_zero]
  have b (i : Fin 4) : |Bridge.bodily k.spin v i| ≤ 3 * drop := by
    dip [h.deep_size p, h.spin]
  exact ⟨b 0, b 1, a, b 3⟩

end Sounding

/-! ## All columns at once

Work in one family of charts indexed by spectator. We have wide
analyticity here; no need to use its quantitative fees to get the
first variations. We'll also use a shift estimate on the plotted
points themselves.
-/

section
omit [Request] [Design] [Block] [Grain] [Lake] [GenericTheory]
  [AxK.Theory] [ArcTheory] [Geod.Theory] [ElemTheory]

lemma label_hol : HolAt k.label q :=
  (show Hol k.label (disc 0 q) from fun _ h _ => enc_arc _ _ h).at_disc mem_disc_self

lemma label_has {X : Type} [Add X] [SMul K X] {f : X → K4}
    {x v : X} {w : K4} (h : HasDifZ f x v w) :
    HasDifZ (fun y => k.label (f y)) x v (k.label w) := by
  refine HasDifZ.pair (hasDifZ_pi_iff.mpr ?_) (h.apply 3)
  intro i; fin_cases i
  · exact ddiv _ (dmul _ (h.apply 0))
  · exact dmul _ (h.apply 1)
  · exact ddiv _ (dmul _ (h.apply 2))

def stepCol : K4 := Pi.single 3 1

lemma label_step : k.label stepCol = (0, 1) := by
  rw [label, enc]
  refine Prod.ext ?_ rfl
  apply vecExt3 <;> dsimp [stepCol, Pi.single, Function.update] <;> kring

end

omit [Request] [Design] [Block] [Grain] [Lake] [GenericTheory] [Geod.Theory] [ElemTheory] in
lemma cart_has (s : K) {X : Type} [Add X] [SMul K X] {f : X → K4}
    {x v : X} {w : K4} (h : HasDifZ f x v w) :
    HasDifZ (fun y => cart s (f y)) x v (Bridge.tangent s (f x) w) := by
  have d : HasDifZ (fun y => physical s (f y)) x v (bodily s w) := by
    apply hasDifZ_pi_iff.mpr
    apply atFour
    · exact h.apply 0
    · exact h.apply 1
    · exact dshift _ (dmul _ (h.apply 2))
    · exact h.apply 3
  rw [Bridge.tangent, ← AxK.difZ_polar]
  exact d.comp ((AxK.hol_polar _).at_disc mem_disc_self)

omit [ElemTheory] in
lemma Wet.path {k : Keel K} {l : Ledger K} {q : K4} (h : k.Wet l q)
    (s : q ∈ k.g.slab (-1e-5)) : k.path l q = (k.hop l q).1 := by
  rw [Keel.path, k.tack_self s]
  exact h.Z

namespace Inlet
variable {k l q} (h : k.Inlet l q)
include h

omit [AxK.Theory] [ArcTheory] [GenericTheory] [Geod.Theory] [ElemTheory] in
lemma extra : q ∈ k.g.slab (-1e-5) := by dip [h.interior]

omit [ElemTheory] in
lemma run : k.run l q = k.plot l q := by rw [Keel.run, h.path h.extra]; rfl

lemma position : k.g.Position k.σ (tide 280) q (k.run l q) :=
  h.run.symm ▸ h.toWet.position

lemma point : (k.guide l).Z (k.label q) = cart k.spin (k.run l q) := by
  rw [h.Z, h.run]; exact h.polar_plot.symm

omit [ElemTheory] in
lemma geared {c : ℝ} {w : Geod.Scale}
    (r : (k.guide l).Ready c w (k.label q)) :
    (k.guide l).heading (k.label q) = k.lam l q • Geod.vel l.nom (k.hop l q) := by
  have d := (holRide r).hasDifZ (0, 1)
  rw [r.ride_time, h.ride] at d
  exact d.fst.difZ.trans (vel_rescale l.nom _ _)

end Inlet

omit [Geod.Theory] [ElemTheory] in
lemma Wet.pace_seed {k : Keel K} {l : Ledger K} {q : K4} (h : k.Wet l q) :
    Round.pace l.nom (k.seed l q) = k.lam l q := by
  have p := h.pace
  rw [h.seed, Round.pace, vel_rescale, Round.T, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    ← Round.T, ← Round.pace, p, mul_one]

omit [ElemTheory] in
lemma Inlet.sound {k : Keel K} {l : Ledger K} {q : K4} (h : k.Inlet l q)
    {c : ℝ} {w : Geod.Scale} (r : (k.guide l).Ready c w (k.label q)) :
    k.Sounding l q := by
  have j : HolAt (k.guide l).j (k.label q).1 := r.wide.holAt.snd.snd
  have x := (k.label_hol q).fst
  have data := x.pair (j.comp (f := fun r => (k.label r).1) x)
  have s : HolAt (k.seed l) q :=
    (r.fire_laws _ mem_disc_self).hol_start.comp
      (f := fun r => ((k.label r).1, (k.guide l).j (k.label r).1)) data
  have y : HolAt (fun r => Round.rescale (k.lam l q)⁻¹ (k.seed l r)) q :=
    s.fst.pair ((HolAt.const _).smul s.snd)

  have g : HolAt (Round.pace l.nom) (Round.rescale (k.lam l q)⁻¹ (k.seed l q)) :=
    (h.start_frame.hol.1.apply 0).div (.const _) s27.ne'
  have b : HolAt (k.lam l) q := by
    apply ((HolAt.const (k.lam l q)).mul
      (g.comp (f := fun r => Round.rescale (k.lam l q)⁻¹ (k.seed l r)) y)).congr
    filter_upwards [h.wet] with r hr
    rw [Round.pace, vel_rescale, Round.T, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
      mul_inv_cancel_left₀ h.lam_ne]
    exact hr.pace_seed
  have a : HolAt (k.z l) q := s.fst.pair ((b.inv h.lam_ne).smul s.snd)
  exact ⟨h, a.hasDifZ _, b.hasDifZ _⟩

section
variable (f : K → Ledger K) (v : K)

def survey (y : K × K4) := k.run (f y.1) y.2
def seen (y : K × Coord K) := (k.guide (f y.1)).Z y.2

/-- Conditions for the chart estimates for a family. -/
structure Helm : Prop where
  floats (v : K) : k.Floats (f v)
  ready (v : K) {q : K4} : q ∈ k.g.slab 0 →
    ∃ c w, (k.guide (f v)).Ready c w (k.label q)
  hol (v : K) {q : K4} : q ∈ k.g.slab 0 → HolAt (k.seen f) (v, k.label q)
  wide : ∃ c, UniformZ c (k.survey f)
  drift {v w t z δ : K} {q : K4} :
    |w-v| ≤ δ → |t| ≤ δ → |z| ≤ δ → δ ≤ 1 → q ∈ k.g.slab 0 →
    size (k.run (f w) (shift t z q) - shift t z (k.run (f v) q)) ≤ δ * tide 640

/-- At a point of the slab. -/
structure Post : Prop extends k.Inlet (f v) q where
  helm : k.Helm f

def change := difZ (k.survey f) (v, q)

end

namespace Post
variable {k q} {f : K → Ledger K} {v : K} (h : k.Post q f v)
include h

-- Shared assumptions through calculation.

set_option linter.unusedSectionVars false

lemma sound : k.Sounding (f v) q := by
  obtain ⟨_, _, r⟩ := h.helm.ready v h.interior
  exact h.toInlet.sound r

lemma here : HolAt (k.seen f) (v, k.label q) := h.helm.hol v h.interior

lemma chart : HolAt (k.survey f) (v, q) := by
  obtain ⟨_, r⟩ := h.helm.wide
  exact (r.hol _).at_disc mem_disc_self

lemma chart_single : HolAt (k.run (f v)) q :=
  h.chart.comp (f := fun q => (v, q)) ((HolAt.const v).pair .id)

lemma chart_dif (u : K4) : difZ (k.run (f v)) q u = k.change q f v (0, u) := by
  have d := ((HasDifZ.const v).pair (HasDifZ.id (x := q) (v := u))).comp h.chart
  exact d.difZ

lemma push_change (w : K) (u : K4) :
    k.push (f v) q (k.change q f v (w, u)) =
    difZ (k.seen f) (v, k.label q) (w, k.label u) := by
  have a := HasDifZ.id (x := (v, q)) (v := (w, u))
  have b := (a.fst.pair (k.label_has a.snd)).comp h.here
  have c := cart_has k.spin (h.chart.hasDifZ (w, u))
  change Bridge.tangent _ (k.plot (f v) q) _ = _
  rw [← h.run]
  apply c.uniq
  apply b.congr
  filter_upwards [(LimZ.id (x := (v, q))).snd.tendsto.eventually h.room] with y hy
  change (k.guide (f y.1)).Z _ = cart _ (k.run (f y.1) _)
  have g := (h.helm.floats y.1).wet hy
  rw [Keel.run, g.path hy, g.Z]
  exact g.polar_plot.symm

lemma seen_single (b : Coord K) :
    difZ (k.seen f) (v, k.label q) (0, b) = difZ (k.guide (f v)).Z (k.label q) b := by
  have d := ((HasDifZ.const v).pair (HasDifZ.id (x := k.label q) (v := b))).comp h.here
  exact d.difZ.symm

lemma step_heading :
    k.push (f v) q (k.change q f v (0, stepCol)) = (k.guide (f v)).heading (k.label q) := by
  rw [h.push_change, h.seen_single, k.label_step]
  rfl

lemma heading : (k.guide (f v)).heading (k.label q) =
    k.lam (f v) q • Geod.vel (f v).nom (k.hop (f v) q) := by
  obtain ⟨_, _, r⟩ := h.helm.ready v h.interior
  exact h.geared r

lemma column : k.IsColumn (f v) q (k.change q f v (0, stepCol)) :=
  h.step_heading.trans h.heading

lemma deep :
    k.push (f v) q (k.change q f v (0, depth)) = (k.dHop (f v) q).1 := by
  have d := cart_has k.spin (h.chart_single.hasDifZ depth)
  rw [h.chart_dif, h.run] at d
  apply d.uniq
  apply h.sound.hop.fst.congr
  filter_upwards [h.room] with r hr
  have g := h.toFloats.wet hr
  rw [Keel.run, g.path hr]
  exact g.polar_plot.symm

lemma drift {w a b : K} (hw : |w| ≤ 100) (ha : |a| ≤ 100) (hb : |b| ≤ 100) :
    size (k.change q f v (w, vec4 a b 0 0) - vec4 a b 0 0) ≤ 100 * tide 640 := by
  apply derivative_est
    ((h.chart.hasDifZ (w, vec4 a b 0 0)).sub (HasDifZ.id (x := (v, q)) (v := (w, vec4 a b 0 0))).snd)
  filter_upwards [ev_tiny (by dip : (0:K)<0.01)] with t ht
  have e : t • vec4 a b 0 0 = vec4 (t*a) (t*b) 0 0 := by
    apply ext4 <;> dsimp <;> kring
  change size (k.run (f (v+t*w)) (q + t • vec4 a b 0 0) - (q + t • vec4 a b 0 0) -
    (k.run (f v) q - q)) ≤ _
  rw [sub_sub_sub_comm, add_sub_cancel_left, ← sub_add_eq_sub_sub, e, ← shift_eq, ← shift_eq,
    ← mul_assoc]
  apply h.helm.drift _ _ _ (by dip [ht]) h.interior
  · rw [add_sub_cancel_left, abs_mul]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

lemma columns (w : K) (u : K4) :
    k.change q f v (w, u) =
    k.change q f v (w, vec4 (u 0) (u 1) 0 0) +
    u 2 • k.change q f v (0, depth) +
    u 3 • k.change q f v (0, stepCol) := by
  simp only [Keel.change, ← h.chart.difZ_dir_smul, ← h.chart.difZ_dir_add]
  congr 1
  apply Prod.ext
  · dsimp; kring
  · apply ext4 <;> dsimp [depth, stepCol, Pi.single, Function.update] <;> kring +merge

end Post

def course (u : K4) :=
  vec4 (u 0 + u 3 * (k.σ*K.sqrt 27))
    (u 1 + u 3 * k.long l q)
    (u 2 * coshK (k.lag l q) + u 3 * k.slope l q (k.mark l q))
    (u 3 * (k.σ * k.climb l q))

namespace Post
variable {k q} {f : K → Ledger K} {v : K} (h : k.Post q f v)
include h

lemma course {w : K} {u : K4} (hw : |w| ≤ 100) (hu : ∀ i, |u i| ≤ 100) :
    size (k.change q f v (w, u) - k.course (f v) q u) ≤ 1000 * drop := by
  rw [h.columns, show k.course (f v) q u = vec4 (u 0) (u 1) 0 0 +
      u 2 • k.deepVec (f v) q + u 3 • k.stepModel (f v) q by
        apply ext4 <;> dsimp [Keel.course, deepVec, stepModel, Pi.single, Function.update] <;>
          kring +merge,
      add_sub_add_comm, add_sub_add_comm, ← smul_sub, ← smul_sub]
  dip [h.drift hw (hu 0) (hu 1), h.sound.deep_near h.deep, h.column_near h.column, hu 2, hu 3]

end Post

def pass (v : K4) := k.rate l q * (k.σ*v 3)

namespace Wet
variable {k q l} (h : k.Wet l q)
include h

lemma pass (u : K4) : k.pass l q (k.course l q u) = u 3 := by
  change k.rate l q * (k.σ * (u 3 * (k.σ * k.climb l q))) = _
  rw [mul_left_comm k.σ, k.σ_twice, mul_left_comm, h.reciprocal, mul_one]

lemma on_course (u v : K4) (g : size (v - k.course l q u) ≤ 1000 * drop) :
    k.g.Rate k.σ (tide 280) (k.plot l q) u v := by
  have e : |k.pass l q v - u 3| ≤ 4000 * drop := by
    rw [← h.pass u, Keel.pass, Keel.pass, ← mul_sub, ← mul_sub]
    dip [g, h.rate, k.σ_abs]
  constructor
  · apply atFour <;> intro hi
    · change |v 0 - k.σ*K.sqrt 27 * k.pass l q v - u 0| ≤ _
      have rr : v 0 - k.σ*K.sqrt 27 * k.pass l q v - u 0 =
          (v 0 - k.course l q u 0) - k.σ*K.sqrt 27 * (k.pass l q v - u 3) := by
        dsimp [Keel.course]
        kring +merge
      rw [rr]
      dip [g, k.σ_abs, id e]
    · contradiction
    · change |(v 2 - (k.slope l q (k.mark l q) * k.rate l q) * (k.σ*v 3)) /
          coshK (k.lag l q) - u 2| ≤ _
      rw [mul_assoc, ← Keel.pass, div_sub' (by dip [h.ch_sh])]
      have rr : v 2 - k.slope l q (k.mark l q) * k.pass l q v - coshK (k.lag l q) * u 2 =
          (v 2 - k.course l q u 2) - k.slope l q (k.mark l q) * (k.pass l q v - u 3) := by
        dsimp [Keel.course]
        kring +merge
      rw [rr]
      dip [g, h.slope, h.ch_sh, id e]
    · exact e.trans (by dip)
  · rw [sub_sub, mul_comm]
    change |v 1 - k.course l q u 1| ≤ _
    dip [g]

end Wet

namespace Helm
open scoped ZoomCalc.ZMove.Side
variable {k} {f : K → Ledger K} (h : k.Helm f)
include h

omit [GenericTheory] [AxK.Theory] [ArcTheory] [Geod.Theory] [ElemTheory] in
lemma post {q : K4} (s : q ∈ k.g.slab 0) (v : K) : k.Post q f v :=
  ⟨(h.floats v).inlet s, h⟩

theorem shape (v : K) :
    k.g.Shape k.σ (tide 280) (k.run (f v)) where
  ready := (h.floats v).ready
  sign := k.sign_cases
  tiny := by dip
  lifts := by
    obtain ⟨_, a⟩ := h.wide
    change LiftsOn (fun q => k.survey f (v, q)) _
    zmove [a.lifts]; zside
  hol s := (h.post s v).chart_single
  pos s := (h.post s v).position
  rate {q u} s hu := by
    have j := h.post s v
    rw [j.chart_dif, j.run]
    exact j.on_course _ _ (j.course (by dip) (fun i => (hu i).trans (by dip)))

end Helm

/-! ## Costs in physical launch coordinates -/

def surface (u : Launch K) :=
  vec4 (k.σ * K.sqrt 27 * u 0) (k.σ * u 1) 0 0

section
variable (f : K → Ledger K) (v : K)

def step := k.change q f v (0, stepCol)
def deep := k.change q f v (0, depth)
def ripple (w : K) (u : Launch K) := k.change q f v (w, k.surface u)

def reply (w : K) (d : Coord K) :=
  k.ripple q f v w d.1 + (K.sqrt 3 * d.1 2 / k.spin) • k.deep q f v + d.2 • k.step q f v

end

namespace Post
variable {k q} {f : K → Ledger K} {v : K} (h : k.Post q f v)
include h

-- fixed assumptions per chart

set_option linter.unusedSectionVars false

lemma response (w : K) (d : Coord K) :
    difZ (k.seen f) (v, k.label q) (w, d) = k.push (f v) q (k.reply q f v w d) := by
  have a := h.push_change w (dec k.spin k.e d)
  rw [label, label, enc_dec h.pos.ne', h.columns] at a
  exact a.symm

lemma reply (d : Coord K) :
    difZ (k.guide (f v)).Z (k.label q) d = k.push (f v) q (k.reply q f v 0 d) := by
  rw [← h.seen_single, h.response]

lemma surface {u : Launch K} (hu : size u ≤ 10) : size (k.surface u) ≤ 100 := by
  apply four; dsimp [fourLe, Keel.surface]; dip [hu, k.σ_abs]

lemma ripple {w : K} {u : Launch K} (hw : |w| ≤ 100) (hu : size u ≤ 10) :
    size (k.ripple q f v w u - k.surface u) ≤ 100 * tide 640 :=
  h.drift hw (by dip [hu, k.σ_abs]) (by dip [hu, k.σ_abs])

lemma step_near :
    size (k.step q f v - k.stepModel (f v) q) ≤ drop^977 := h.column_near h.column

lemma step_size : size (k.step q f v) ≤ 101 := by dip [h.step_near, h.step_bound]

lemma deep_near :
    size (k.deep q f v - k.deepVec (f v) q) ≤ 3*drop := h.sound.deep_near h.deep

lemma reply_size {w : K} {d : Coord K} (hw : |w| ≤ 100) (hd : size d ≤ 10) :
    size (Bridge.bodily k.spin (k.reply q f v w d)) ≤ canopy^37 := by
  have b : size d.1 ≤ 10 := (BigZ.size_fst_le ..).trans hd
  have a : size (Bridge.bodily k.spin (k.deep q f v)) ≤ canopy^36 * k.spin :=
    h.sound.deep_size h.deep
  let R := Bridge.bodily k.spin
  have bod (x : K4) (hx : size x ≤ 200) : size (R x) ≤ 200 := by
    apply four; dsimp [fourLe, R, Bridge.bodily]; dip [hx, h.spin]
  have lin (x y z : K4) (p r : K) :
      R (x+p • y+r • z) = R x + p • R y + r • R z := by
    apply ext4 <;> dsimp [R, Bridge.bodily]
    kring
  change size (R _) ≤ _
  rw [Keel.reply, lin]
  change size (R _) ≤ _ at a
  dip [bod (k.ripple q f v w d.1) (by dip [h.ripple hw b, h.surface b]),
    bod (k.step q f v) (by dip [h.step_size]), id a, hd, b, h.wind]

lemma seen_size {d : K × Coord K} (hd : size d ≤ 1) :
    size (difZ (k.seen f) (v, k.label q) d) ≤ canopy^38 := by
  have a : |d.1| ≤ 100 := by rw [← Cart.size_k]; dip [hd]
  have b : size d.2 ≤ 10 := by dip [hd]
  rw [← Prod.mk.eta (p := d), h.response, push, Bridge.tangent]
  dip [h.reply_size a b, h.polar_bounds]

theorem cost {d : K × Coord K} (hd : Price 0 d) :
    Price 0 (difZ (k.seen f) (v, k.label q) d) := by
  let m := 1 + size d
  have p : 0 < m := add_pos_of_pos_of_nonneg zero_lt_one (Cart.size_nonneg _)
  have a : size (m⁻¹ • d) ≤ 1 := by
    rw [Cart.size_smul, abs_inv, abs_of_pos p, inv_mul_le_iff₀ p, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  rw [← smul_inv_smul₀ p.ne' d, h.here.difZ_dir_smul]
  have b : Price 0 m := Price.one.add (Cart.price_size.mpr hd)
  have c : Price 0 (difZ (k.seen f) (v, k.label q) (m⁻¹ • d)) := by
    have g : Price 0 (canopy^38) := by zprice [canopy_exact]
    exact Cart.price_size.mp (g.of_le (Cart.size_nonneg _) (h.seen_size a))
  simpa only [add_zero] using b.smul c

end Post
end Keel
end

/-!
# Analytic widths for the bridge lanterns

For a family satisfying some broad uniform bounds (`Armada`),
we can shoot and render through the whole plate. Besides the price
of spin used for decoding, the analytic width through the rating of
a guide and its fringe comes essentially for free from the uniform
width of the metric and angle.

-/

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

open Set Lake
open ZoomCalc.Cart (size)

variable [Zoom]

namespace Keel

lemma relax {A B R S : Type} [Sub A] [Prices A] [Arcs A] [Arcs B]
    [Reps A R] [Reps B S] {w w' : ℝ} {f : A → B} (h : UniformZ w f) (e : w ≤ w') :
    UniformZ w' f :=
  ⟨h.lifts, fun x => (h.hol x).mono (fun _ d => High.mono d e)⟩

lemma polarInv_arc [ArcTheory] [ElemTheory] [AxK.Theory]
    {z : K → K} {x : K → K4} (az : Arc z) (ax : Arc x)
    (h : ∀ t ∈ delta, High 0 (z t - z 0))
    (r : ∀ t ∈ delta, Price 0 (ksp (x t)))
    (b : ∀ t ∈ delta, Low 0 (AxK.rot (-z t) (x t) 1)) :
    Arc (fun t => AxK.polarInv (z t) (x t)) := by
  let y t := vec4 0 (x t 1) (x t 2) (x t 3)
  have ay : Arc y := by unfold y; zmove [ax]
  have p t (ht : t ∈ delta) : Price 0 (y t) :=
    price4 Price.zero ((r t ht).apply 0) ((r t ht).apply 1) ((r t ht).apply 2)
  have u : Arc (fun t => AxK.polarInv (z 0) (y t)) :=
    AxK.hol_polarInv (show Low 0 (AxK.rot (-z 0) (y 0) 1) from b 0 zero_mem_delta)
      ay fun _ ht => ay.high_sub p ht zero_mem_delta

  let e t := AxK.rot (-z t) (y t)
  have r := AxK.hol_rot (-z 0) (az.neg.pair ay) (fun t ht => ⟨show High 0 (-z t - -z 0) by
    rw [← neg_sub']; exact (h t ht).neg, trivial⟩)
  have a : Arc e := r
  have pe t (ht : t ∈ delta) : Price 0 (e t) := AxK.price_rot _ (p t ht)
  have π t (ht : t ∈ delta) : Price 0 (e t 2 / e t 1) :=
    (((pe t ht).apply 2).div (show Low 0 (e t 1) from b t ht)).mono (by simp)
  apply atFour
  · exact ax.apply 0
  · have v := az.add (((a.apply 2).div (a.apply 1) (fun t ht => (pe t ht).apply _)
      (b _ zero_mem_delta)).arctan (fun t ht => (π _ ht).sub (π _ zero_mem_delta)))
    exact v
  -- Unpack components first (important for private-import kernel checking).
  · have v : Arc (fun t => AxK.srad (x t)) := u.apply 2
    exact v
  · have v : Arc (fun t => AxK.latitude (x t)) := u.apply 3
    exact v

variable (k : Keel K)

def decode := dec k.spin k.e

lemma label_lifts : Lifts k.label := by unfold label enc; zmove

lemma label_arc {f : K → K4} (h : Arc f) : Arc (fun t => k.label (f t)) :=
  enc_arc _ _ h

lemma label_high (s : Price 0 k.spin) {p : ℝ} {x y : K4} (h : High p (x - y)) :
    High p (k.label x - k.label y) := by
  refine High.pair (show High p ((k.label x).1 - (k.label y).1) from ?_) (h.apply 3)
  apply high_pi_iff.mpr; intro i
  have d j : High p (x j - y j) := h.apply j
  fin_cases i
  · change High _ (k.σ*_ / K.sqrt 27 - k.σ*_ / K.sqrt 27)
    rw [← sub_div, ← mul_sub]; zprice [k.σ_exact, d 0]
  · change High _ (k.σ*_ - k.σ*_)
    rw [← mul_sub]; zprice [k.σ_exact, d 1]
  · change High _ (k.spin*_ / K.sqrt 3 - k.spin*_ / K.sqrt 3)
    rw [← sub_div, ← mul_sub]; zprice [s, d 2]

lemma decode_lifts : Lifts k.decode := by
  unfold decode dec
  zmove

lemma decode_arc {f : K → Coord K} (h : Arc f) : Arc (fun t => k.decode (f t)) :=
  dec_arc _ _ h

lemma decode_high {w p : ℝ} (s : Low w k.spin) (w0 : 0 ≤ w)
    {x y : Coord K} (h : High (p+w) (x - y)) : High p (k.decode x - k.decode y) := by
  apply high_pi_iff.mpr; intro i
  have d j : High (p+w) (x.1 j - y.1 j) := h.fst.apply j
  fin_cases i
  · change High _ (k.σ*K.sqrt 27 * _ - k.σ*K.sqrt 27 * _)
    rw [← mul_sub]; zprice [k.σ_exact, d 0, w0]
  · change High _ (k.σ*_ - k.σ*_)
    rw [← mul_sub]; zprice [k.σ_exact, d 1, w0]
  · change High _ (K.sqrt 3 * _ / k.spin - K.sqrt 3 * _ / k.spin)
    rw [← sub_div, ← mul_sub]; zprice [s, d 2]
  · exact h.snd.mono (le_add_of_nonneg_right w0)

variable [Request] [Design] [Block] [Grain] [Lake]

/-- Broad family assumptions at fee `w`. -/
structure Armada (f : K → Ledger K) (w : ℝ) : Prop extends k.Tuned f w where
  floats (v) : k.Floats (f v)
  low : Low w k.spin
  metric : UniformZ w (fun z : K × K4 => (f z.1).nom z.2)
  pay (v x) : Price (-w) ((f v).nom x)
  symm (v x) : ((f v).nom x).IsSymm

def oar (l : Ledger K) (q : K4) := Round.scale (k.lam l q)

variable {k}

lemma Armada.mono {f : K → Ledger K} {w w' : ℝ} (g : k.Armada f w) (e : w ≤ w') :
    k.Armada f w' where
  nonneg := g.nonneg.trans e
  exact := g.exact
  uniform := relax g.uniform e
  bound := g.bound
  floats := g.floats
  low := g.low.mono e
  metric := relax g.metric e
  pay v x := (g.pay v x).mono (neg_le_neg e)
  symm := g.symm

lemma Floats.spin_price {l : Ledger K} (h : k.Floats l) : Price 0 k.spin := by
  have a : |k.spin| ≤ 1 := by dip [h.spin]
  zprice +sign [a]

lemma Floats.tack {l : Ledger K} (h : k.Floats l) (q) : k.Wet l (k.tack q) := ⟨h, k.tack_mem q⟩

namespace Wet
variable {l : Ledger K} {q : K4} (h : k.Wet l q)
include h

lemma rho_price : Price 0 ((k.label q).1 2) := by
  have a : |(k.label q).1 2| ≤ 1 := by dip [h.rho, reserve_eq]
  zprice +sign [a]

variable [AxK.Theory] [GenericTheory]

lemma lam_exact : ExactPrice 0 (k.lam l q) := by
  zprice +sign [h.lam.2.1, h.lam.2.2]

lemma pays {w : ℝ} (w0 : 0 ≤ w) : (k.oar l q).Pays w := by
  unfold oar Round.scale
  constructor <;> dsimp <;> zprice [h.lam_exact, w0]

lemma margin [ArcTheory] {w : ℝ} (w0 : 0 ≤ w) : (k.socket l q).Margin w where
  pos_b := h.valid.pos_b
  pos_delta := h.valid.pos_delta
  low_det := by rw [(k.port l q).det]; zprice +sign [h.bow_det.1, w0]
  low_b := by rw [(k.port l q).b]; zprice +sign [h.neat.2.2.1, w0]
  low_delta := by rw [(k.port l q).delta]; zprice +sign [h.neat.2.2.2, w0]

variable [ArcTheory] [Geod.Theory] [ElemTheory]

omit [ElemTheory] in
lemma space : Price 0 (ksp (k.hop l q).1) := by
  apply AxK.price_srad_iff.mp
  have a : |AxK.srad (k.hop l q).1| ≤ 4 := by dip [h.frame.band]
  zprice +sign [a]

lemma ahead_low : Low 0 (AxK.rot (-q 1) (k.hop l q).1 1) := by
  zprice +sign [h.ahead]

end Wet

namespace Armada
variable {f : K → Ledger K} {w : ℝ} (g : k.Armada f w)
include g

lemma fair (v x) : FairZ w (v, x) (fun z : K × K4 => (f z.1).nom z.2) :=
  ⟨g.nonneg, g.metric.hol _, fun z _ => g.pay z.1 z.2⟩

lemma hol (v x) : Hol (f v).nom (disc w x) := by
  intro a ha hm
  apply g.metric.hol (v, x) ((Arc.const v).pair ha)
  intro t ht
  exact (show High w (v-v) by rw [sub_self]; exact High.zero).pair (hm ht)

variable [AxK.Theory] [GenericTheory] [ArcTheory] [Geod.Theory] {v : K} {q : K4}

lemma safe (h : k.Wet (f v) q) : Safe w (k.oar (f v) q) (f v).nom (k.seed (f v) q) (q 3) := by
  have le : Low w (1e-5 * k.spin) := by zprice [g.low]
  have s := h.fuel.paid _ w h.lam_ne (h.pays g.nonneg) g.nonneg le fun _ _ => g.hol v _
  rw [← h.seed, time, mul_div_cancel_left₀ _ h.lam_ne] at s
  exact s

variable [ElemTheory]

lemma ready (h : k.Wet (f v) q) :
    (k.guide (f v)).Ready w (k.oar (f v) q) (k.label q) where
  wide := fair_launch (g.probe_fair v h.rho_price)
  margin := h.margin g.nonneg
  safe := g.safe h
  symm _ _ _ _ := g.symm ..

omit [GenericTheory] [Geod.Theory] in
lemma joint (h : k.Wet (f v) q) :
    Guide.Joint w (fun v => k.guide (f v)) v (k.label q) where
  launch := g.probe_fair v h.rho_price
  metric := {
    fair := fun _ _ => g.fair ..
    lifts := fun v' _ =>
      g.metric.lifts.comp ((LiftsOn.const v').pair .id) (fun _ _ => trivial) }

lemma hol_seen (h : k.Wet (f v) q) :
    Hol (k.seen f) (disc (Geod.fee w) (v, k.label q)) := by
  let x := (k.guide (f v)).Z (k.label q)
  intro a ha hm
  have b : Arc (fun t => k.seen f (a t) - x) :=
    (((g.ready h).ride_joint (d := fun v => k.guide (f v)) (v := v) (g.joint h)).hol ha hm).fst.fst
  simpa only [sub_add_cancel] using b.add (.const x)

omit [ElemTheory] in
lemma path (v q) : k.path (f v) q = (k.hop (f v) (k.tack q)).1 :=
  ((g.floats v).tack q).Z

lemma path_target (v q) : k.path (f v) q ∈ AxK.polarTarget (q 1) := by
  rw [g.path]; exact ((g.floats v).tack q).target

omit [AxK.Theory] [GenericTheory] [ArcTheory] [Geod.Theory] [ElemTheory] in
lemma nn : 0 ≤ Geod.fee w := mul_nonneg (by norm_num) g.nonneg

lemma hol_path (x : K × K4) :
    Hol (fun z : K × K4 => k.path (f z.1) z.2) (disc (Geod.fee w) x) := by
  intro a ha hm
  have d (t) (ht : t ∈ delta) : Price 0 ((a t).2 - (a 0).2) := by
    have : Price 0 (a t - a 0) := by
      rw [← sub_sub_sub_cancel_right _ _ x]
      zprice [hm ht, hm zero_mem_delta, g.nn]
    exact this.snd
  have d' := g.hol_seen ((g.floats x.1).tack x.2)
    (ha.fst.pair (k.label_arc (k.tack_arc ha.snd d))) fun t ht =>
      High.pair (High.fst (hm ht))
        (k.label_high (g.floats x.1).spin_price (k.tack_high g.nn (High.snd (hm ht))))
  exact d'

lemma hol_survey (x : K × K4) :
    Hol (k.survey f) (disc (Geod.fee w) x) := by
  intro a ha hm
  have p := polarInv_arc (ha.snd.apply 1) (g.hol_path x ha hm) (fun t ht => by
    have : High 0 (a t - a 0) := by
      rw [← sub_sub_sub_cancel_right _ _ x]
      zprice [hm ht, hm zero_mem_delta, g.nn]
    exact this.snd.apply 1)
    (fun t _ => by dsimp only; rw [g.path]; exact ((g.floats (a t).1).tack (a t).2).space)
    (fun t _ => by dsimp only; rw [g.path]; exact ((g.floats (a t).1).tack (a t).2).ahead_low)
  apply atFour
  · exact p.apply 0
  · exact p.apply 1
  · have d := ((p.apply 2).sub (.const 3)).mul (.const k.spin⁻¹)
    simp only [← div_eq_mul_inv] at d
    exact d
  · exact p.apply 3

lemma hol_pos (x : K × Coord K) :
    Hol (fun z : K × Coord K => k.pos (f z.1) z.2) (disc (Geod.fee w + w) x) := by
  intro a ha hm
  apply g.hol_path (x.1, k.decode x.2) (ha.fst.pair (k.decode_arc ha.snd))
  intro t ht
  have h : High (Geod.fee w + w) (a t - x) := hm ht
  exact High.pair (h.fst.mono (le_add_of_nonneg_right g.nonneg)) (k.decode_high g.low g.nonneg h.snd)

lemma ride_lifts :
    Lifts (fun z : K × K4 => (k.guide (f z.1)).ride (k.label (k.tack z.2))) := by
  obtain ⟨a, ha⟩ := k.label_lifts.comp k.tack_lifts (fun _ _ => trivial)
  obtain ⟨m, hm⟩ := g.metric.lifts
  obtain ⟨j, hj⟩ := g.j.lifts
  obtain ⟨q, hq⟩ := (k.launch_lifts f).1
  obtain ⟨l, hl⟩ := (k.launch_lifts f).2
  let r : Hy (ℝ → Guide ℝ) := fun v =>
    ⟨fun x => m (v, x), fun p => q (v, p), fun p => l (v, p), fun p => j (v, p)⟩
  have fine : Fine w (rep (mon (w+1))) :=
    ⟨_, _, .rep _, .mon _, by linarith only [g.nonneg], by linarith⟩
  refine ⟨fun z => Geod.Raw.ride (rep (mon (w+1))) (r z.1) (a z.2),
    fun z _ t h => (g.ready ((g.floats z.1).tack z.2)).ride_reads
      (d' := r t.1) ?_ fine (ha (mem_univ _) h.snd)⟩
  constructor
  · exact fun x _ _ u => hq (mem_univ (z.1, x)) (h.fst.pair u)
  · exact fun x _ _ u => hl (mem_univ (z.1, x)) (h.fst.pair u)
  · exact fun x _ _ u => hj (mem_univ (z.1, x)) (h.fst.pair u)
  · exact fun _ _ x _ _ u => hm (mem_univ (z.1, x)) (h.fst.pair u)

lemma path_lifts : Lifts (fun z : K × K4 => k.path (f z.1) z.2) :=
  g.ride_lifts.fst

lemma broad : UniformZ (Geod.fee w) (k.survey f) := by
  refine ⟨?_, g.hol_survey⟩
  let psi (z : K × K4) := AxK.polarInv (z.2 1) (k.path (f z.1) z.2)
  have p : Lifts psi := AxK.model_polarInv.lifts.comp
    ((LiftsOn.id.snd.apply 1).pair g.path_lifts) (fun _ _ => g.path_target _ _)
  change Lifts (fun z => vec4 (psi z 0) (psi z 1) ((psi z 2-3)/k.spin) (psi z 3))
  zmove [p]

lemma canvas : UniformZ (Geod.fee w + w) (fun z : K × Coord K => k.pos (f z.1) z.2) :=
  ⟨g.path_lifts.comp (LiftsOn.id.fst.pair (k.decode_lifts.comp LiftsOn.id.snd
    (fun _ _ => trivial))) (fun _ _ => trivial), g.hol_pos⟩

/-- Rendering: here a particular choice of fine scale is used for
simulating the clipped path as part of the bulb. -/
theorem render {s a : Hy ℝ} (b : k.Link s a) {r : Hy (Ledger ℝ)} (h : (f v).Link r)
    {t} {l : Hy (Spindle ℝ)} (t' : Spindle.Link t l) (fine : Fine w l.tau) :
    Render (k.bulb (f v) t) (Raw.bulb (k.raw s a) r l) := by
  have m : Models (k.path (f v)) (Raw.path l.tau (k.raw s a) r) := by
    intro x hx y hy
    refine ((g.ready ((g.floats v).tack x)).ride_reads
      (d' := (k.raw s a).guide r) ?_ fine (enc_reads k.e b.spin (b.tack hx hy))).fst
    exact ⟨(b.point _ _).mono (subset_univ _), (b.lead _ _).mono (subset_univ _),
      (b.j h).mono (subset_univ _), fun _ _ => h.nom.mono (subset_univ _)⟩
  apply b.render h t'
  · exact fun _ _ _ d => m (mem_univ _) (dec_reads k.e b.spin b.spin_ne d)
  · intro x hx y hy
    have d := AxK.model_polarInv (a := (x 1, _)) (g.path_target v x) ((hy.apply 1).pair (m hx hy))
    exact reads_vec4 (d.apply 0) (d.apply 1) (((d.apply 2).sub (.ofNat 3)).div b.spin b.spin_ne)
      (d.apply 3)

end Armada

/-! ## More facts on the bare half -/

omit [Request] [Design] [Block] [Grain] [Lake] in
lemma decode_hol (k : Keel K) (x) : HolAt k.decode x :=
  (show Hol k.decode (disc 0 x) from fun _ h _ => k.decode_arc h).at_disc mem_disc_self

namespace Inlet
variable {l : Ledger K} {q : K4} (h : k.Inlet l q)
include h

lemma pos_eq : k.pos l (k.label q) = (k.guide l).Z (k.label q) := by
  rw [pos, label, dec_enc h.pos.ne', path, k.tack_self h.extra]

lemma here [ArcTheory] [GenericTheory] : k.pos l =ᶠ[nhdsZ (k.label q)] (k.guide l).Z := by
  have a : LimZ (nhdsZ (k.label q)) k.decode q := by
    have a := contAtZ_iff_limZ.mp (k.decode_hol (k.label q)).contAtZ
    rwa [show k.decode (k.label q) = q from dec_enc h.pos.ne' _ _] at a
  filter_upwards [a.tendsto.eventually h.room] with x hx
  unfold decode at hx
  rw [pos, path, k.tack_self hx, enc_dec h.pos.ne']

omit [Request] [Design] [Block] [Lake] h in
lemma at_zero (z : q 3 = 0) : (k.guide l).ride (k.label q) = k.seed l q := by
  change Geod.sail _ (k.seed l q) (q 3) = _
  rw [z, sail_zero]

lemma start_run [AxK.Theory] (z : q 3 = 0) : k.run l q = k.slice q := by
  have p : k.path l q = AxK.polar (k.pier q) := by
    rw [path, k.tack_self h.extra]
    change ((k.guide l).ride (k.label q)).1 = _
    rw [at_zero z, k.seed_anchor]; rfl
  have m : k.pier q ∈ AxK.polarPatch (q 1) := ⟨h.polar, by
    change |q 1 - q 1| < _
    rw [sub_self]; dip [pi_bounds]⟩
  rw [Keel.run, p]
  let y := AxK.polarInv (q 1) (AxK.polar (k.pier q))
  change vec4 (y 0) (y 1) ((y 2 - 3)/k.spin) (y 3) = _
  rw [show y = _ from AxK.polarInv_polar m]
  have : (k.pier q 2 - 3)/k.spin = q 2 := by
    change (3 + k.spin * q 2 - 3)/_ = _
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h.pos.ne']
  rw [this]
  rfl

variable [GenericTheory] [ArcTheory] [Geod.Theory] [AxK.Theory]

lemma opp (e : k.g = .eq) : k.opp.run l (back q) = k.run l q := by
  have b : back q ∈ k.opp.g.slab (-1e-5) := by
    refine ⟨h.extra.1, ?_⟩
    change |K.real k.g.start + -q 3| ≤ _
    have x := h.extra.2
    rw [e, Plate.eq_start, map_zero, zero_add] at x ⊢
    rwa [abs_neg]
  have r : k.opp.seed l (back q) = Round.rescale (-(k.lam l q)) (k.z l q) := by
    rw [k.opp_seed l e h.pos.ne', h.seed]
    simp only [Round.rescale, neg_smul]
  have p : k.opp.path l (back q) = (k.hop l q).1 := by
    rw [path, k.opp.tack_self b]
    change (Geod.sail l.nom (k.opp.seed l (back q)) (-q 3)).1 = _
    rw [r, show -q 3 = k.time l q / -k.lam l q by
      rw [div_neg, time, mul_div_cancel_left₀ _ h.lam_ne],
      h.fuel.scale _ (neg_ne_zero.mpr h.lam_ne)]
    rfl
  rw [Keel.run, p, h.run]; rfl

end Inlet

namespace Wet
variable {l : Ledger K} {q : K4} (h : k.Wet l q)
include h

lemma tune : k.tune l q =
    k.gain * (k.σ*q 0 / K.sqrt 27 + k.deck*(k.σ*q 1) +
      (k.diff + k.spin*q 2 / 10^5)*(k.yaw l q / beta)) := by
  rw [← h.gap]; rfl

lemma tune_lip [GenericTheory] (hg : k.gain ∈ Icc 0.5 2) {r} (b : k.Wet l r) :
    |k.tune l q - k.tune l r| ≤ 10 * size (q-r) := by
  let m := size (q-r)
  by_cases e : q = r
  · rw [e, sub_self, abs_zero, sub_self, Cart.size_zero, mul_zero]
  have mp : 0 < m := BigZ.size_pos.mpr (sub_ne_zero.mpr e)
  have a i : |(q i-r i)/m| ≤ 1 := by
    rw [abs_div, abs_of_pos mp, div_le_one mp]
    exact BigZ.abs_apply_le_size (q-r) i
  have d : |(k.yaw l q - k.yaw l r)/m| ≤ tide 700 := by
    rw [abs_div, abs_of_pos mp, div_le_iff₀ mp]
    exact h.steady _ _
  have u : (k.tune l q - k.tune l r)/m = k.gain *
      (k.σ*((q 0-r 0)/m)/K.sqrt 27 + k.deck*(k.σ*((q 1-r 1)/m))
       + k.spin*((q 2-r 2)/m)/10^5 * (k.yaw l q / beta) +
       k.gap (k.label r).1 * ((k.yaw l q-k.yaw l r)/m/beta)) := by
    rw [h.tune, b.tune, b.gap]
    kring +merge
  have : |(k.tune l q - k.tune l r)/m| ≤ 10 := by
    rw [u]
    dip [a 0, a 1, a 2, d, hg, h.deck, h.spin, b.gap_mem, k.σ_abs, h.yaw q, beta_mem]
  rwa [abs_div, abs_of_pos mp, div_le_iff₀ mp] at this

end Wet
end Keel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern
