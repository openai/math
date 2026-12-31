module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Ribbon
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Sleeve

/-!
# The pulse program

§RO.w and RO.m, at actual finite lattice keys, before taking profiles.
The exact normalized-coordinate identities are helpful: we can then
compare *state to state* with the model on a compactified line, rather
than attempting separate comparisons inside each complicated observation.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

section Template


variable [Scale]

open Route
open scoped Rates

/-- Program data are fixed; centering choices come later.
Vector notation below runs over the four turns in the order stated above. -/
structure Program where
  s : Scene
  l : Lattice
  order : Charge
  flag : 𝓡
  L : 𝓡
  c : 𝓡
  d : 𝓡

namespace Program

section
variable (P : Program)

def g : Grid := ⟨P.l.rail, P.l.rail⟩

/-- Final reduction in units of L (ideal value). -/
def rest := 1 - P.c - P.d

/-- Actual rate on the final turn. -/
def cancel (x) := -(P.rest * P.L + P.order.vort x)

def rate : Fin 4 → AsymptoticVector3 → 𝓡 :=
  ![fun _ => P.L, fun _ => -(P.c * P.L), fun _ => -(P.d * P.L), P.cancel]

def sleeve : Sleeve P.s P.l :=
  ⟨P.g, fun i => ⟨![P.flag, i.1, i.2, i.1], P.rate, i.1⟩⟩

def slope := P.l.b P.flag

def shifted := P.s.shift P.slope

def start (x) := (P.s.root P.l x).turn P.flag P.L

def first (i : Cell) (x) := (P.start x).child.turn i.1 (-(P.c * P.L))

def second (i : Cell) (x) := (P.first i x).child.turn i.2 (-(P.d * P.L))

def third (i : Cell) (x) := (P.second i x).child.turn i.1 (P.cancel x)

def tip (i : Cell) (x) := (P.third i x).port

/-- Ideal first-secant pitch: listen the note back to the root;
skip third since it does not change this note (`listen_note`). -/
def ideal (i : Cell) (x) :=
  (P.start x).listen ((P.first i x).listen ((P.second i x).listen (P.tip i x).note))

def skew (i : Cell) (x t) := ((P.tip i x).box t).shape.η

/-- Very coarse through price. -/
def price := ‖P.L‖ ^ 1000000000

def Quiet := P.c = 0 ∧ P.d = 0

private theorem step {r : Route} {l : Lattice} (z : Turn r l) {next : Path → Path}
    {q} (he : next z.child.F = q) :
    thenProbe l z.stem.basis r.launch z.j z.w next z.stem.F = z.pass q :=
  congrArg z.pass he

/-- These turns implement the score definition (defeq; peel one at a time). -/
theorem panel (i : Cell) (x) :
    P.sleeve.panel i x =
      (P.start x).haul ((P.first i x).haul ((P.second i x).haul
        ((P.third i x).haul (P.tip i x).panel))) := by
  unfold Sleeve.panel Turn.haul
  refine congrArg (Panel.mk _) (funext fun c => ?_)
  dsimp only [Sleeve.raw, Scene.sound, Atom.response]
  apply step (P.start x)
  apply step (P.first i x)
  apply step (P.second i x)
  apply step (P.third i x)
  rfl

end

variable {P : Program}

private theorem mute {r : Route} {l : Lattice} {z : Turn r l}
    (h : z.w = 0) (f) : z.listen f = f := by
  funext t
  rw [Turn.listen, h, zero_mul, zero_mul, zero_smul, add_zero]

theorem Quiet.ideal (h : P.Quiet) (i : Cell) (x) :
    P.ideal i x = (P.start x).listen (P.tip i x).note := by
  rw [Program.ideal, mute (z := P.first i x), mute (z := P.second i x)]
  · change -(_ * _) = 0
    rw [h.2, zero_mul, neg_zero]
  · change -(_ * _) = 0
    rw [h.1, zero_mul, neg_zero]

variable [p : Params]

structure Good (P : Program) : Prop where
  scene : P.s.Good
  lattice : P.l.Good
  order : P.order.Good P.s
  flag : P.l.Flag P.flag
  pos : 0 < P.L
  low : cost 317 ≤ ‖P.L‖
  high : ‖P.L‖ ≤ cost 320
  c : ‖P.c‖ ≤ 1
  d : ‖P.d‖ ≤ 1

namespace Good

variable [Separated p] (h : P.Good)
include h

omit [Separated p] in
theorem key : P.flag ∈ P.l.keys := h.lattice.key h.flag

theorem slope : ‖P.slope‖ ≤ 1 := h.lattice.b h.key

theorem shifted : P.shifted.Good := h.scene.shift h.slope

theorem grid : P.g.Good := by
  refine ⟨h.lattice.rail, h.lattice.rail, ?_⟩
  simp only [g, Grid.size]
  trop [h.lattice.count]

theorem price : P.price ≤ cost 320.05 := by
  unfold Program.price
  trop [h.high]

theorem rate (j) :
    MovingDomain.LineExtensionBound (P.s.run.land (ball 404.5)) (P.rate j) ‖P.L‖ := by
  fin_cases j
  · exact LineExtensionBound.const _ P.L
  · exact (LineExtensionBound.const _ (-(P.c * P.L))).mono (by trop [h.c])
  · exact (LineExtensionBound.const _ (-(P.d * P.L))).mono (by trop [h.d])
  · exact ((LineExtensionBound.const _ (P.rest * P.L)).add h.order.vort).neg.mono
      (by unfold Program.rest; trop [h.c, h.d, h.low])

section
variable {x : AsymptoticVector3} {i : Cell} (hx : x ∈ P.s.run.Ω) (hi : i ∈ P.g.keys)
include hx

theorem start :
    (P.start x).Good ‖P.L‖ :=
  ((h.scene.root h.lattice hx).mono (by trop [h.low])).turn h.key le_rfl

include hi

theorem first :
    (P.first i x).Good (‖P.L‖ ^ 54) :=
  (h.start hx).child.turn hi.1 (((h.rate 1).bound hx).trans (by trop [h.low]))

theorem second :
    (P.second i x).Good ((‖P.L‖ ^ 54) ^ 54) :=
  (h.first hx hi).child.turn hi.2 (((h.rate 2).bound hx).trans (by trop [h.low]))

theorem third :
    (P.third i x).Good (((‖P.L‖ ^ 54) ^ 54) ^ 54) :=
  (h.second hx hi).child.turn hi.1 (((h.rate 3).bound hx).trans (by trop [h.low]))

theorem tip :
    (P.tip i x).Good ((((‖P.L‖ ^ 54) ^ 54) ^ 54) ^ 54) :=
  (h.third hx hi).port_valid

/-- Single-label estimates through all four turns. -/
theorem reads :
    Reads (P.s.root P.l x) (P.sleeve.panel i x) P.price (P.skew i x) (P.ideal i x) := by
  rw [P.panel]
  exact ((h.start hx).haul_reads ((h.first hx hi).haul_reads
    ((h.second hx hi).haul_reads (h.third hx hi).tail_reads))).mono h.scene.run
      (by unfold Program.price; trop [h.low])

end

/-- Mirror construction on space-time filings; spend one narrowing per turn
on the way down plus one for the probe; then `haul` is free. -/
theorem file {δ} (hw : P.s.Wide δ) {i : Cell} (hi : i ∈ P.g.keys) :
    PanelFiles P.s.run δ 5 (P.sleeve.panel i) := by
  have a : TurnFiles δ 0 P.start ‖P.L‖ :=
    (hw.root_files h.lattice (by trop [h.low])).turn h.key (LineExtensionBound.const _ _)
  have ka : ‖P.L‖ ≤ cost 330 := by trop [h.high]
  have b : TurnFiles δ 1 (P.first i) (‖P.L‖ ^ 54) :=
    (a.child ka (by decide)).turn hi.1 ((h.rate 1).mono (by trop [h.low]))
  have kb : ‖P.L‖ ^ 54 ≤ cost 330 := by trop [h.high]
  have c : TurnFiles δ 2 (P.second i) ((‖P.L‖ ^ 54) ^ 54) :=
    (b.child kb (by decide)).turn hi.2 ((h.rate 2).mono (by trop [h.low]))
  have kc : (‖P.L‖ ^ 54) ^ 54 ≤ cost 330 := by trop [h.high]
  have d : TurnFiles δ 3 (P.third i) (((‖P.L‖ ^ 54) ^ 54) ^ 54) :=
    (c.child kc (by decide)).turn hi.1 ((h.rate 3).mono (by trop [h.low]))
  have kd : ((‖P.L‖ ^ 54) ^ 54) ^ 54 ≤ cost 330 := by trop [h.high]
  have e : PortFiles δ 4 (P.tip i) _ := d.tail kd (by decide)
  rw [funext (P.panel i)]
  exact a.haul ka (by decide) (b.haul kb (by decide) (c.haul kc (by decide)
    (d.haul kd (by decide) (e.panel (by trop [h.high]) (by decide)))))

theorem ink {b} (hb : TiltCode b) :
    AtomArray P.g.keys P.s.run.Ω P.l (P.sleeve.atom b) where
  atoms i hi := by
    refine ⟨?_, hi.1, hb⟩
    intro j
    fin_cases j
    · exact h.key
    · exact hi.1
    · exact hi.2
    · exact hi.1
  probe := NearlyInternalOn.id.fst
  tilt := NearlyInternalOn.const _
  key j := by
    fin_cases j
    · exact NearlyInternalOn.const P.flag
    · exact NearlyInternalOn.id.fst
    · exact NearlyInternalOn.id.snd
    · exact NearlyInternalOn.id.fst
  rate j := (h.rate j).ni.liftRight

theorem sleeve {A} (ha : P.price ≤ A) : P.sleeve.Good P.order A where
  scene := h.scene
  lattice := h.lattice
  grid := h.grid
  price := le_trans (by unfold Program.price; trop []) ha
  ink := h.ink
  rate _ j := (h.rate j).mono (by trop [h.high])
  clear {i x} _ _ := by
    rw [Fin.sum_univ_four]
    change P.order.vort x + (P.L + -(P.c * P.L) + -(P.d * P.L) + P.cancel x) = 0
    unfold Program.cancel Program.rest
    ring
  safe hi hx := (h.reads hx hi).safe.mono ha
  file hw hi := h.file hw hi

end Good
end Program

section

variable {s : Scene} {l : Lattice} (d : Sleeve s l) (i : Cell) (x : AsymptoticVector3) (t : 𝓡)

private theorem level_quad (v : 𝓡) :
    level s (d.quad i) (t, x) - (v / (s.frame x t).D) ^ 2 =
      (s.frame x t).D⁻¹ ^ 2 * ((s.root l x).top (d.panel i x).quad t - v ^ 2) := by
  rw [level, axial, show (s.frame x t).hat.d = (s.frame x t).D⁻¹ • (s.frame x t).d from rfl,
    smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show (s.frame x t).d ⬝ᵥ d.quad i (t, x) *ᵥ (s.frame x t).d =
      (s.root l x).top (d.panel i x).quad t from rfl]
  ring

private theorem column_lin (v : AsymptoticVector3) :
    column s (d.lin i) (t, x) - (s.frame x t).D⁻¹ • v =
      (s.frame x t).D⁻¹ • ((s.root l x).pitch (d.panel i x).lin t - v) := by
  rw [column, show (s.frame x t).hat.d = (s.frame x t).D⁻¹ • (s.frame x t).d from rfl,
    mulVec_smul, ← smul_sub]
  rfl

end

namespace Program

theorem start_D (P : Program) (x t) :
    ((P.start x).box t).D = (P.s.frame x t).D :=
  congrArg clen ((P.start x).d t)

variable [p : Params] [Separated p] {P : Program} (h : P.Good)
  {x : AsymptoticVector3} (hx : x ∈ P.s.run.Ω) {i : Cell} (hi : i ∈ P.g.keys)
include h hx hi

omit hx in
theorem Good.angle (x) :
    ‖(P.sleeve.panel i x).ρ‖ = (cost 365)⁻¹ :=
  h.lattice.angle hi.1

/-- Leading axial square tracks actual response. -/
theorem Good.level_quad {t} (ht : t ∈ P.s.run.U) :
    ‖level P.s (P.sleeve.quad i) (t, x) -
      (P.skew i x t / ((P.start x).box t).D) ^ 2‖ ≤ (cost 364)⁻¹ := by
  rw [start_D, Pulse.level_quad]
  have a := at_depth (r := P.s.run) ht
  have k := h.scene.poise hx a a
  trop [fee_left k.iD, k.depth, (h.reads hx hi).ax a, h.angle hi x,
    h.price, (h.reads hx hi).safe.quad.price]

theorem Good.column_lin {t} (ht : t ∈ P.s.run.U) :
    ‖column P.s (P.sleeve.lin i) (t, x) -
      ((P.start x).box t).D⁻¹ • P.ideal i x t‖ ≤ (cost 364)⁻¹ := by
  rw [start_D, Pulse.column_lin]
  have a := at_depth (r := P.s.run) ht
  have k := h.scene.poise hx a a
  trop [fee_left k.iD, k.depth, (h.reads hx hi).mix.err a, h.angle hi x,
    h.price, (h.reads hx hi).safe.lin.price]

end Program

end Template

section Ribbon

/-!
## Physical columns read from a ribbon

Here we normalize actual turn updates to the same kick recurrence
as in the compact ideal profile. The change of clock is exact.
We work in a convenient **slightly shifted** pair of columns:
Y along the fixed probe tangent, H along the original y-column
(rescaled). This both simplifies the estimates at very early
depths and absorbs the reciprocal shift in the axial response formula.

-/

variable [Scale]

open Route
open scoped Rates

/-- Coordinates on the instantaneous orthonormal plane. -/
def send (m : GramTriple) (x : Pt) := x.1 • m.hat.x + x.2 • m.hat.y

theorem send_dot {m : GramTriple} (h : m.Valid) (x y : Pt) :
    send m x ⬝ᵥ send m y = inner2 x y := by
  simp [send, inner2, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct,
    h.hat_xy, h.hat_yx, h.hat_xx, h.hat_yy]
  ring

/-- Parameters for the normalization to ribbon coordinates. -/
structure Focus (r : Route) (l : Lattice) where
  start : Turn r l
  /-- Chosen fixed tangent (probe tangent). -/
  j : 𝓡
  /-- Shape ratio at center. -/
  r₀ : 𝓡
  /-- Compactifying factor. -/
  h : 𝓡 → 𝓡

variable {r : Route} {l : Lattice}

namespace Focus

section
variable (o : Focus r l)

/-- Signed tangent shift (~1/L). -/
def b := l.b o.j - l.b o.start.j

def factor (t) := (o.start.box t).q / o.h t

/-- Return from ribbon coordinates to physical plane. -/
def stamp (t) (x : Pt) := o.factor t • send (o.start.box t) x

def beat : Beat :=
  ⟨r.launch, fun t => (o.start.w * (o.start.box t).shape.Q / o.r₀) * (o.h t) ^ 2⟩

def skew (t) := (o.start.box t).shape.η + o.start.w * o.start.clock t

def ratio (t) := (o.start.box t).shape.r

/-- State after incident shear, before the three kicks. -/
def seed : Ribbon :=
  fun t =>
    ((-o.b * o.h t * o.skew t, -o.b * o.h t * o.ratio t),
     (o.h t * (o.skew t + o.b⁻¹) / o.r₀, o.h t * o.ratio t / o.r₀))

/-- Slope parameter for tangent k. -/
def angle (k) := (l.b o.j - l.b k) / (o.b ^ 2 * o.r₀)

/-- Projected column for the fixed tangent. -/
def axis (z : Stem r l) (t) :=
  (z.frame t).X + l.b o.j • (z.frame t).Y

/-- Y along fixed tangent, H along y (minus b times). -/
structure Fits (z : Stem r l) (w : Ribbon) : Prop where
  Y {t} : t ∈ r.U → o.axis z t = (o.b * o.r₀) • o.stamp t (w t).2
  H {t} : t ∈ r.U → (-o.b) • (z.frame t).Y = o.stamp t (w t).1

theorem stamp_eq (t) (x) :
    o.stamp t x =
      (o.factor t * x.1) • (o.start.box t).hat.x +
      (o.factor t * x.2) • (o.start.box t).hat.y := by
  simp only [stamp, send, smul_add, smul_smul]

theorem stamp_add_smul (t) (x y : Pt) (a : 𝓡) :
    o.stamp t (x + a • y) = o.stamp t x + a • o.stamp t y := by
  simp only [stamp_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  module

theorem angle_self : o.angle o.j = 0 := by simp [angle]

theorem axis_eq (z : Port r l) (t) :
    o.axis z.stem t =
      (z.box t).X + (l.b o.j - l.b z.j) • (z.stem.frame t).Y := by
  rw [axis, z.box_eq, leanBy_X, sub_smul]; abel

end

structure OK (o : Focus r l) : Prop where
  valid {t} : t ∈ r.U → (o.start.box t).Valid
  b : o.b ≠ 0
  r₀ : o.r₀ ≠ 0
  h {t} : t ∈ r.U → o.h t ≠ 0

variable {o : Focus r l}

namespace OK

variable (h : o.OK)
include h

theorem angle (k) :
    l.b o.j - l.b k = o.angle k * (o.b ^ 2 * o.r₀) := by
  rw [Focus.angle, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ h.b) h.r₀)]

theorem factor {t} (ht : t ∈ r.U) :
    o.factor t ≠ 0 :=
  div_ne_zero (h.valid ht).q_pos.ne' (h.h ht)

theorem stamp_dot {t} (ht : t ∈ r.U) (x y) :
    o.stamp t x ⬝ᵥ o.stamp t y = o.factor t ^ 2 * inner2 x y := by
  rw [stamp, stamp, smul_dotProduct, dotProduct_smul, send_dot (h.valid ht)]
  simp only [smul_eq_mul]
  ring

/-- Test the fit at any tangent k: its column then corresponds
to Y+aH. Conversely this relation recovers Y from H. -/
theorem axis_test (z : Port r l) (t) (x : Duo)
    (hx : (-o.b) • (z.stem.frame t).Y = o.stamp t x.1) :
    o.axis z.stem t = (o.b * o.r₀) • o.stamp t x.2 ↔
      (z.box t).X = (o.b * o.r₀) • o.stamp t (tangent (o.angle z.j) x) := by
  rw [tangent, stamp_add_smul, ← hx, o.axis_eq, h.angle]
  rw [← eq_sub_iff_add_eq]
  apply eq_iff_iff.mp
  congr 1
  module

section
variable {z : Port r l} {w : Ribbon} (hw : o.Fits z.stem w)
  {t : 𝓡} (ht : t ∈ r.U)
include hw ht

theorem box_X :
    (z.box t).X = (o.b * o.r₀) • o.stamp t (tangent (o.angle z.j) (w t)) :=
  (h.axis_test z t (w t) (hw.H ht)).mp (hw.Y ht)

theorem box_xx :
    (z.box t).xx = ((o.b * o.r₀) * o.factor t) ^ 2 * sqr (tangent (o.angle z.j) (w t)) := by
  rw [GramTriple.xx, h.box_X hw ht, smul_dotProduct, dotProduct_smul, h.stamp_dot ht, sqr]
  simp only [smul_eq_mul]; ring

theorem box_Q :
    (z.box t).shape.Q =
      (((o.b * o.r₀) * o.factor t) ^ 2 * sqr (tangent (o.angle z.j) (w t)))⁻¹ := by
  rw [← h.box_xx hw ht]
  rfl

/-- Exact changed integrand for a turn's clock. -/
theorem speed :
    o.beat.j t * (sqr (tangent (o.angle z.j) (w t)))⁻¹ =
      (o.start.w * o.b ^ 2 * o.r₀) * (z.box t).shape.Q := by
  rw [h.box_Q hw ht, mul_inv, ← _root_.mul_assoc]
  congr 1
  simp only [beat, GramTriple.shape_Q_inv, Focus.factor]
  have hb := h.b
  have hr := h.r₀
  have hh := h.h ht
  have hq := (h.valid ht).q_pos.ne'
  field_simp

end

variable [p : Params] {A : ℝ}

section
variable {z : Turn r l} (hz : z.Good A) {w : Ribbon} (hw : o.Fits z.stem w)
include hz hw

theorem clock {t} (ht : t ∈ r.U) :
    o.beat.J w (o.angle z.j) t = (o.start.w * o.b ^ 2 * o.r₀) * z.clock t := by
  have sub := hz.run.ord.uIcc_subset hz.run.launch ht
  exact (intervalIntegral_congr (fun _ hx =>
    h.speed (z := z.toPort) hw (sub hx))).trans (intervalIntegral_smul (hz.box_Q.mono sub) _)

private theorem kick_H [Separated p] {c} (hc : z.w = -(c * o.start.w))
    {t} (ht : t ∈ r.U) :
    (-o.b) • (z.child.frame t).Y =
      o.stamp t (o.beat.kick w (o.angle z.j) c t).1 := by
  rw [hz.child_Y ht, h.box_X hw ht, Beat.kick, h.clock hz hw ht, hc]
  simp only [jump, stamp_add_smul, ← hw.H ht]
  module

/-- Fit invariant: one kick models one turn exactly. -/
theorem kick [Separated p] {c} (hc : z.w = -(c * o.start.w)) :
    o.Fits z.child (o.beat.kick w (o.angle z.j) c) := by
  refine ⟨?_, h.kick_H hz hw hc⟩
  intro t ht
  refine (h.axis_test z.port t _ (h.kick_H hz hw hc ht)).mpr ?_
  rw [hz.child_X, h.box_X hw ht, show z.port.j = z.j from rfl, Beat.kick, tangent_jump]

end

variable [Separated p] (hz : o.start.Good A)
include hz

omit h in
private theorem fy {t} (ht : t ∈ r.U) :
    (o.start.child.frame t).Y =
      ((o.start.box t).q * o.skew t) • (o.start.box t).hat.x +
      ((o.start.box t).q * o.ratio t) • (o.start.box t).hat.y := by
  rw [hz.child_Y ht, ← o.start.Y, (hz.box_valid ht).hat_Y, (hz.box_valid ht).hat_X]
  unfold skew ratio
  module

/-- Incident output is represented by our seed. -/
theorem seed :
    o.Fits o.start.child o.seed := by
  constructor
  · intro t ht
    have hy : o.axis o.start.child t = (o.start.box t).X + o.b • (o.start.child.frame t).Y :=
      (o.axis_eq o.start.port t).trans (by rw [hz.child_X]; rfl)
    rw [hy, (hz.box_valid ht).hat_X, fy hz ht, smul_add, ← add_assoc,
      smul_smul, ← add_smul, stamp_eq, smul_add]
    have hb := h.b
    have hr := h.r₀
    have hh := h.h ht
    have cancel (x : 𝓡) :
        o.b * o.r₀ * (o.factor t * (o.h t * x / o.r₀)) = o.b * ((o.start.box t).q * x) := by
      rw [← mul_div_assoc, _root_.mul_assoc, mul_div_cancel₀ _ hr, Focus.factor,
        ← _root_.mul_assoc (_ / _), div_mul_cancel₀ _ hh]
    simp only [Focus.seed, smul_smul, cancel]
    rw [mul_add, mul_add, mul_left_comm _ _ (_⁻¹), mul_inv_cancel₀ hb, mul_one, add_comm (_ * _)]
  · intro t ht
    have hh := h.h ht
    rw [fy hz ht, smul_add, stamp_eq]
    have cancel (x : 𝓡) :
        o.factor t * (-o.b * o.h t * x) = -o.b * ((o.start.box t).q * x) := by
      rw [_root_.mul_assoc (-_), mul_left_comm, ← _root_.mul_assoc (o.factor t),
        Focus.factor, div_mul_cancel₀ _ hh]
    simp only [Focus.seed, smul_smul, cancel]

end OK

/-- Predicted direct pitch in normalization (-b³ r₀²). -/
def light (o : Focus r l) (w : Ribbon) (t) :=
  (phi (w t) / sqr (w t).2 * o.h t / (o.start.box t).q) •
    send (o.start.box t) (w t).2

namespace OK
variable [p : Params] {A : ℝ} (h : o.OK)
  {z : Port r l} {w : Ribbon} (hw : o.Fits z.stem w)
  (hz : z.Good A) (hj : z.j = o.j)
include h hw hz hj

omit p hz in
/-- Probe reads ribbon shape φ exactly as (scaled) η. No small-tilt error here. -/
theorem skew {t} (ht : t ∈ r.U) :
    phi (w t) = -(o.b ^ 2 * o.r₀) * (z.box t).shape.η := by
  have xy : (-o.b) * (z.box t).xy =
      (o.b * o.r₀) * (o.factor t ^ 2 * inner2 (w t).1 (w t).2) := by
    rw [GramTriple.xy, dotProduct_comm, z.Y, h.box_X hw ht, hj, angle_self, tangent_zero,
      ← h.stamp_dot ht, ← hw.H ht, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  change _ = _ * ((z.box t).shape.Q * (z.box t).xy)
  have hb := h.b
  have hr := h.r₀
  have hf := h.factor ht
  rw [sq, mul_right_comm o.b, neg_mul_eq_mul_neg, _root_.mul_assoc, mul_left_comm (-_), xy,
    h.box_Q hw ht, hj, angle_self, tangent_zero, phi]
  field_simp

variable [Separated p]

/-- Direct term (before passing) of the mixed response in ribbon coordinates. -/
theorem note {t} (ht : t ∈ r.U) :
    (-(o.b ^ 3) * o.r₀ ^ 2) • z.note t = o.light w t := by
  rw [hz.note_eq ht, light, h.skew hw hj ht, h.box_X hw ht, h.box_Q hw ht,
    hj, angle_self, tangent_zero, stamp]
  simp only [smul_smul, Focus.factor]
  have hb := h.b
  have hr := h.r₀
  have hh := h.h ht
  have hq := (h.valid ht).q_pos.ne'
  congr 1; field_simp

variable (he : ∀ t, (w t).2 = (o.seed t).2)
include he

omit hw hz hj p in
/-- In the mixed case the second coordinate of Y reads r/ r₀
up to normalization. This is where the persistent step comes from. -/
private theorem ray {t} (ht : t ∈ r.U) :
    (o.start.box t).ky ⬝ᵥ send (o.start.box t) (w t).2 =
      o.h t / (o.r₀ * (o.start.box t).q) := by
  have a := h.valid ht
  rw [a.hat_ky_eq, smul_dotProduct, send, dotProduct_add, dotProduct_smul, a.hat_yx,
    smul_zero, zero_add, dotProduct_smul, a.hat_yy, he]
  simp only [smul_eq_mul, mul_one, Focus.seed, ratio]
  have e : (o.start.box t).shape.r = (o.start.box t).q⁻¹ ^ 2 / (o.start.box t).D :=
    congrArg (· / (o.start.box t).D) (o.start.box t).shape_Q_inv
  have hd := a.D_pos.ne'
  have hq := a.q_pos.ne'
  rw [e]
  field_simp

/-- Incident feed reads the step integrand off this note. -/
private theorem signal {t} (ht : t ∈ r.U) :
    o.beat.j t * (phi (w t) / sqr (w t).2) =
      ((-(o.b ^ 3) * o.r₀ ^ 2) * o.start.w) • ((o.start.box t).ky ⬝ᵥ z.note t) := by
  rw [mul_comm _ o.start.w, mul_smul, ← dotProduct_smul,
    h.note hw hz hj ht, light, dotProduct_smul, h.ray he ht]
  simp only [smul_eq_mul, beat, GramTriple.shape_Q_inv]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem listen {B} (ha : o.start.Good B) {t} (ht : t ∈ r.U) :
    (-(o.b ^ 3) * o.r₀ ^ 2) • (o.start.listen z.note t) =
      o.light w t + ((o.start.box t).shape.Q *
        intervalIntegral r.launch t (fun t => o.beat.j t * (phi (w t) / sqr (w t).2))) •
        (o.start.box t).X := by
  have sub := hz.run.ord.uIcc_subset hz.run.launch ht
  rw [Turn.listen, smul_add, h.note hw hz hj ht,
    intervalIntegral_congr (fun _ hx => h.signal hw hz hj he (sub hx)),
    intervalIntegral_smul ((ha.box_ky.dot hz.note_ni).mono sub),
    smul_eq_mul, smul_smul]
  congr 2
  ring

end OK

end Focus

/-- Final knobs to turn a score into a line: central shape ratio and compactifier. -/
structure Lens where
  r : 𝓡
  h : 𝓡 → 𝓡

namespace Program

/-- Reference frame of the program (includes flag shift). -/
def ref (P : Program) (x : AsymptoticVector3) (t) := (P.start x).box t

def b (P : Program) (i : Cell) := P.l.b i.1 - P.slope

def finish (P : Program) (x) := P.rest + P.order.vort x / P.L

section
variable (P : Program) (x : AsymptoticVector3) (i : Cell) (k : Lens)

def focus : Focus P.s.run P.l :=
  ⟨P.start x, i.1, k.r, k.h⟩

/-- Actual kick system in these coordinates (i.1 the probe key). -/
def line : Line :=
  let o := P.focus x i k
  ⟨o.beat, o.seed, o.angle i.2, P.c, P.d, P.finish x⟩

end

structure Clear (P : Program) (i : Cell) (k : Lens) : Prop where
  b : P.b i ≠ 0
  r : k.r ≠ 0
  h {t} : t ∈ P.s.run.U → k.h t ≠ 0

namespace Good
variable [p : Params] [Separated p] {P : Program} (h : P.Good)
  {x : AsymptoticVector3} (hx : x ∈ P.s.run.Ω)
include h hx

theorem poise : Poise P.s.run (cost 307 ^ 2) (P.ref x) :=
  h.shifted.poise hx

variable {i : Cell} {k : Lens} (hk : P.Clear i k)
include hk

theorem focus : (P.focus x i k).OK :=
  ⟨fun ht => (h.start hx).box_valid ht, hk.b, hk.r, hk.h⟩

variable (hi : i ∈ P.g.keys)
include hi

theorem fits :
    (P.focus x i k).Fits (P.tip i x).stem (P.line x i k).out := by
  let o := P.focus x i k
  let m := P.line x i k
  have f : o.OK := h.focus hx hk
  have a : o.Fits (P.first i x).child m.one := by
    have u := f.kick (h.first hx hi) (f.seed (h.start hx)) (c := P.c) rfl
    rw [show (P.first i x).j = o.j from rfl, o.angle_self] at u
    exact u
  have b : o.Fits (P.second i x).child m.two :=
    f.kick (h.second hx hi) a (c := P.d) rfl
  have e : (P.third i x).w = -(P.finish x * o.start.w) := by
    change P.cancel x = -(P.finish x * P.L)
    rw [Program.cancel, Program.finish, add_mul, div_mul_cancel₀ _ h.pos.ne']
  have v := f.kick (h.third hx hi) b e
  rw [show (P.third i x).j = o.j from rfl, o.angle_self] at v
  exact v

variable {t : 𝓡} (ht : t ∈ P.s.run.U)
include ht

theorem skew :
    phi ((P.line x i k).out t) = -(P.b i ^ 2 * k.r) * P.skew i x t :=
  (h.focus hx hk).skew (z := P.tip i x) (h.fits hx hk hi) rfl ht

theorem listen (hq : P.Quiet) :
    (-(P.b i ^ 3) * k.r ^ 2) • P.ideal i x t =
      (P.focus x i k).light (P.line x i k).out t +
      ((P.ref x t).shape.Q * (P.line x i k).step t) • (P.ref x t).X := by
  rw [hq.ideal]
  exact (h.focus hx hk).listen (h.fits hx hk hi) (h.tip hx hi) rfl
    (out_snd_quiet (m := P.line x i k) hq.2) (h.start hx) ht

omit hx hk ht in
theorem b : ‖P.b i‖ ≤ 1 := by
  unfold Program.b
  trop [h.lattice.b hi.1, h.slope]

variable (hr : ‖k.r‖ ≤ cost 308)
include hr

/-- Axial reading in normalized coordinates. -/
theorem ax :
    ‖(P.b i ^ 4 * k.r ^ 2) * level P.s (P.sleeve.quad i) (t, x) -
      (phi ((P.line x i k).out t) / (P.ref x t).D) ^ 2‖ ≤ (cost 363)⁻¹ := by
  have e : (P.b i ^ 4 * k.r ^ 2) * (P.skew i x t / (P.ref x t).D) ^ 2 =
      (phi ((P.line x i k).out t) / (P.ref x t).D) ^ 2 := by
    rw [h.skew hx hk hi ht]
    ring
  rw [← e, ← mul_sub, Program.ref]
  trop [h.level_quad hx hi ht, hr, h.b hi]

/-- Mixed reading in normalized coordinates: direct term plus step. -/
theorem mix (hq : P.Quiet) :
    ‖(-(P.b i ^ 3) * k.r ^ 2) • column P.s (P.sleeve.lin i) (t, x) -
      ((P.ref x t).D⁻¹ • (P.focus x i k).light (P.line x i k).out t +
        (P.line x i k).step t • flagVec (P.ref x t))‖ ≤ (cost 363)⁻¹ := by
  have e : (-(P.b i ^ 3) * k.r ^ 2) • ((P.ref x t).D⁻¹ • P.ideal i x t) =
      ((P.ref x t).D⁻¹ • (P.focus x i k).light (P.line x i k).out t +
        (P.line x i k).step t • flagVec (P.ref x t)) := by
    rw [smul_comm, h.listen hx hk hi ht hq, smul_add, flagVec,
      show (P.ref x t).shape.r = (P.ref x t).shape.Q / (P.ref x t).D from rfl]
    congr 1
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [← e, ← smul_sub, Program.ref]
  trop [h.column_lin hx hi ht, hr, h.b hi]

omit hi hk hr in
/-- The direct term will be small enough well away from center,
because of the compactifying factor. -/
theorem light (w : Ribbon) (h1 : ‖w t‖ ≤ 1) (h2 : ‖(w t).2‖ = 1) (i : Cell) (k : Lens) :
    ‖(P.ref x t).D⁻¹ • (P.focus x i k).light w t‖ ≤ cost 308 * ‖k.h t‖ := by
  rw [Focus.light]
  change ‖(P.ref x t).D⁻¹ •
    (phi (w t) / sqr (w t).2 * k.h t / (P.ref x t).q) • send (P.ref x t) (w t).2‖ ≤ _
  have a := h.poise hx (at_depth ht) (at_depth ht)
  unfold send
  trop [phi_bound h1 h2, h2, fee_left a.hat_x, fee_left a.hat_y, fee_left a.iD, a.left.q_low, a.depth]

omit hi hk hr in
theorem flagBound :
    ‖Pulse.flagVec (P.ref x t)‖ ≤ cost 308 := by
  unfold Pulse.flagVec
  have a := h.poise hx (at_depth ht) (at_depth ht)
  trop [a.left.r, fee_left a.X, a.depth]

end Good
end Program

end Ribbon

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
