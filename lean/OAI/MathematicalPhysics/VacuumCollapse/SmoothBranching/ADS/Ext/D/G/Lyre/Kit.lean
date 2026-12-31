module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.AxisKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Record
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRender

/-!
# Transition oscillator: renderer

The real formulas. Requires a sufficiently fine step scale for reading
derivatives (in the hinge of the ruling operation, and in geometry Jacobians).
Like the Head rendering this uses genuine integer raw labels at frequencies;
no legality of the modes is required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Kit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc DSL D.Geo DSL.Geo Axis Head
open scoped Matrix

variable [Request] [Design] [Forecast] {m : Menu}

open scoped ZoomCalc.ZRead

section Real
variable (k : Kit m ℝ) (scale : ℝ) (r : Score m ℝ) (η : ℝ)

def jacR (h : Hue m) (a : Coord ℝ) : Geo.Mat ℝ :=
  Matrix.of fun i j => Render.difZ scale (k.b.wing h).chart.pos a (Wing.rawUnit j) i

def cellR (a : Coord ℝ) : Pixel ℂ :=
  k.pixel r a (k.jacR scale r.anchor a) (algebraMap ℝ ℂ) Complex.I

def pulseR (a : Coord ℝ) : Pulse ℂ :=
  let z := Complex.exp (k.lyric r η a * Complex.I)
  (k.neutral r η a (k.jacR scale r.anchor a) (algebraMap ℝ ℂ) Complex.I).tone z (star z)

def shadeR (a : Coord ℝ) : ℝ :=
  Real.smoothTransition (8 * (k.wing r).shine a.1 - 4) *
    Real.smoothTransition (4 * (k.wing r).canvas a - 2)

def opR (o : Use) (y : MFR) (x : K4R) : KMR :=
  let c := (k.wing r).chart
  (k.cut x : ℂ) • Stave.flareR 1 (c.pad x) • ∑ j : Branch,
    let a := c.back j x
    (c.share j x : ℂ) • (k.shadeR r a : ℂ) •
      Pulse.evalR (fun t => k.pulseR scale r η (a.1, t)) (k.wing r) a.1 scale o
        (fun t => y (c.pos (a.1, t))) a.2

def ttOpR (x : K4R) (y : KMR) : KMR :=
  let c := (k.wing r).chart
  Stave.flareR 1 (c.pad x) • ∑ j : Branch,
    let a := c.back j x
    let p := k.cellR scale r a
    (c.share j x : ℂ) • (k.shadeR r a : ℂ) • p.emit (p.label y)

def badgeR (h : Hue m) (v : Two ℝ) (j : Fin 2) (a : Coord ℝ) : KMR :=
  (k.token h v j a (k.jacR scale h a)).map (algebraMap ℝ ℂ)

variable [E.Size]

def harpR : HornR (Fin (dim m)) where
  C i := k.opR scale (score i) (whistle i) .C
  T i := k.opR scale (score i) (whistle i) .T

def buzzR : KernelR (Fin (dim m)) :=
  fun i => if pure (score i) (whistle i) then fun y x => k.ttOpR scale (score i) x (y x) else 0

end Real

variable [Zoom]

/-- A kit together with its rendering. -/
structure Feed (k : Kit m K) (u : Hy (Kit m ℝ)) : Prop where
  roll : k.b.Copy u.b
  cut : Models k.cut u.cut
  torque (h) : Models (k.torque h) (u.torque h)
  unit : Reads k.unit u.unit
  tiny : Reads k.tiny u.tiny
  nonzero : k.tiny ≠ 0

/-- Widths used in rendering. -/
structure Focus (k : Kit m K) (w : ℝ) : Prop where
  pos (h) : UniformZ w (k.b.chart h).pos
  hinge (h) : UniformZ w (k.b.wing h).hinge

/-- From the widths and a sufficient step scale, also valid readings
of the Jacobian and control for the hinge derivative reading. -/
structure Project (k : Kit m K) (u : Hy (Kit m ℝ)) (scale : Hy ℝ) : Prop
    extends k.Feed u where
  jac (h) : Models (k.b.jac h) (u.jacR scale h)
  speed : ∃ w, RenderCost.Scale scale w ∧ ∀ h, UniformZ w (k.b.wing h).hinge

variable {k : Kit m K} {u : Hy (Kit m ℝ)} {scale : Hy ℝ}

theorem Feed.project [TransferTheory] [FilterTheory] {w : ℝ}
    (h : k.Feed u) (g : k.Focus w) (hs : RenderCost.Scale scale w) :
    k.Project u scale := by
  refine ⟨h, fun j a _ _ hx => ?_, w, hs, g.hinge⟩
  intro i l
  have t : Reads (Wing.unit l) (Wing.rawUnit l) := by
    unfold Wing.unit Wing.rawUnit; zread
  exact hs.reads_difZ ((h.roll.wing j).chart.pos.restrict _)
    ((g.pos j).hol a) hx t i

namespace Project
variable (p : k.Project u scale) {r : Score m K} {s : Hy (Score m ℝ)}
  {η : K} {y : Hy ℝ}

section Algebra
variable (rk : r.Key s) {a : Coord K} {x : Hy (Coord ℝ)} (hx : Reads a x)

open SW.Rosen

omit [Request] [Design] [Forecast] in section

theorem reads_metric {A : Sym K} {a : Hy (Sym ℝ)} (h : Reads A a) :
    Reads (metric A) (metric a) := by
  unfold metric vec
  zread <;> exact h _ _

theorem reads_pols {A B : Sym K} {V : Two K}
    {a b : Hy (Sym ℝ)} {v : Hy (Two ℝ)} (ha : Reads A a) (hb : Reads B b) (hv : Reads V v)
    (j) : Reads (SW.pols (co A B V) j) (SW.pols (co a b v) j) := by
  have hc : Reads (co A B V) (co a b v) := by
    intro i
    unfold co vec; zread [ha, hb, hv]
  unfold SW.pols
  by_cases h : j = 0
  · simp only [ite_eq_left h]
    intro i l; exact Reads.sub ((hc 0 i).mul (hc 0 l)) ((hc 1 i).mul (hc 1 l))
  · simp only [ite_eq_right h]
    intro i l; exact Reads.add ((hc 0 i).mul (hc 1 l)) ((hc 1 i).mul (hc 0 l))

theorem reads_stretch {b : K} {t : Hy ℝ} (h : Reads b t) :
    Reads (Matrix.diagonal ![b ^ 2, b, b, 1]) (Matrix.diagonal ![t ^ 2, t, t, 1]) := by
  have v : Reads (![b ^ 2, b, b, 1]) (![t ^ 2, t, t, 1]) := by zread [h]
  intro i j
  simp only [Matrix.diagonal_apply]
  by_cases e : i = j <;> simp only [e, ite_true, ite_false]
  · exact v j
  exact Reads.zero

private theorem reads_map {m : Geo.Mat K} {n : Hy (Geo.Mat ℝ)} (h : Reads m n) :
    Reads (m.map (algebraMap K KC)) (n.map (algebraMap ℝ ℂ)) :=
  fun i j => (h.entry i j).ofK

omit [Zoom] in
private theorem reads_if {A R : Type} [Reps A R] {a b : A} {u v : Hy R} {t : Bool} {z : Hy Bool}
    (e : Ev (t = z)) (h : Reads a u) (g : Reads b v) :
    Reads (if t then a else b) (if z then u else v) := by
  cases t
  · exact g.congr (e.mono fun w => by rw [← w]; rfl)
  · exact h.congr (e.mono fun w => by rw [← w]; rfl)

end

include p rk

private theorem vel : Reads (k.vel r) (u.vel s) := by
  simp only [Kit.vel]
  let d := r.hard r.anchor
  refine (p.roll.vel.apply d.pool |>.apply d.vertex).congr ?_
  have e := rk.hard r.anchor
  unfold d
  filter_upwards [rk.anchor, e.pool, e.vertex] with _ e a b
  rw [a, b, e]

include hx
private theorem frame : Reads (k.frame r a) (u.frame s x) :=
  ((p.roll.wing r.anchor).pol trivial (Reads.zero.pair hx)).congr
    (rk.anchor.mono fun e => by unfold Kit.frame Kit.wing; rw [e]; rfl)

private theorem upper : Reads (k.upper r a) (u.upper s x) :=
  (p.frame rk hx).matMul (fun i j => p.frame rk hx j i)

private theorem lower : Reads (k.lower r a) (u.lower s x) :=
  reads_clipMat p.tiny p.nonzero (p.upper rk hx)

private theorem momentum : Reads (k.p r a) (u.p s x) :=
  p.roll.model rk trivial (p.upper rk hx)

private theorem sq : Reads (k.q r a) (u.q s x) := by
  unfold Kit.q SW.sq
  zread [p.momentum rk hx, reads_metric (p.upper rk hx)]

private theorem gauge : Reads (k.v r a) (u.v s x) := by
  have clip := reads_clipInv p.tiny p.nonzero (p.momentum rk hx |>.apply 0)
  refine reads_if rk.exc ((reads_clipInv p.tiny p.nonzero (p.sq rk hx)).smul
    ((reads_metric (p.upper rk hx)).mulVec (p.momentum rk hx))) ?_
  unfold SW.Rosen.gauge vec; zread [clip]

theorem cell : (k.cell r a).Renders (u.cellR scale s x) := by
  have hb := p.roll.beta rk
  have hi : Reads (k.b.jac r.anchor a) (u.jacR scale s.anchor x) :=
    (p.jac r.anchor trivial hx).congr (rk.anchor.mono fun e => by rw [e])
  have J : Reads (k.jacobian r (k.b.jac r.anchor a)) (u.jacobian s (u.jacR scale s.anchor x)) :=
    hi.matMul (reads_stretch hb)
  have size : Reads (k.size r) (u.size s) := (hb.mul p.unit).pow _
  have rt : Reads (k.quarter r a) (u.quarter s x) := (p.lower rk hx).det.sqrt.sqrt
  have n := (reads_clipInv p.tiny p.nonzero (p.roll.base rk)).ofK
  have v := ((reads_clipInv p.tiny p.nonzero J.det).mul J.det.abs).mul (rt.pow 2)
  exact {
    jac := reads_map J
    ijac := reads_map (reads_clipMat p.tiny p.nonzero J)
    scale := (reads_clipInv p.tiny p.nonzero size).ofK
    iscale := size.ofK
    m := reads_map (reads_metric (p.lower rk hx))
    u := reads_map (reads_metric (p.upper rk hx))
    p := fun i => ((p.momentum rk hx).apply i).ofK
    v := fun i => ((p.gauge rk hx).apply i).ofK
    iq := (reads_clipInv p.tiny p.nonzero (p.sq rk hx)).ofK
    h := fun j => reads_map (reads_pols (p.lower rk hx) (p.frame rk hx) (p.vel rk) j)
    amp := (reads_clipInv p.tiny p.nonzero rt).ofK
    iamp := rt.ofK
    b := (reads_clipInv p.tiny p.nonzero (p.momentum rk hx |>.apply 0)).neg.ofK
    factor := (J.det.mul (reads_clipInv p.tiny p.nonzero v)).ofK
    n1 := Reads.I.mul n
    n2 := n.pow _
  }

theorem shade : Reads (k.shade r a) (u.shadeR s x) := by
  have f := p.roll.wing r.anchor
  have hs : Reads ((k.wing r).shine a.1) ((u.wing s).shine x.1) :=
    (f.shine trivial hx.fst).congr (rk.anchor.mono fun e => by rw [e])
  have hc : Reads ((k.wing r).canvas a) ((u.wing s).canvas x) :=
    (f.canvas trivial hx).congr (rk.anchor.mono fun e => by rw [e])
  unfold Kit.shade shadeR
  zread [hs, hc]

variable (ey : Keyed η y)
include ey

omit p hx in
private theorem play : Ev (pure r η = pure s y) := by
  filter_upwards [rk.sec, rk.driver, ey.eq .zero] with _ h j l
  simp only [pure, h, j, l]

private theorem drive : Reads (k.drive r η a) (u.drive s y x) := by
  refine reads_if (rk.driver.mono fun e => congrArg Option.isSome e) (p.roll.driver rk)
    (ey.rd.mul ?_)
  exact (p.torque r.anchor trivial hx).congr (rk.anchor.mono fun e => by rw [e])

private theorem lyric : Reads (k.lyric r η a) (u.lyric s y x) := by
  refine reads_if (play rk ey) ?_ Reads.zero
  exact (p.roll.song r.anchor (rk.hard r.anchor) trivial hx).congr
    (rk.anchor.mono fun e => by rw [e])

omit [Request] [Design] [Forecast] p rk hx ey in
private theorem pulse_if {a b : Pulse KC} {u v : Hy (Pulse ℂ)} {t : Bool} {z : Hy Bool}
    (e : Ev (t = z)) (h : a.Renders u) (g : b.Renders v) :
    Pulse.Renders (if t then a else b) (if z then u else v) := by
  cases t
  · exact g.congr (e.mono fun w => by rw [← w]; rfl)
  · exact h.congr (e.mono fun w => by rw [← w]; rfl)

theorem pulse : (k.pulse r η a).Renders (u.pulseR scale s y x) := by
  have h := p.cell rk hx
  have d := (reads_clipInv p.tiny p.nonzero (p.drive rk hx ey)).ofK
  have c := (p.lyric rk hx ey).phase
  unfold Kit.pulse pulseR
  exact (pulse_if (play rk ey) h.along
    (pulse_if rk.sec (h.plugged (Reads.I.neg.mul d)) h.virtual)).tone c c.conj

end Algebra

omit [Request] [Design] [Forecast] in
private theorem trans {n : Type} {a : Matrix n n K} {b : Hy (Matrix n n ℝ)}
    (h : Reads a b) : Reads aᵀ bᵀ :=
  fun i j => h j i

include p

theorem badge (h) {v : Two K} {w : Hy (Two ℝ)} (hv : Reads v w) (j) :
    Models (k.badge h v j) (u.badgeR scale h w j) := by
  intro a _ x hx
  have hb := p.roll.alpha
  have J := (p.jac h trivial hx).matMul (reads_stretch hb)
  have L := reads_clipMat p.tiny p.nonzero J
  have P := (p.roll.wing h).pol trivial (Reads.zero.pair hx)
  have g := reads_clipMat p.tiny p.nonzero (P.matMul (trans P))
  have amp := reads_clipInv p.tiny p.nonzero g.det.sqrt.sqrt
  exact reads_map (((hb.mul p.unit).pow 2).smul
    (((trans L).matMul (amp.smul (reads_pols g P hv j))).matMul L))

variable (rk : r.Key s)
include rk

theorem aperture {x} {t : Hy K4R} (hx : Reads x t) :
    Reads ((k.wing r).chart.pad x) ((u.wing s).chart.pad t) ∧
    ∀ j : Branch,
    Reads ((k.wing r).chart.back j x) ((u.wing s).chart.back j t) ∧
    Reads ((k.wing r).chart.share j x) ((u.wing s).chart.share j t) :=
  let c := (p.roll.wing r.anchor).chart
  ⟨(c.pad trivial hx).congr (rk.anchor.mono fun e => by rw [e]), fun j =>
    ⟨(c.back j trivial hx).congr (rk.anchor.mono fun e => by rw [e]),
      (c.share j trivial hx).congr (rk.anchor.mono fun e => by rw [e])⟩⟩

theorem ttOp {x} {t : Hy K4R} {A} {B : Hy KMR} (hx : Reads x t) (h : Reads A B) :
    Reads (k.ttOp r x A) (u.ttOpR scale s t B) := by
  obtain ⟨hp, hj⟩ := p.aperture rk hx
  refine (Stave.reads_flareR 1 hp).smul (Reads.sum fun j _ => ?_)
  obtain ⟨ha, ht⟩ := hj j
  have c := p.cell rk ha
  exact ht.ofK.smul ((p.shade rk ha).ofK.smul (c.emit (c.label h)))

section
variable [Axis.RenderTheory] (ey : Keyed η y) (o : Use)
  {f : MF} {g : Hy MFR} (hg : Models f g)
include ey hg

theorem eval {l : Launch K} {d : Hy (Launch ℝ)} (hl : Reads l d) :
    Models ((k.segment r η l).eval o f)
      (Pulse.evalR (fun t => u.pulseR scale s y (d, t)) (u.wing s) d scale o
        (fun t => g ((u.wing s).chart.pos (d, t)))) := by
  have hw := p.roll.wing r.anchor
  have hp : Models (fun t => f ((k.wing r).chart.pos (l, t)))
      (fun t => g ((u.b.wing r.anchor).chart.pos (d, t))) :=
    fun _ _ _ hz => hg trivial (hw.chart.pos trivial (hl.pair hz))
  obtain ⟨_, hs, h⟩ := p.speed
  have e := Pulse.models_evalR (p := fun t => k.pulse r η (l, t))
    (r := fun t => u.pulseR scale s y (d, t)) (fun _ _ hz => p.pulse rk (hl.pair hz) ey)
    (Axis.RenderTheory.tracksR hw hs (h _) hl) hp o
  intro _ _ _ hz
  exact (e trivial hz).congr (rk.anchor.mono fun ha => by rw [ha])

theorem op : Models (k.op r η o f) (u.opR scale s y o g) := by
  intro _ _ _ hx
  obtain ⟨hp, hj⟩ := p.aperture rk hx
  refine (p.cut trivial hx).ofK.smul ((Stave.reads_flareR 1 hp).smul (Reads.sum fun j _ => ?_))
  obtain ⟨ha, ht⟩ := hj j
  exact ht.ofK.smul ((p.shade rk ha).ofK.smul (p.eval rk ey o hg ha.fst trivial ha.snd))

end

omit rk
variable [E.Size]

omit p in
theorem key {i : Mode m K} {n : Hy (Fin (dim m) → ℤ)} (hi : Clock.LatticeReads i n) :
    (score i).Key (score (Clock.freqR n)) ∧ Keyed (whistle i) (whistle (Clock.freqR n)) :=
  ⟨Score.key_readDial (fun j => Keyed.cast (hi j)), Keyed.cast (hi _)⟩

theorem harp [Axis.RenderTheory] : k.harp.Renders (u.harpR scale) where
  C _ _ hi _ _ hf := p.op (key hi).1 (key hi).2 .C hf
  T _ _ hi _ _ hf := p.op (key hi).1 (key hi).2 .T hf

theorem buzz : k.buzz.Renders (u.buzzR scale) := by
  intro i n hi _ _ hf x _ _ hx
  obtain ⟨r, e⟩ := key hi
  have h := reads_if (play r e) (p.ttOp r hx (hf trivial hx)) Reads.zero
  simpa only [Kit.buzz, Kernel.localOp, buzzR, ite_apply, Pi.zero_apply]

end Project

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Kit
