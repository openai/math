module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationParams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Iris.RibbonFlag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonPort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.KernelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play.Plant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecArithmetic

/-!
# Writing along the red axis

Pointwise reasoning for the write gate rule. At each gate we have our
prescribed frame for writing; the coupling into the low problem uses
the TT coordinates of the aligned slot frame. We calculate the relative
rotation, showing in particular how using **one** parallel frame
for all writes at a station ensures a common choice of axes.

See Cs (also Cc, Cl, Hb).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Iris

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Bichar Spin Matrix SmoothBranching.Frame EAlg
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Ingredients for a common angular dial -/
structure Dial (a : ℕ) where
  g : Met
  w : ℝ → Slot a
  r : Rates
  P : ℝ
  z : Hb.Knob → ℝ

namespace Dial
variable {a : ℕ} (d : Dial a)

abbrev source := seam d.w
abbrev path := point d.g d.source
abbrev p := momentum d.g 0 d.source
abbrev gAt (t) := d.g (d.path t)
abbrev e (t) := (d.w t).screen (d.gAt t)
abbrev start := d.z .initTime
abbrev seed := Hb.seedScreen d.g d.z d.source
abbrev red := Hb.redScreen d.g d.z d.source

structure Ok : Prop where
  aligned : Aligned d.P d.g d.r d.w
  seed : Pos (d.gAt d.start) (d.p d.start) d.seed

def offset := (ratio (d.gAt d.start) (d.e d.start) d.seed).arg - d.r.ω * d.start
def angle (t) := d.r.ω * t + d.offset

def U (t) := Rotate.R (2 * d.angle t)

variable [ReadingAPI] {d}
namespace Ok
variable (h : d.Ok)
include h

lemma pt (t) : (d.w t).pt t = d.path t := h.aligned.facts.pt t

lemma lives (t) : Lives d.g 0 d.source t := h.aligned.facts.red.facts.lives t

lemma beam (t) : Beam (d.gAt t) (d.p t) :=
  ⟨(h.lives t).finish.1.sliced, (h.lives t).finish.2⟩

lemma aligned_p (t) : ∃ c : ℝ, 0 < c ∧ (d.w t).ray.2 = c • d.p t := by
  rw [h.aligned.facts.ray_eq]
  exact ⟨_, mul_pos (rad_pos_iff.mpr ((h.aligned.good _).ok.normal_ne _)) (Real.exp_pos _), rfl⟩

variable [CurvatureAPI] [InstantAPI]

lemma turns (t) : Turns d.g d.path d.p d.e t d.r.ω := by
  have ha : 2 ≤ a := le_trans (by decide) h.aligned.valid.large
  have q := turns_of_field ha (h.aligned.good t) (h.aligned.hasDerivAt t)
  simp only [h.pt] at q
  obtain ⟨c, hc, e⟩ := h.aligned_p t
  exact q.rescale (inv_pos.mpr hc) (by rw [e, inv_smul_smul₀ hc.ne'])

lemma red_eq (t) : d.red t = rot (d.e t) (cis (d.angle t)) := by
  let s := d.start
  let E (u) := rot (d.e u) (cis (d.angle u))
  have e : E s = d.seed := by
    have p := (h.turns s).pos
    unfold E s angle offset
    rw [add_sub_cancel, cis_arg (p.norm_ratio h.seed)]
    exact p.rot_ratio h.seed
  change moved d.g s _ t d.seed = E t
  rw [← e]
  refine moved_follows ((h.lives s).changeStart (h.lives t)) ?_
  intro u _
  have v (u) := (h.lives s).comp (h.lives u)
  unfold event momentum
  simp only [v]
  have dθ : HasDerivAt d.angle d.r.ω u := by
    simpa only [mul_one] using! (((hasDerivAt_id' u).const_mul d.r.ω).add_const d.offset)
  simpa only [sub_self] using! (h.turns u).rotate dθ

lemma red_pos (t) : Pos (d.gAt t) (d.p t) (d.red t) := by
  rw [h.red_eq]
  exact (h.turns t).pos.rotate (norm_cis _)

end Ok

end Dial

lemma pilot_red : wav (eta 4) pilot = Hb.red := by
  rw [wav_pilot, Hb.red]
  funext i
  fin_cases i <;> simp

/-! ## A write frame -/

namespace Dial
variable {a : ℕ} (d : Dial a) (t : ℝ) (s : Pod) (l : Lamp)

abbrev q := (d.w t).ray.2
abbrev slotFrame := (d.w t).screen s.g
def painted : Pair := rot (d.slotFrame t s) (cis (d.angle t))

structure SetUp : Prop where
  dial : d.Ok
  fit : l.Fit s
  write : l.write = true
  metric : Reduced.decode s.u = d.gAt t
  frame : ∃ T, s.F = Spin.frame (d.gAt t) (d.p t) T (d.red t)

namespace SetUp
variable {d t s l} (h : d.SetUp t s l)
include h

lemma tt : bil s.g (s.F.col 0) (s.F.col 0) = -(s.b ^ 2) := by
  rw [← pull_apply, h.fit.tetrad.pull]
  exact mul_neg_one _

lemma time : (Cone.ofSlice s.g).time (s.F.col 0) :=
  ⟨h.tt.trans_lt (neg_neg_of_pos (pow_pos h.fit.tetrad.scale _)), h.fit.tetrad.time⟩

lemma size : Spin.size s.g (s.F.col 0) = s.b := by
  rw [Spin.size, h.tt, neg_neg, Real.sqrt_sq h.fit.tetrad.scale.le]

lemma positive : Pos s.g (d.q t) (d.painted t s) :=
  ((h.dial.aligned.good t).ok.screen_pos h.fit.good.sliced).rotate (norm_cis _)

lemma beam : Beam s.g (d.q t) := ⟨h.fit.good.sliced, h.positive.ne⟩

variable [ReadingAPI] [CurvatureAPI] [InstantAPI]

lemma paint : s.F = Spin.frame s.g (d.q t) (s.F.col 0) (d.painted t s) := by
  have hp := Real.exp_pos (Reduced.size s.u)
  have m : d.gAt t = Real.exp (Reduced.size s.u) ^ 2 • s.g := by
    rw [← h.metric, Reduced.decode, two_mul, Real.exp_add, pow_two]
  obtain ⟨c, hc, e⟩ := h.dial.aligned_p t
  obtain ⟨T, f⟩ := h.frame
  rw [f, frame_zero, h.dial.red_eq, Dial.e, m, Slot.screen_conformal hp,
    rot_smul_pair, frame_conformal hp, Dial.q, e, frame_rescale hc]
  rfl

lemma paint_rescale {r : ℝ} (hr : 0 < r) :
    s.F = Spin.frame s.g (r • d.q t) (s.F.col 0) (d.painted t s) := by
  rw [frame_rescale hr]
  exact h.paint

lemma wave :
    wav s.g (d.q t) = (wav s.g (d.q t) ⬝ᵥ s.F.col 0) • l.ξ s none := by
  have e := h.beam.frame_wav h.positive.toScreen (s.F.col 0)
  rw [pilot_red, ← h.paint] at e
  rw [Lamp.ξ, (h.fit.lamp.wr h.write).1, ← mulVec_smul, ← e, mulVec_mulVec,
    ← transpose_mul, mul_nonsing_inv _ h.fit.tetrad.orient.ne'.isUnit,
    transpose_one, one_mulVec]

lemma sees : l.e s none = d.painted t s := by
  have hp := inv_pos.mpr (h.beam.wav_pos h.time)
  have e := (h.positive.rescale hp).sent_pilot h.time
  rw [← h.paint_rescale hp, h.size] at e
  rw [Lamp.e, (h.fit.lamp.wr h.write).2.1,
    ← (inv_smul_smul₀ (h.beam.wav_pos h.time).ne' (l.ξ s none)), ← h.wave, sp_smul, sp_wav]
  exact e

end SetUp

lemma orth : (d.U t)ᵀ * d.U t = 1 := by simp [U]

lemma compose (τ) : d.r.rot (τ-t) * d.U t = d.U τ := by
  rw [Rates.rot, U, U, ← Rotate.R_add, angle, angle]
  congr 1
  ring

lemma rotMat_cis (x) : rotMat (cis x) = Rotate.R x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, cis_re, cis_im]

lemma screens :
    EAlg.screen (d.slotFrame t s) = d.U t * EAlg.screen (d.painted t s) := by
  rw [U, painted, screen_rot, ← cis_neg, pow_two, ← cis_add, ← neg_add, ← two_mul,
    rotMat_cis, ← Matrix.mul_assoc, Rotate.R_mul_neg, Matrix.one_mul]

def Heard (L : Mat 2 10) (c : ℝ) : Prop :=
  ∀ v, Reduced.sC s.u (wav s.g (d.q t)) *ᵥ v = 0 →
    L *ᵥ v = c • ((EAlg.screen (d.slotFrame t s) * Reduced.lift s.u) *ᵥ v)

namespace SetUp
variable [ReadingAPI] [CurvatureAPI] [InstantAPI] {d t s l} (h : d.SetUp t s l)
  {L : Mat 2 10} {c : ℝ} (he : d.Heard t s L c)
include h he

lemma cut (τ) :
    let p := l.prism s none
    d.r.rot (τ-t) * L * p.cut = c • (d.U τ * (p.axes * p.cut)) := by
  intro p
  have z : Reduced.sC s.u (wav s.g (d.q t)) * p.cut = 0 := by
    rw [h.wave, Reduced.sC_smul, Matrix.smul_mul,
      show Reduced.sC s.u (l.ξ s none) * p.cut = 0 from (h.fit.prism_ok _).sC_cut, smul_zero]
  have e : L * p.cut = c • (d.U t * (p.axes * p.cut)) := by
    refine ext_mulVec fun v => ?_
    have hh : Reduced.sC s.u (wav s.g (d.q t)) *ᵥ (p.cut *ᵥ v) = 0 := by
      rw [mulVec_mulVec, z, zero_mulVec]
    rw [← mulVec_mulVec, he _ hh, screens, ← h.sees, mulVec_mulVec, smul_mulVec,
      Matrix.mul_assoc (d.U t), Matrix.mul_assoc (d.U t)]
    rfl
  rw [Matrix.mul_assoc, e, Matrix.mul_smul, ← Matrix.mul_assoc, compose]

lemma output (τ) (hs : l.Strong) {j} (ha : l.axis = some j)
    {v z} (hv : l.In s v) (hz : l.Sees s v z) :
    cx (d.r.rot (τ-t) * L) *ᵥ l.action s (signSlots v) =
      (c * l.coef s * Spec.quad z) • fun i => (d.U τ i j : ℂ) := by
  let y := l.action s (signSlots v)
  let p := l.prism s none
  have g : cx p.cut *ᵥ y = y := h.fit.good_out hs hv
  have z' : cx p.axes *ᵥ y = Pi.single j (l.coef s * Spec.quad z) :=
    h.fit.output hs ha hv hz
  change _ *ᵥ y = _
  rw [← g, mulVec_mulVec, ← cx_mul, h.cut he, map_smul, cx_mul, cx_mul, smul_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, g, z', mulVec_single,
    ← Complex.coe_smul]
  funext i
  change (c : ℂ) * ((d.U τ i j : ℂ) * (l.coef s * Spec.quad z)) = _ * (d.U τ i j : ℂ)
  ring

end SetUp
end Dial

/-! ## Probe for computing a write coefficient -/

namespace Lamp
variable (l : Lamp) (s : Pod)

/-- A unit test in each incoming helicity. Sending this test through
the kick allows us to compute the coefficient. -/
def poke : Fin 4 → Ten ℂ := fun i => (l.flag s (some i)).put *ᵥ ![1,0]

lemma Fit.probe {l : Lamp} {s : Pod} (h : l.Fit s) (hs : l.Strong) {j} (ha : l.axis = some j) :
    Cc.readTT s.u (l.e s none) (l.action s (signSlots (l.poke s))) j = l.coef s := by
  have hv : l.In s (l.poke s) := by
    intro i
    rw [poke, mulVec_mulVec, (h.flag_ok _).rep]
  have hz : l.Sees s (l.poke s) (fun _ => 1) := by
    intro i
    rw [poke, mulVec_mulVec, (h.flag_ok _).full, one_mulVec]
  rw [h.output hs ha hv hz, Pi.single_eq_same]
  simp [Spec.quad]

end Lamp

/-! ## A nondegenerate, feasible coefficient -/

open Stab Cal Code Ultra Param Feas

variable [Device] [Bench] [Stock] [Scope] [Colors] [WriterMap] [BootPlan] [Annual]

section
variable [Port]

@[instance_reducible]
def makeAxis : Axis where
  coef i l :=
    let g := jobGate i l
    let s := ticket (cal.labelStack i)
    Port.density i l * (lamp g).coef (pod s g)

end

attribute [local instance] makeAxis makeFlags

variable [Program] [Built] [BuiltOK] [WriterOK] [ColorsOK] [StockOK] [BootPlanOK]
  [ColorsGloss] [BootStrong]

section
variable [AnnualOK] [Port] [Bridge.RedRead] [Display] [Ribbons] [PortOK]

lemma bound [Scale] {i : Hy ℤ} {l : Hy Lane} (h : Job i l) :
    ‖Axis.coef i l‖ ≐[Budget.level YY] 1 := by
  have b := (Nice.tiny (AliveStack.plate h.year).live.tiny).coef h.gate_mem
  have a := (Budget.SameOrder.abs_self _).trans (PortOK.bound h)
  unfold Axis.coef makeAxis
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [mul_one] using! a.mul b
end

variable [BootSpecs]

section
variable [Session] {W : Work} [ColorsExec] [TicketAccess] [Quad.KernelOK]
local notation "C" => Comp (plan Precision.low) W

omit [Annual] in
lemma comp_coef {t : Var Trial} {g : Hy Gate} {j : Hy (Fin 2)}
    (ct : Trial.Feasible .low W t) (hg : Ev (g ∈ circuit.gates))
    (ha : Ev ((lamp g).axis = some j)) :
    C ((lamp g).coef (pod (factory t.req) g)) := by
  let v : Var (Fin 4 → Ten ℂ) := (lamp g).poke (pod (factory t.req) g)
  have cv (i : Fin 4) : C (v i) := by
    have hx : Ev (.arm (.into ⟨g,i⟩) ∈ circuit.cords) :=
      hg.mono fun h => circuit.arm_mem_cords.mpr (circuit.mem_arms.mpr ⟨h, g.uses_some _⟩)
    refine (feasible ct.req hx).put.mulVec (.pi_fixed fun i => ?_)
    fin_cases i
    · exact Comp.one_complex
    · exact Comp.zero
  have cs : C (signSlots v) := by
    refine .pi_fixed fun i => ?_
    unfold signSlots
    split
    · exact cv i
    · exact .pi_fixed fun k => ((cv i).app k).conj
  have ck := Quad.KernelOK.comp ct hg cs
  have m := comp_cx (comp_axes (comp_lamp ct.req hg none))
  refine ((m.mulVec ck).app j).congr (.of fun a => ?_)
  filter_upwards [(Nice.tiny (ct.live a).tiny).lit hg, ha] with _ h ha
  rw [h.kick]
  exact h.toFit.probe (strong _) ha

variable [AnnualExec] [Port] [Bridge.RedRead] [Display] [Ribbons] [PortOK]

lemma compAxis {i : Var ℤ} {b : Hy Bool} {k : Hy ℕ} (h : WriteHere W i b k)
    {l : Hy Lane} (hl : Ev (l ∈ lanes laneN laneR)) : C (Axis.coef i l) := by
  let g : Hy Gate := writeGate b (k,l)
  have hg : Ev (g ∈ circuit.gates) :=
    filter_all _ => (¡WriterOK.valid).mem _ ¡(h.mem_pen hl)
  have ha : Ev ((lamp g).axis = some l.a) :=
    gateKey_writeGate.mono fun h => h _ _
  have m := comp_coef (AnnualExec.feasible h.plate Precision.low_enabled) hg ha
  refine ((PortOK.comp h hl).ofReal.mul_complex m).congr ?_
  exact h.gate.map fun e => by unfold Axis.coef makeAxis; dsimp only; rw [e]; rfl

end

/-! ## Using the station alignment -/

variable [Venue] [Display]

open Stab.Display (cmd)

def dial [UIdx] (s : Station) : Dial turf.a where
  g := (Venue.site s).i
  w := Colors.slot turf s
  r := Scope.rates s
  P := cal.P
  z := (cmd s).knobs

structure Shine [UIdx] (s : Station) : Prop where
  ok : (dial s).Ok
  source : (cmd s).kit.source (cmd s).job (dial s).g = (dial s).source
  metric (x : V 4) : rad (sp x) < 0.130 → Reduced.decode ((Scope.u s).uncurry x) = (dial s).g x
  periodic : Function.Periodic (Scope.u s) cal.P

variable [ReadingAPI]

section
omit [Annual] [Program] [Built] [Stock] [BuiltOK] [WriterOK] [ColorsOK] [StockOK] [BootPlanOK]
  [ColorsGloss] [BootStrong] [BootSpecs]

variable [UIdx] (s : Station) (g : Gate)

def gateTime := Colors.mark s g 0 0

structure Writing : Prop where
  shines : Shine s
  lit : Lit s g
  center : Colors.mark s g 0 = (dial s).path (gateTime s g)
  setup : (dial s).SetUp (gateTime s g) (pod s g) (lamp g)

variable {s g}

omit [ReadingAPI] in
lemma writing (h : Shine s) (l : Lit s g)
    (hm : Colors.mark s g 0 = (Colors.sample s).gate g)
    (hr : rad (sp (Colors.mark s g 0)) < 0.130)
    (hf : Colors.frame s g = (Colors.sample s).frame g) (hw : g.kind = .write) :
    Writing s g := by
  let d := dial s
  let t := d.z (.gateTime g)
  change _ = Hb.gateAt d.g d.z ((cmd s).kit.source (cmd s).job d.g) g at hm
  change _ = Hb.gateFrame d.g d.z ((cmd s).kit.source (cmd s).job d.g) g at hf
  rw [h.source, Hb.gateAt, ite_eq_left hw] at hm
  rw [h.source, Hb.gateFrame] at hf
  rw [Hb.gateAt, ite_eq_left hw, ite_eq_left hw] at hf
  have e : gateTime s g = t := (congrFun hm 0).trans rfl
  refine ⟨h, l, by rw [e]; exact hm, h.ok, l.toFit, ?_, ?_, ?_⟩
  · exact (gateKey_isSome _).trans (decide_eq_true hw)
  · rw [e]
    exact (h.metric _ hr).trans (congrArg d.g hm)
  · rw [e]; exact ⟨_, hf⟩

def AudiblePort (s : Station) (t : ℝ) (L : Mat 2 10) (c : ℝ) : Prop :=
  let slot := Colors.slot turf s t
  let u := (Scope.u s).uncurry (slot.pt t)
  let G := mat (Reduced.body u)
  ∀ v, Reduced.sC u (wav G slot.ray.2) *ᵥ v = 0 →
    L *ᵥ v = c • ((EAlg.screen (slot.screen G) * Reduced.lift u) *ᵥ v)

lemma Writing.heard (h : Writing s g) {k : ℤ} {L : Mat 2 10} {c : ℝ}
    (ha : AudiblePort s (gateTime s g + cal.time k) L c) :
    (dial s).Heard (gateTime s g) (pod s g) L c := by
  have a : Colors.slot turf s (gateTime s g + cal.time k) = (dial s).w (gateTime s g) :=
    h.shines.ok.aligned.periodic.int_mul k _
  have b : (Scope.u s).uncurry (((dial s).w (gateTime s g)).pt (gateTime s g + cal.time k)) =
      (pod s g).u := by
    change _ = (Scope.u s).uncurry (Colors.mark s g 0)
    rw [h.center, ← h.shines.ok.pt, Slot.pt, Slot.pt]
    simp only [Ground.uncurry, sp_tx, tx_zero]
    exact congrFun (h.shines.periodic.int_mul k _) _
  unfold AudiblePort at ha
  dsimp only at ha
  rw [a, b] at ha
  exact ha
end

variable [AnnualOK] [AnnualExec] [Ribbons] [RibbonsOK] [ColorsTrace] [Low.Playback]
  [Play.Plant] [CurvatureAPI] [InstantAPI] [Port] [Bridge.RedRead] [PortOK]
  [ColorsExec] [TicketAccess] [Quad.KernelOK]

theorem axisOK_of_shine (shines : ∀ {q : Hy Req}, IsTiny q → Ev (Shine (Stab.factory q))) :
    AxisOK where
  bound := bound
  comp := compAxis
  write := by
    intro _ i hi
    let s : Hy Station := ticket (cal.labelStack i)
    let k : Hy ℤ := cal.write i
    let τ : Hy ℝ := Low.origin i - cal.time k
    refine ⟨(dial s).U τ, .of_forall (Dial.orth ..), ?_⟩
    intro l h
    let g : Hy Gate := jobGate i l
    have hs := Nice.tiny hi.plate.live.tiny
    have hw : Ev (Writing s g) := filter_all _ =>
      writing ¡(shines hi.plate.live.tiny) ¡(hs.lit h.gate_mem)
        ((¡ColorsTrace.mark_eq) _ _) ((¡hs.color.timing.rad_mark) _ ¡h.gate_mem 0)
        (congrFun ((¡ColorsTrace.frame_eq) s) _) ¡h.kind
    have axis : Ev ((lamp g).axis = some l.a) :=
      gateKey_writeGate.mono fun h => h _ _
    filter_upwards [hw, axis, PortOK.see h, Play.Plant.rates,
      RibbonsOK.clean_mark, ColorsOK.mark_echo s g k]
      with _ hw a ha r cm em
    dsimp only
    intro v z hv hz

    have e : Ribbons.mark g (cal.write i) 0 = gateTime s g + cal.time k := by
      rw [cm, Calendar.label, Calendar.macroOfCycle, Calendar.stackOfCycle_write]
      exact congrFun em 0
    rw [e] at ha ⊢
    have t : Low.origin i - (gateTime s g + cal.time k) = τ - gateTime s g := by
      rw [add_comm, ← sub_sub]
    rw [Bridge.proj, t, r, hw.lit.kick]
    exact hw.setup.output (hw.heard ha) τ (strong g) a hv hz

theorem axisOK [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stage] [Gear.Climate]
    [CoreSeed] [Channel] [Fork] [CoreSeedOK] [ChannelOK] [StockParams]
    [DeviceOK] [SurfaceChannel] [TransmissionChannel] : AxisOK := by
  apply axisOK_of_shine
  intro q h
  filter_upwards [TransmissionChannel.ticket h, SurfaceChannel.ticket h,
    (StockParams.ticket q h).period, cal_P]
    with _ t s hp cp
  let x := Stab.factory q
  let d := dial x
  have a := t.duet.story
  have per : Scope.P x = cal.P := hp.trans cp.symm
  have align : Aligned d.P d.g d.r d.w := by
    change Aligned cal.P _ _ _
    rw [← per]; exact a.aligned
  have src : (cmd x).kit.source (cmd x).job d.g = d.source :=
    t.stereo.source_actual.trans a.seam.symm
  refine ⟨⟨align, ?_⟩, src, fun x h => (s.i x (h.le.trans (by norm_num))).symm, per ▸ s.per_u⟩
  have f : Hb.FramesOK (cmd x).job d.g d.z d.source := by
    rw [← src]
    exact t.stereo.actual.valid.frames
  exact f.seed.2.pos (align.facts.red.facts.lives d.start).finish.1.sliced f.seed.1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Iris.makeAxis SmoothBranching.CPU.Iris.axisOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Iris
