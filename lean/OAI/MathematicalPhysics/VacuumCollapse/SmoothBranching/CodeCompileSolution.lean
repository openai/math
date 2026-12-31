module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile.State
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeCodec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodePeriodExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Exec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ModelRuntime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecArithmetic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Solving spectral feedback and predicting writes

Cf Vk.

First construct the `Codec`: each coefficient is the decoder coefficient
from the `script` at that editor. The program counter (port/time)
runs within the reading window of that write.

* Bounds, reader polynomiality, leading at zero.
* Execution.
* When the spectral machine runs on course, its ending-terminal
  signals agree through high cost with the differential formula
  given by this codec, applied to the payload.

Then close the Picard solver (`engine`) in the space of spectral arrays,
using the linear inversion and logic estimates in State. We can do this
in the presence of a source at every slot. The resulting unsourced solve
is on course; in particular the disabled slots clear, and the payload
formula applies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section
section
namespace CPU.Spec
open Ultra Param

/-! ## Table sensitivity to readers

An arc polynomial whose values are bounded tables also has bounded table
coefficients. This retains all chart derivatives in the shell cost at once.
-/

namespace TableOK

variable [Scale] [Shell.Laws] {k : Hy ℕ} {a : Hy ℝ}

open Finset

lemma coeff {f : Hy (ℝ → Table)} (p : APoly f)
    (hf : ∀ t : Hy ℝ, Arc t → TableOK k a (f t))
    {i : Hy ℕ} (si : Std YY i) :
    TableOK k a (apCoeff f i) := by
  obtain ⟨d, sd, h⟩ := p.degree
  refine TableOK.congr ?_ (h.mono fun h => (h.coeff i).symm)
  refine TableOK.sum ?_ fun j hj => ?_
  · exact (sd.map (fun n => ((range (n+1)).card : ℝ))).level_bound.mono level_le_sub
  have sj := sd.of_le (hj.mono fun e => Nat.lt_succ_iff.mp (mem_range.mp e))
  have b := hf _ (hj.mono fun e => ArcPoly.node_mem e)
  have s : Std YY ‖(ArcPoly.coeffWt d j i : ℂ)‖ :=
    by ustd [sd, sj, si]
  have e : ‖(ArcPoly.coeffWt d j i : ℂ)‖ ≲[CPU.sub] hh^(0:ℝ) :=
    by simpa only [Real.rpow_zero] using s.level_bound.mono level_le_sub
  simpa only [add_zero, Complex.coe_smul] using b.smul e

lemma arc_diff {f : Hy (ℝ → Table)} (p : APoly f)
    (hf : ∀ t : Hy ℝ, Arc t → TableOK k a (f t))
    {t b : Hy ℝ} (ht : Arc t) (hb : t ≲[CPU.sub] hh^b) :
    TableOK k (a+b) (f t - f 0) := by
  obtain ⟨d, sd, h⟩ := p.degree
  have eq : Ev (f t - f 0 = ∑ j ∈ range d, t^(j+1) • apCoeff f (j+1)) := by
    filter_upwards [h, ht] with _ h ht
    rw [h.eq_sum t ht, sum_range_succ', pow_zero, one_smul, h.coeff_zero, add_sub_cancel_right]
  refine TableOK.congr ?_ (eq.mono Eq.symm)
  refine TableOK.sum ?_ fun j hj => ?_
  · exact (sd.map (fun n => ((range n).card : ℝ))).level_bound.mono level_le_sub
  have w : ‖((t^(j+1) : ℝ) : ℂ)‖ ≲[CPU.sub] hh^b := by
    refine Budget.Bound.trans (.of_abs_le ?_) hb
    filter_upwards [ht] with _ ht
    rw [abs_norm, Complex.norm_real, Real.norm_eq_abs, abs_pow, pow_succ]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
  simpa only [Complex.coe_smul] using
    (coeff p hf (sd.of_le (hj.mono fun e => mem_range.mp e))).smul w

lemma sensitivity {f : Hy (Fld → Table)} (ok : Scale.Ok) (p : ReadPoly f)
    (hf : ∀ m : Hy Fld, ReadCost 0 m → TableOK k a (f m))
    {m : Hy Fld} {b : Hy ℝ} (hm : ReadCost b m) (hb : Ev (0 ≤ b)) :
    TableOK k (a+b) (f m - f 0) := by
  obtain ⟨u, hu, e⟩ := hm.factor ok
  have arc : Arc (hh^b) := by
    filter_upwards [hb, ok.pos, ok.lt_one] with _ hb pos lt
    rw [abs_of_pos (Real.rpow_pos_of_pos pos b)]
    exact Real.rpow_le_one pos.le lt.le hb
  refine (arc_diff (p.ray hu)
    (fun _ ht => hf _ (hu.smul_unit (ht.bound _))) arc .rfl).congr ?_
  filter_upwards [e] with _ e
  rw [zero_smul, e]

end TableOK
end CPU.Spec
end

section
namespace Code.Compile
open scoped FilterAll Ultra.LocalTools Ultra.UPar

open CPU Ultra Param Cal CPU.Spec

attribute [local instance] hardware writer pacing hardwareOK writerOK pacingOK wireOK

variable [Press] [Device]

/-! ## Scripts with local reading -/

section
variable [Cabinet] [Pilot]

def Block.article [UIdx] (b : Block) (f : Tick) (m : Fld) :=
  b.script f (cal.h f.y • m)

/-- Our predictor uses reading centered at this write. -/
@[instance_reducible] def predictor [DecoderData] : Codec where
  decode k l i j m :=
    DecoderData.decode ((editor k l i j).article (task k) m) (task k).y

end

attribute [local instance] predictor

section

variable [Scale] {w : Hy Wire} {i : Hy ℤ} {y z : Hy ℕ}

omit [Scale] [Device] in
lemma logic_blind [PressOK] (hw : Ev (w ∈ layout.wires))
    (he : Ev w.dst.gate.Emits) : Ev (layout.sensed w.dst = false) := by
  filter_upwards [BuiltOK.valid, hw, he] with _ v hw he
  have hb : ¬ layout.dark w.dst.gate :=
    fun e => he (v.write_of_dark ((layout.mem_terms).mp (v.dst hw)) e)
  simp [Layout.sensed, Bool.eq_false_iff.mpr hb]

variable [DeviceOK] [PressOK]

section
variable [ReaderAPI]

omit [PressOK] [Press] [DeviceOK] in
lemma wire_read_cost (tr : AliveYear y) {t u : Hy ℝ} (hz : AliveYear z)
    {m : Hy Fld} (hm : ReadCost 0 m) :
    ReadCost 0 (wireRead (cal.h y) t u (cal.h z • m)) := by
  have hm' : ReadCost 1 (cal.h z • m) := hm.smul_to hz.ok
    (by simpa using hz.same.1.mono level_le_sub)
  rw [show (0 : Hy ℝ) = (fun [UIdx] => 1-1) by simp]
  exact cutRead_cost tr.ok (.of_forall (cal.h_pos _))
    ⟨tr.same.1.mono level_le_sub, tr.same.2.mono level_le_sub⟩
    (fun x _ => hm' x)

lemma wire_read_arc (h : Send w i y) (hz : AliveYear z)
    {m : Hy (ℝ → Fld)} (hm : ReadArc m) :
    ReadArc (fun t => wireReader w i y (cal.h z • m t)) :=
  ⟨((APoly.const _).smul hm.1).map _, fun t ht => wire_read_cost h.emits.nextY hz (hm.2 t ht)⟩

end

variable [Cabinet] [Pilot] [Shapes] [CabinetOK]

lemma sharp_zero : Sharp 0 where
  unit h _ := by
    simpa only [patch, map_zero] using CabinetOK.unit h.sends ReadCost.zero
  approx h he := by
    uswap CabinetOK.ordinary h.sends (logic_blind h.mem he)
    filter_upwards [h.at_arrival] with _ hj
    rw [hj, patch, map_zero]

variable [ReaderAPI]

lemma mild_read (hz : AliveYear z) {m : Hy Fld} (hm : ReadCost 0 m) :
    Mild (cal.h z • m) where
  unit h _ := CabinetOK.unit h.sends (wire_read_cost h.sends.emits.nextY hz hm)

variable {f : Hy Tick} {b : Hy Block}

lemma Showing.arc (h : Showing f b) {m : Hy (ℝ → Fld)} (hm : ReadArc m) :
    Decoder.ArcOK (fun t => b.article f (m t)) where
  tag _ _ _ := APoly.const _
  table o ho c _ a _ p _ := by
    have hs := h.sends ho
    have ha := CabinetOK.poly hs _ (wire_read_arc hs h.step.year hm)
    refine (((ha.apply c).apply a).apply p).congr (fun t _ => ?_)
    filter_upwards [ho] with _ ho
    rw [Block.article, b.table_script _ _ ho]
    rfl

end

omit [Press] in
lemma editor_term [UIdx] (k l i j) :
    (task k).port (editor k l i j).exit (editor k l i j).slot = endingTerm k l i j := by
  rfl

theorem predictorOK [DeviceOK] [PressOK] [Cabinet] [Pilot] [PilotOK] [Shapes] [ShapesOK]
    [CabinetOK] [ReaderAPI] [DecoderData] [DecoderAPI] [DecoderExec] : CodecOK where
  entry {_ k l} h i j c hc a b ha hb := by
    have g := editing h i j
    refine ⟨fun hm => (g.decode (mild_read h.1 hm)).bound c hc a b ha hb,
      fun m hm => decode_apoly _ (g.arc hm) c hc a b ha hb,
      ?_⟩
    have e := (g.decode sharp_zero.toMild).leading (g.calibrated sharp_zero) c hc a b ha hb
    refine Budget.Bound.trans (.of_ev_eq ?_) e
    refine .of_forall ?_
    intro
    let u := editor k l i j
    let f := task k
    change ‖decode (u.article f 0) f.y c a b - _‖ =
      ‖decode (u.script f 0) f.y c a b - if _ then tag (f.time u.exit) (f.port u.exit u.slot) c else 0‖
    rw [Block.article, smul_zero, editor_time k, editor_term]

/-! ## Nesting of reading -/

section
variable [Pilot] [Cabinet] [PressOK] [DeviceOK] [Scale]
variable {k : Hy ℤ} {l : Hy Lane} {f : Hy Tick} {b : Hy Block}

theorem Showing.nest (h : Showing f b) {s u : Hy ℤ}
    (window : Ev (∀ p ∈ Decoder.ports,
      s ≤ f.time (b.label p) ∧ f.time (b.label p) ≤ u)) (n : Hy Fld) :
    Ev (b.article f (writeRead (cal.h f.y) (cal.time s) (cal.time u) n) =
        b.script f n) := by
  have arr : Ev (∀ o ∈ Decoder.ops,
      CPU.arrive (b.link f o) (f.time (b.node o.src)) f.y = f.time (b.label o.dst)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ho => h.arrive ho
  filter_upwards [arr, window] with _ arr window
  unfold Block.article Block.script
  congr 1
  funext o
  split
  · rename_i ho
    have lo : s ≤ f.time (b.node o.src) :=
      (window _ ((Decoder.some_mem (o.src, 0)).mpr (Decoder.src_mem ho))).1
    have hi := (window _ (Decoder.dst_mem ho)).2
    unfold Spec.patch wireReader
    rw [b.next_link, arr o ho, wireRead_writeRead (cal.h_pos _).ne'
      (cal.time_strictMono.monotone lo) (cal.time_strictMono.monotone hi)]
  · rfl

def reading [UIdx] (k : ℤ) (l : Lane) (n : Fld) :=
  writeRead (cal.h (cal.yearOfStack k)) (cal.time (readBeg k l)) (cal.time (cal.write k)) n

lemma editor_nest (h : Job k l) (i j : Hy (Fin 4)) (n : Hy Fld) :
    Ev ((editor k l i j).article (task k) (reading k l n) =
      (editor k l i j).script (task k) n) :=
  (editing h i j).nest
    (filter_all _ => (¡editor_window) _ _ _ _) n

end

/-! ## Prediction -/

section
variable [Scale] [Mailbox] [Shapes] [Reference] [StoryOK]

abbrev Block.bits [UIdx] (b : Block) (f : Tick) :=
  Reference.bits f.y (story b.p) f.t b.track

variable {k : Hy ℤ} {l : Hy Lane}

lemma Showing.fit {f : Hy Tick} {b : Hy Block} (h : Showing f b) :
    Ev (BitsFit f.y (b.bits f)) :=
  (StoryOK.valid h.step.year h.pr).mono fun v => v.reference.fit _ (board.track_mem b)

lemma dither_job (h : Job k l) (i j : Hy (Fin 4)) :
    Ev (Press.shape.Good grid (task k).y (cal.h (task k).y ^ (40 * (A:ℝ)))
      (payload k l i j) ((editor k l i j).bits (task k))) := by
  filter_upwards [StoryOK.valid h.1 (editing h i j).pr] with _ v
  rw [← request_payload]
  exact v.printTick

variable [DeviceOK] [PressOK] [ShapesOK] [Pilot] [PilotOK] [Cabinet] [KernelsAPI]
variable [SpecTheory] [StampAPI] [DecoderData] [DecoderAPI] [MailOK]

theorem Course.agrees {n : Hy Fld} {x : Hy Arr} (hx : Course n x)
    (h : Job k l) (i j : Hy (Fin 4)) :
    SignalOK (10 * (A:ℝ))
      (x (cal.ending k l) (endingTerm k l i j)
        - decoded k l i j (reading k l n) (payload k l i j)) := by
  let f : Hy Tick := task k
  let b : Hy Block := editor k l i j
  let d : Hy Decoder := b.script f n
  have g : Showing f b := editing h i j
  have req := MailOK.request h i j
  have dec := g.decode hx.sharp.toMild
  intro c hc
  have : Fact Scale.Ok := ⟨h.1.ok⟩
  have hd : Band 0 (diffRead f.y (payload k l i j) (decode d f.y c)) :=
    req.diffRead_band h.1 fun a b ha hb => by
      simp only [Real.rpow_zero]
      exact dec.bound c hc a b ha hb
  have out := (hx.pin g.exit b.slot c hc).sub hd
  have near := dec.accurate (g.calibrated hx.sharp) req g.fit
    PressOK.std_shape PressOK.order (dither_job h i j) (hx.start g (.of_forall rfl)) c hc
  have better : Band (10 * (A:ℝ))
      (f.pins b.exit x b.slot c - diffRead f.y (payload k l i j) (decode d f.y c)) := by
    refine { out with bound := fun q => ?_ }
    refine Budget.Bound.trans (.of_ev_eq ?_) ((near q).trans (h.1.ok.rpow_le (by upar)))
    filter_upwards [g.run hx.toTest] with _ e
    rw [e]
    rfl
  uswap better
  filter_upwards [editor_nest h i j n] with _ e
  rw [Tick.pins, editor_time k, editor_term]
  change _ = _ - diffRead f.y _ (decode (b.article f (reading k l n)) f.y c)
  rw [e]

end

/-! ## Execution -/

section
open Feas

namespace Visible
variable [Session]
variable {W : Work} {f : Var Tick} {b : Hy Block} {orig : Var ℤ} {bank : Hy Bool}
  (h : Visible W f b bank orig)
include h

lemma delta [PeriodExec] {p : Hy Decoder.Port} (hp : Ev (p ∈ Decoder.ports)) :
    Comp (plan .low) W (cal.time (f.time (b.label p)) - cal.time orig) := by
  simpa only [Calendar.time, ← sub_mul] using (h.offset hp).mul PeriodExec.period

variable [DeviceOK] [PressOK]

lemma tags [Pilot] [PilotExec] {p : Hy Decoder.Port} (hp : Ev (p ∈ Decoder.ports))
    (c : Hy Chan) :
    Comp (plan .low) W (f.tags (b.label p) (b.input p) c) := by
  let t : Hy Terminal := ⟨pin bank (b.label p), b.input p⟩
  have eq : Here W (f.port (b.label p) (b.input p) = t) :=
    (h.fixed_gate _).map (congrArg (fun g => Terminal.mk g _))
  by_cases ht : Ev (t ∈ layout.terms)
  · refine (PilotExec.comp_tag Precision.low_enabled (h.plate hp) ht (Here.of ?_) c).congr ?_
    · intro _ a
      filter_upwards [((h.showAt a).slot hp).regular, eq.ev a] with _ r e
      rw [← e]
      exact ⟨_, rfl, r.active⟩
    · exact eq.map fun e => congrArg (fun t => tag _ t c) e.symm
  · refine Comp.zero.congr (Here.of ?_)
    intro _ a
    apply False.elim
    exact ht (filter_all _ => (¡(eq.ev a)) ▸ ¡(((h.showAt a).slot hp).port (b.input p)))

variable [PeriodExec] [ReaderExecAPI] [ReaderAPI]
variable {m : Var Fld} (hm : ReadExec .low W (cal.time orig) m)
include hm

omit [PressOK] in
lemma cut {p q : Hy Decoder.Port} (hp : Ev (p ∈ Decoder.ports)) (hq : Ev (q ∈ Decoder.ports)) :
    ReadExec .low W (cal.time (f.time (b.label p)))
      (wireRead (cal.h f.y) (cal.time (f.time (b.label p)))
        (cal.time (f.time (b.label q))) (cal.h f.y • m)) := by
  have wave [Point] (a : Active W) : Ev (0 < cal.h f.y) ∧ cal.h f.y ≐[sub] hh :=
    let s := (h.year.alive a).same
    ⟨.of_forall (cal.h_pos _), s.1.mono level_le_sub, s.2.mono level_le_sub⟩
  have cw := h.year.wavelength (p := .low)
  have cm := hm.comp.smul cw
  refine ⟨(ReadComp.cut true cw wave (h.delta hp) (h.delta hq)
    (fun _ e x hx _ => cm e x hx)).rebase (h.delta hp), ?_⟩
  intro _ a
  exact wire_read_cost (h.year.alive a) (h.year.alive a) (hm.unit a)

variable [Pilot] [PilotExec] [Cabinet] [CabinetExec]

lemma access : Decoder.Access W (b.article f m) where
  tag s c _ := h.tags (p := some (.d 0, s))
    (.of_forall ((Decoder.some_mem _).mpr ((Decoder.d_mem 0).mpr (Nat.zero_le _)))) c
  table o ho c _ i _ p _ U hU v hv hr := by
    have hs : Ev (some (o.src, (0 : Fin 4)) ∈ Decoder.ports) :=
      ho.mono fun e => (Decoder.some_mem _).mpr (Decoder.src_mem e)
    obtain ⟨w, eq⟩ := h.fixed_link o
    let t : Var ℤ := f.time (b.node o.src)
    have send [Point] (a : Active W) : Send w t f.y := by
      uswap (h.showAt a).sends ho
      exact eq.ev a
    let read : Var Fld := wireRead (cal.h f.y) (cal.time t)
      (cal.time (f.time (b.label o.dst))) (cal.h f.y • m)
    have rd : ReadExec .low W (cal.time t) read := h.cut hm hs (ho.mono Decoder.dst_mem)
    have table : Here W (instr t w read = (b.article f m).table o) := by
      refine Here.of fun a => ?_
      filter_upwards [eq.ev a, ho, (h.showAt a).arrive ho] with _ e ho arr
      rw [← e, Block.article, b.table_script _ _ ho, patch, wireReader, b.next_link, arr]
    obtain ⟨v1,v2⟩ := CabinetExec.comp h.year (h.plate hs) send rd c i p hU v hv hr
    exact ⟨v1.congr ((table.mono hU).map (congrArg (fun x : Table => (x c i p).1 v))),
      v2.congr ((table.mono hU).map (congrArg (fun x : Table => (x c i p).2 v)))⟩

end Visible

theorem predictorExec [DeviceOK] [PressOK] [Cabinet] [Pilot] [PilotOK] [Shapes] [CabinetOK]
    [ReaderAPI] [DecoderData] [DecoderExec] [PeriodExec] [ReaderExecAPI] [PilotExec]
    [CabinetExec] : CodecExec where
  comp {_ W k _ _} h l hl i j m hm c hc a s ha hs := by
    obtain ⟨b,eq,hv⟩ := visible_editor h hl i j
    have ok [Point] (v : Active W) : Decoder.OK (b.article (task k) m) :=
      (hv.showAt v).ok (mild_read (h.year.alive v) (hm.unit v))
    refine (decode_comp h.year.alive h.year.wavelength ok (hv.access hm) c hc a s ha hs).congr ?_
    exact eq.map fun e => congrArg (fun b : Block => decode (b.article _ _) _ _ _ _) e.symm

end

/-! ## Bounds on tape detect bounds in arrays -/

section
variable [UIdx]

/-- Nothing off Γ. -/
def Bare (x : Arr) :=
  ∀ i t, (¬Γ t.gate i) → x i t = 0

lemma Bare.add {x y} (h : Bare x) (j : Bare y) : Bare (x+y) :=
  fun i t e => by simp only [Pi.add_apply, h _ _ e, j _ _ e, add_zero]

lemma Bare.paste (x) : Bare (paste x 0) := fun _ _ h => ite_eq_right h

end

section
variable {c : Hy ℝ} {x y : Hy Arr}

lemma paste_ball (hx : ArrBall c x) (hy : ArrBall c y) : ArrBall c (paste x y) := by
  refine Scaled.mk (fun i hi t ht => ?_)
  by_cases g : Ev (Γ t.gate i)
  · uswap hx.now i hi t ht
    exact g.mono fun g => (ite_eq_left g).symm
  · uswap hy.now i hi t ht
    exact (ev_not.mpr g).mono fun g => (ite_eq_right g).symm

variable [DeviceOK]

lemma tape_ball (b : Ev (Bare x))
    (hx : ∀ [Scale] [Fact Scale.Ok], Low c x) : ArrBall c x := by
  refine Scaled.mk (fun i hi t _ => ?_)
  have : Fact Scale.Ok := ⟨hi.ok⟩
  by_cases hg : Ev (Γ t.gate i)
  · obtain ⟨f,p,k,h,eg,ei⟩ := cell_of hi hg
    uswap hx h.sheet k h.track t.slot
    filter_upwards [eg, ei] with _ eg ei
    rw [ei, Tick.pins, Tick.port, ← eg]; rfl
  · uswap show SignalOK c 0 from .zero
    exact filter_all _ => ((¡b) _ _ ¡(ev_not.mpr hg)).symm

variable [PressOK]

lemma Slot.ball [Scale] {f : Hy Tick} {l : Hy Label} (h : Slot f l)
    (hx : ArrBall c x) (s : Hy (Fin 4)) :
    SignalOK c (f.pins l x s) :=
  hx.now _ h.alive _ (h.port s)

lemma low [Scale] (hx : ArrBall c x) : Low c x :=
  fun _ _ hf _ ht => (hf.cell ht).ball hx

variable [Mailbox] [Pilot] [PilotOK] [Shapes] [Reference] [StoryOK] [SpecTheory]

lemma basis_ball : ArrBall 0 basis :=
  tape_ball (.of_forall (fun _ _ h => put_off _ h))
    (fun hf => (hf.voice 0).unit)

lemma roll_ball (r : Roll) (hx : ArrBall c x) : ArrBall c (roll r x) :=
  tape_ball (.of_forall (fun _ _ h => roll_off _ _ h))
    (fun hf => (low hx).roll_quiet r hf)

end

/-! ## Solver maps -/

section
variable [Cabinet] [Mailbox] [Pilot] [Shapes] [Reference]
variable [UIdx]

/-- Extend tape deviations to the full machine. -/
def project (n : Fld) (d x : Arr) := fill n d (basis + x)

/-- Tape right hand side minus basis and linear part. -/
def reduced (n : Fld) (d x : Arr) :=
  paste (update n (project n d x) + d - (basis + R x)) 0

/-- The fixed point iteration (on tape, zero elsewhere). -/
def advance (n : Fld) (d x : Arr) :=
  reduced n d x + N (reduced n d x)

lemma bare_advance (n d x) : Bare (advance n d x) :=
  (Bare.paste _).add (fun _ _ h => roll_off _ _ h)

lemma residual (hc : board.Valid) (n d x) :
    project n d x - (update n (project n d x) + d) =
      paste (x - R x - reduced n d x) 0 := by
  funext i t
  rw [paste]
  split
  next h =>
    have e : project n d x i t = (basis + x) i t := fill_at hc _ _ _ h
    simp only [reduced, paste, Pi.sub_apply, ite_eq_left h, e, Pi.add_apply]
    abel
  next h =>
    exact sub_eq_zero.mpr (fill_update hc _ _ _ h)

end

section
variable [DeviceOK] [PressOK]
variable [Mailbox] [Pilot] [Shapes] [Reference]
variable {x z : Hy Arr} {c : Hy ℝ}

section
variable [PilotOK] [StoryOK] [SpecTheory]

/-- The residual from approximate inversion. -/
lemma invert_ball (hz : ArrBall 0 z) (hc : Std YY c) :
    ArrBall c (N z - R (z + N z)) := by
  refine tape_ball (.of_forall ?_)
    (fun hf => hf.invert (fun _ hg => low hz hg.sheet) hc)
  intro _ _ _ e
  exact sub_eq_zero.mpr ((roll_off _ _ e).trans (roll_off _ _ e).symm)

end

variable [Scale] [Cabinet]
variable {n : Hy Fld} {d : Hy Arr}

lemma try_project (hn : Sharp n) (hx : ArrBall small x) (hp : ArrBall 0 (project n 0 x)) :
    Try n x (project n 0 x) where
  sharp := hn
  wired := board_valid.mono fun hc => wired_fill hc _ _
  pin h := h.ball hp
  low := low hx
  same hf _ ht _ := filter_all _ => (fill_at ¡board_valid _ _ _ ¡((hf.cell ht).gamma)).symm

lemma step_project (h : Try n x (project n 0 x))
    (lip : ArrBall better (reduced n d x - reduced n 0 x)) :
    StepTest n x (project n 0 x) (reduced n d x) := by
  refine ⟨h, fun _ _ hf => (low lip hf).congr ?_⟩
  intro t ht s
  filter_upwards [(hf.cell ht).gamma] with _ g
  rw [reduced.eq_1 n 0, add_zero]
  simp only [Tick.pins, Pi.sub_apply, paste]
  rw [ite_eq_left (by exact g)]

end

/-! ## Solver maps respect paths -/

section

structure InputCurve [Scale] (c : Hy ℝ) (n : Hy (ℝ → Fld)) : Prop where
  alive : Alive c
  valid : ∀ t : Hy ℝ, Lim t → ValidN (n t)
  path : ChPath c n

omit [Press] in
lemma InputCurve.const [Scale] {c : Hy ℝ} (hc : Alive c) {n : Hy Fld} (hn : ValidN n) :
    InputCurve c (fun _ => n) :=
  ⟨hc, fun _ _ => hn, ChPath.const (by upar) hn.1⟩

structure Curve [Scale] (c : Hy ℝ) (x : Hy (ℝ → Arr)) : Prop where
  alive : Alive c
  ball : ∀ t : Hy ℝ, Lim t → ArrBall 0 (x t)
  path : ArrPath c x

variable [Cabinet] [RuntimeAPI]

section
variable {n : Hy Fld} {d x y : Hy Arr}
variable (hn : ValidN n) (hd : ArrBall 0 d) (hx : ArrBall 0 x)
include hn hd hx
variable [DeviceOK] [PressOK] [Pilot] [Shapes] [CabinetOK] [ScanAPI] [SpecTheory]

omit [RuntimeAPI] in
lemma overwrite_ball (hy : ArrBall 0 y) : ArrBall 0 (overwrite n d x y) :=
  paste_ball hx ((update_ok hn hy).add hd)

lemma fill_ball : ArrBall 0 (fill n d x) :=
  arr_sound.iterate_mem _ (fun _ => overwrite_ball hn hd hx)
    .zero _ std_depth

variable [Mailbox] [Reference] [PilotOK] [StoryOK]

lemma project_ball : ArrBall 0 (project n d x) :=
  fill_ball hn hd (basis_ball.add hx)

lemma reduced_ball : ArrBall 0 (reduced n d x) := by
  have out := update_ok hn (project_ball hn hd hx)
  exact paste_ball ((out.add hd).sub (basis_ball.add (roll_ball _ hx))) .zero

end

variable [Scale] {c : Hy ℝ}
variable {n : Hy (ℝ → Fld)} {x y d : Hy (ℝ → Arr)}

namespace Curve

lemma const (hc : Alive c) {z : Hy Arr} (hz : ArrBall 0 z) : Curve c (fun _ => z) :=
  ⟨hc, fun _ _ => hz, arr_sound.const hc (.const 0) hz⟩

lemma zero (hc : Alive c) : Curve c 0 := const hc .zero

lemma add (h : Curve c x) (g : Curve c y) : Curve c (x+y) :=
  ⟨h.alive, fun t ht => arr_sound.add (.const _) (h.ball t ht) (g.ball t ht),
    arr_sound.path_add h.alive h.path g.path⟩

lemma sub (h : Curve c x) (g : Curve c y) : Curve c (x-y) :=
  ⟨h.alive, fun t ht => arr_sound.sub (.const _) (h.ball t ht) (g.ball t ht),
    arr_sound.path_sub h.alive h.path g.path⟩

omit [RuntimeAPI] [Cabinet] in
lemma paste (h : Curve c x) (g : Curve c y) : Curve c (fun t => paste (x t) (y t)) where
  alive := h.alive
  ball t ht := paste_ball (h.ball t ht) (g.ball t ht)
  path i hi z r hr a ha q := by
    by_cases e : Ev (Γ r.gate i)
    · uswap h.path i hi z r hr a ha q
      filter_upwards [e] with _ e; simp [Compile.paste, e]
    · uswap g.path i hi z r hr a ha q
      filter_upwards [ev_not.mpr e] with _ e; simp [Compile.paste, e]

section
variable [DeviceOK] [PressOK] [Pilot] [Shapes] [CabinetOK] [ScanAPI] [SpecTheory]

lemma update (hn : InputCurve c n) (h : Curve c x) : Curve c (fun t => update (n t) (x t)) :=
  ⟨h.alive, fun t ht => update_ok (hn.valid t ht) (h.ball t ht),
    update_path h.alive hn.valid hn.path h.ball h.path⟩

lemma fill (hn : InputCurve c n) (hd : Curve c d) (h : Curve c x) :
    Curve c (fun t => fill (n t) (d t) (x t)) where
  alive := h.alive
  ball t ht := fill_ball (hn.valid t ht) (hd.ball t ht) (h.ball t ht)
  path := by
    have z := zero h.alive
    refine arr_sound.iterate_path (fun t => overwrite (n t) (d t) (x t))
      (fun t ht _ => overwrite_ball (hn.valid t ht) (hd.ball t ht) (h.ball t ht))
      (fun y hy yp => ?_) _ z.ball z.path _ std_depth
    exact (h.paste ((update hn ⟨h.alive,hy,yp⟩).add hd)).path

end

omit [RuntimeAPI] [Cabinet] [Press] [Device] in
/-- A regular family of spectra automatically has spectral
control even on taking finite differences. -/
lemma test_band [Fact Scale.Ok] [Band.Laws]
    {f : Hy (ℝ → Spec1)} (hf : ∀ t : Hy ℝ, Lim t → Band 0 (f t))
    (hp : ∀ q : Hy ℝ, CPU.Regular (fun t => f t q))
    {u : Hy FDTest} (hu : FDTest.OK u) :
    Band u.cost (u.onPath f) := by
  have coarse : Band 0 (u.onPath f) := by
    simp only [FDTest.formula]
    refine Band.sum ?_ (fun j hj => ?_)
    · simp only [Finset.card_range]
      exact (hu.n.map (fun n => ((n+1:ℕ):ℝ))).level_bound.mono level_le_sub
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hj
    have b := hf _ (hu.pt hj)
    have w := hu.weight (hu.n.of_le hj)
    simpa only [Complex.coe_smul] using b.smul₀
      ((w.map (fun r => ‖(r:ℂ)‖)).level_bound.mono level_le_sub)
  refine { coarse with bound := fun q => ?_ }
  simpa only [zero_add, FDTest.apply] using
    ((hp q).sharpen (.const 0) (fun t ht => (hf t ht).bound q)).test hu

omit [RuntimeAPI] [Cabinet] in
lemma test [Band.Laws] (h : Curve c x) {u : Hy FDTest} (hu : FDTest.OK u)
    {i : Hy ℤ} (hi : AliveCycle i) (z : Zone c (cal.time i))
    {t : Hy Terminal} (ht : Ev (t ∈ layout.terms)) :
    SignalOK u.cost (u.onPath x i t) := by
  intro a ha
  have : Fact Scale.Ok := ⟨hi.ok⟩
  simpa only [FDTest.apply] using test_band
    (fun s hs => (h.ball s hs).now i hi t ht a ha)
    (h.path i hi z t ht a ha) hu

omit [RuntimeAPI] [Cabinet] in
lemma test_sheet [Band.Laws] [DeviceOK] [PressOK]
    (h : Curve c x) {u : Hy FDTest} (hu : FDTest.OK u)
    {f : Hy Tick} {p : Hy Printer} (hf : Sheet f p) (z : Zone c (cal.time f.base)) :
    Quiet u.cost (u.onPath x) f p :=
  fun _ ht s => h.test hu (hf.cell ht).alive z ((hf.cell ht).port s)

variable [DeviceOK] [PressOK] [Mailbox] [Pilot] [PilotOK] [Shapes] [Reference]
variable [StoryOK] [SpecTheory]

omit [RuntimeAPI] [Cabinet] in
lemma test_roll (r : Roll) (h : Curve c x) {u : Hy FDTest} (hu : FDTest.OK u)
    {i : Hy ℤ} (hi : AliveCycle i) (z : Zone c (cal.time i)) (t : Hy Terminal) :
    SignalOK u.cost (roll r (u.onPath x) i t) := by
  by_cases hg : Ev (Γ t.gate i)
  · obtain ⟨f,p,k,g,eg,ei⟩ := cell_of hi hg
    have : Fact Scale.Ok := ⟨hi.ok⟩
    have z' : Zone c (cal.time f.base) := by
      uswap z
      exact ei.mono (congrArg cal.time)
    have w : Window u.cost (u.onPath x) f p := fun _ hs =>
      h.test_sheet hu (g.sheet.back (ev_and.mp hs).2).sheet
        (z'.trans (zone_earlier g.year (hs.mono fun e => ⟨e.1, e.2.2.le⟩)))
    uswap g.sheet.roll_quiet r w k g.track t.slot
    filter_upwards [eg, ei] with _ eg ei
    rw [ei, Tick.pins, Tick.port, ← eg]; rfl
  · uswap show SignalOK u.cost 0 from .zero
    exact (ev_not.mpr hg).mono fun e => (roll_off _ _ e).symm

omit [RuntimeAPI] [Cabinet] in
lemma roll (r : Roll) (h : Curve c x) : Curve c (fun t => roll r (x t)) where
  alive := h.alive
  ball t ht := roll_ball r (h.ball t ht)
  path i hi z t _ a ha q := by
    refine ⟨0, .const 0, .of_test fun u hu => ?_⟩
    simpa only [FDTest.apply, ← FDTest.map, zero_add] using (h.test_roll r hu hi z t a ha).bound q

variable [CabinetOK] [ScanAPI]

lemma project (hn : InputCurve c n) (hd : Curve c d) (h : Curve c x) :
    Curve c (fun t => project (n t) (d t) (x t)) :=
  fill hn hd ((const h.alive basis_ball).add h)

lemma reduced (hn : InputCurve c n) (hd : Curve c d) (h : Curve c x) :
    Curve c (fun t => reduced (n t) (d t) (x t)) :=
  let out := update hn (project hn hd h)
  ((out.add hd).sub ((const h.alive basis_ball).add (h.roll .one))).paste (zero h.alive)

lemma advance (hn : InputCurve c n) (hd : Curve c d) (h : Curve c x) :
    Curve c (fun t => advance (n t) (d t) (x t)) :=
  let r := reduced hn hd h
  r.add (r.roll .many)

end Curve
end

/-! ## The contraction -/

lemma of_small {x : Hy Arr} (h : ArrBall small x) : ArrBall 0 x :=
  h.mono (by upar)

lemma of_source {x : Hy Arr} (h : ArrBall ι x) : ArrBall 0 x :=
  h.mono (by upar)

variable [Cabinet] [Pilot] [Shapes]

lemma sharp [Scale] [DeviceOK] [PressOK] [CabinetOK] [ScanAPI] [SpecTheory]
    {n : Hy Fld} (hn : ValidN n) : Sharp n where
  unit h _ := patch_ok h.sends hn
  approx h he := by
    have : Fact Scale.Ok := ⟨h.alive.ok⟩
    have price := wire_price h.sends hn
    have b := TableOK.sensitivity h.alive.ok (CabinetOK.poly h.sends)
      (fun _ => CabinetOK.unit h.sends) price (by upar)
    uswap (b.mono (show Ev (0.8*ι ≤ 0+(nCost - 1)) by upar)).add
      (CabinetOK.ordinary h.sends (logic_blind h.mem he))
    filter_upwards [h.at_arrival] with _ e
    rw [e, sub_add_sub_cancel]
    rfl

variable [Mailbox] [Reference]

section
variable [DeviceOK] [PressOK] [PilotOK] [RuntimeAPI] [StoryOK] [SpecTheory]
variable [CabinetOK] [ScanAPI]

variable {n : Hy Fld} {d x : Hy Arr}

lemma reduced_diff (hn : ValidN n) (hd : ArrBall ι d) (hx : ArrBall 0 x) :
    ArrBall better (reduced n d x - reduced n 0 x) := by
  have s := Std.const (k := YY) (0:ℝ)
  have e : ArrBall (0+ι) (d - 0) := by simpa
  have h := arr_sound.schwarz arr_sound (fun a => reduced n a x) s s
    (fun _ ha => reduced_ball hn ha hx)
    (fun _ hc _ hz hp => (Curve.reduced (.const hc hn) ⟨hc,hz,hp⟩ (.const hc hx)).path)
    (by upar) (of_source hd) .zero e
  exact h.mono (by upar)

lemma try_fixed [Scale] (hn : ValidN n) (hx : ArrBall small x) : Try n x (project n 0 x) :=
  try_project (sharp hn) hx (project_ball hn .zero (of_small hx))

lemma step_fixed [Scale] (hn : ValidN n) (hd : ArrBall ι d) (hx : ArrBall small x) :
    StepTest n x (project n 0 x) (reduced n d x) :=
  step_project (try_fixed hn hx) (reduced_diff hn hd (of_small hx))

variable [KernelsAPI] [ShapesOK] [StampAPI] [DecoderData] [DecoderAPI]

theorem advance_ball (hn : ValidN n) (hd : ArrBall ι d) (hx : ArrBall small x) :
    ArrBall small (advance n d x) :=
  tape_ball (.of_forall (bare_advance n d _))
    (fun hf => (step_fixed hn hd hx).after_small hf)

/-- Three steps of the solver improve cost. -/
theorem advance_three (hn : ValidN n) (hd : ArrBall ι d) (hx : ArrBall small x) :
    ArrBall better ((advance n d)^[3] x) := by
  have hy := advance_ball hn hd hx
  have hz := advance_ball hn hd hy
  refine tape_ball (.of_forall (bare_advance n d _)) ?_
  intro _ _
  have a := (step_fixed hn hd hx).after_coherent
  have s := step_fixed hn hd hy
  exact (step_fixed hn hd hz).after_better s.after_coherent (s.after_send a)

end

/-! ## Choosing a tape solver and going back to arrays -/

structure Solution (pic : Hy (Fld → Arr → Arr)) : Prop where
  ball {n : Hy Fld} {d : Hy Arr} (hn : ValidN n) (hd : ArrBall ι d) :
    ArrBall small (pic n d)
  fixed {n : Hy Fld} {d : Hy Arr} (hn : ValidN n) (hd : ArrBall ι d)
    {a : Hy ℝ} (ha : Std YY a) :
    ArrBall a (advance n d (pic n d) - pic n d)
  path [Scale] {c : Hy ℝ} {n : Hy (ℝ → Fld)} {d : Hy (ℝ → Arr)}
    (hn : InputCurve c n) (hd : ∀ t : Hy ℝ, Lim t → ArrBall ι (d t))
    (hp : ArrPath c d) :
    ArrPath c (fun t => pic (n t) (d t))

def pic : Hy (Fld → Arr → Arr) :=
  @Classical.epsilon _ _ Solution

@[instance_reducible] def engine : RunsModel where
  solve n d := project n d (pic n d)

attribute [local instance] engine

variable [CabinetOK] [ScanAPI]
variable [DeviceOK] [PressOK] [PilotOK] [RuntimeAPI] [StoryOK] [SpecTheory]
variable [KernelsAPI] [ShapesOK] [StampAPI] [DecoderData] [DecoderAPI]

lemma solution : Solution pic := by
  have sa : Std YY small := by upar
  have gain : Std YY (better - small) := by upar
  obtain ⟨sol, ball, fixed, path⟩ := arr_sound.solve
    (fun r : Hy (Fld × Arr) => ValidN r.1 ∧ ArrBall ι r.2)
    (fun r => advance r.1 r.2) 3 sa gain (by upar)
    (fun _ hr _ => advance_ball hr.1 hr.2)
    (fun _ hr _ _ hc _ hz zp => (Curve.advance (.const hc hr.1)
      (.const hc (of_source hr.2)) ⟨hc, fun t ht => of_small (hz t ht), zp⟩).path)
    (fun _ hr _ hx => by
      simp only [add_sub_cancel]
      exact (advance_three hr.1 hr.2 hx).sub (advance_three hr.1 hr.2 .zero))
  refine @Classical.epsilon_spec _ Solution ⟨(fun n d => sol (n,d)), ?_⟩
  exact
    { ball := fun {n d} hn hd => ball (n,d) ⟨hn,hd⟩
      fixed := fun {n d} hn hd _ ha => fixed (n,d) ⟨hn,hd⟩ _ ha
      path := fun {_ _ n d} hn hd hp => path _ hn.alive (fun t => (n t, d t))
        (fun t ht => ⟨hn.valid t ht, hd t ht⟩)
        (fun _ hz zp => (Curve.advance hn ⟨hn.alive, fun t ht => of_source (hd t ht), hp⟩
          ⟨hn.alive, fun t ht => of_small (hz t ht), zp⟩).path) }

theorem engine_fixed {n : Hy Fld} {d : Hy Arr} (hn : ValidN n) (hd : ArrBall ι d)
    {a : Hy ℝ} (ha : Std YY a) :
    ArrBall a (RunsModel.solve n d - (update n (RunsModel.solve n d) + d)) := by
  let x : Hy Arr := pic n d
  let z : Hy Arr := reduced n d x
  have err := solution.fixed hn hd ha
  have inv := invert_ball (reduced_ball hn (of_source hd) (of_small (solution.ball hn hd))) ha
  have eq : Ev (x - R x - z =
      (N z - R (z + N z)) + R (advance n d x - x) - (advance n d x - x)) := by
    refine .of_forall ?_
    intro
    rw [map_sub, advance]
    unfold z
    abel
  have ht : ArrBall a (x - R x - z) :=
    ((inv.add (roll_ball .one err)).sub err).congr (eq.mono Eq.symm)
  exact (paste_ball ht .zero).congr
    (board_valid.mono fun hc => (residual hc n d x).symm)

theorem engine_course [Scale] [Fact Scale.Ok] {n : Hy Fld} (hn : ValidN n) :
    Course n (RunsModel.solve n 0) :=
  (try_fixed hn (solution.ball hn .zero)).course

theorem engineOK : RunsModelOK where
  ball hn hd := project_ball hn (of_source hd) (of_small (solution.ball hn hd))
  fixed hn hd _ ha := by simpa only [add_comm] using engine_fixed hn hd ha
  path hc hn np hd dp :=
    let r := InputCurve.mk hc hn np
    (Curve.project r ⟨hc, fun t ht => of_source (hd t ht), dp⟩
      ⟨hc, fun t ht => of_small (solution.ball (hn t ht) (hd t ht)), solution.path r hd dp⟩).path
  clearance hn hi hg off hs := by
    have : Fact Scale.Ok := ⟨hi.ok⟩
    refine ((engine_course hn).clearance ?_ hi
      (hg.mono fun v => (layout.mem_emitters.mp v).2) off hs).mono (by upar)
    intro c hc
    apply low
    simpa only [add_zero] using engine_fixed hn .zero hc

theorem engineCodec [MailOK] : RunsCodec where
  agrees hn _ _ _ h i j :=
    letI : Fact Scale.Ok := ⟨h.1.ok⟩
    (engine_course hn).agrees h i j

end Code.Compile
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Compile.predictor SmoothBranching.Code.Compile.predictorOK
  SmoothBranching.Code.Compile.predictorExec SmoothBranching.Code.Compile.engine SmoothBranching.Code.Compile.engineOK
  SmoothBranching.Code.Compile.engineCodec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
