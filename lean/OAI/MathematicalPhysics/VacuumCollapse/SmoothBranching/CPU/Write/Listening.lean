module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodePeriodExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ModelRuntime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.SensorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.TonesAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Reading slots

Cr, Cs and Cm, Ve. In an enabled send the smooth reader normalization
has unit cost, preserving path regularity. A write terminal sees exactly
the reader from the localizer for the whole job followed by the terminal's
own localizer. This latter localizer can be run feasibly; in dark
telemetry it can be dropped.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

set_option autoImplicit false
noncomputable section

section
open scoped FilterAll Ultra.UPar

open Ultra Param Cal Code Feas Low Pass Spec

open scoped Topology

variable [Device]

/-! ## Spatial and temporal validity -/

section
variable [Scale]

private lemma cycleTime [DeviceOK] {i : Hy ℤ} (hi : AliveCycle i) : Alive (cal.time i) :=
  aliveYear_iff_alive.mp (hi.year.congr (.of_forall (cal.year_time i).symm))

private lemma field_jet {n : Hy Fld} (hn : ValidN n) {x : Hy (V 4)} (hx : InCh x) :
    Jet kReader 0 nCost n x :=
  (Scaled.now hn.2 x hx).of_le (by upar)

private lemma valid_reads {n : Hy Fld} (hn : ValidN n) {k : Hy ℤ} {l : Hy Lane} :
    Reads k l nCost n :=
  fun _ _ _ hx _ => field_jet hn hx

end

/-! ## Model -/

section

variable [DeviceOK] [Built] [BuiltOK] [WriterMap] [Schedule] [ScheduleOK]

section
variable [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} {n : Hy Fld}

private lemma wireCh (s : Send w i y) {x : Hy (V 4)}
    (hx : Ev (x ∈ readWin true (cal.h (w.src.nextY y)) (cal.time i)
      (cal.time (arrive w i y)))) :
    InCh x :=
  have a := cycleTime s.receives.alive
  have b := s.emits.nextY.wave
  ⟨(zone_readWin a.ok b.pos b.size s.receives.zone_sender (.refl a.ok _) hx).alive a,
    inner_readWin hx⟩

private lemma wire_price [ReaderAPI] (s : Send w i y) (hn : ValidN n) :
    ReadCost (nCost - 1) (wireReader w i y n) :=
  have a := s.emits.nextY
  cutRead_cost a.ok a.wave.pos a.wave.size (fun _ hx => field_jet hn (wireCh s hx))

end

public theorem makeScanAPI [ReaderAPI] : ScanAPI where
  wire_price := wire_price
  wire_unit s hn := (wire_price s hn).mono s.emits.alive.ok (by upar)
  wire_path s hc hz hn p := by
    have wv := s.emits.nextY.wave
    have : Fact Scale.Ok := ⟨hc.ok⟩
    exact cutRead_path hc wv.pos wv.size (hz.trans s.receives.zone_sender) hz
      (by upar) (by upar) (by upar) (fun t h => (hn t h).1) p fun t h _ hx =>
        (field_jet (hn t h) (wireCh s hx)).mono_cost (by upar)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.makeScanAPI

end

/-! ## Write reader -/

section
open scoped Ultra.Grow
variable [Scale] {k : Hy ℤ} {l : Hy Lane}

private lemma earNear [DeviceOK] (hj : Job k l) : NearTime (start k) (ear k l) := by
  apply NearTime.symm
  simp only [NearTime, start, ear, Calendar.time, ← sub_mul]
  ugrow [hj.duration, std_cal_P.level_bound]

private lemma ear_mem (hj : Job k l) {x : Hy (V 4)}
    (hx : Ev (x ∈ readWin false (h k) (ear k l) (start k))) :
    Ev (x 0 ∈ earBand k l) := by
  have o := hj.year.ok
  have w : WaveOK (h k) := hj.year.wave
  filter_upwards [log_inv_bounds o w.pos w.size, o.one_strict_L.strict.lt, o.L_pos, hx]
    with _ g lt p xw
  rw [abs_one, abs_of_pos p] at lt
  have b : Real.log (h k)⁻¹ ≤ (2 * √L)^2 := by
    rw [mul_pow, Real.sq_sqrt p.le]
    linarith only [p, g.2]
  have b' := Real.sqrt_le_sqrt b
  rw [Real.sqrt_sq (by positivity)] at b'
  have m : padLen false (h k) + 1 ≤ 10 * √L := by
    simp only [padLen, Bool.false_eq_true, ↓reduceIte, readPad]
    linarith only [b', Real.one_le_sqrt.mpr lt.le]
  have t : start k ≤ stop k := (cal.time_strictMono (cal.write_lt_check k)).le
  exact ⟨by linarith only [m, xw.2.1], by linarith only [m, xw.2.2, t]⟩

private lemma rd_plateau (hj : Job k l)
    {x : Hy (V 4)} (hx : Ev (rad (sp x) ≤ 0.131)) (ht : Lim (x 0 - start k)) (n : Hy Fld) :
    Ev (h k • (rd k l n) =ᶠ[𝓝 x] n) := by
  have w : WaveOK (h k) := hj.year.wave
  refine Ev.mono (cutRead_plateau hj.year.ok w.pos w.size ?_ ?_ ht) (fun e => e n)
  · exact hx.mono fun p => p.trans_lt (by norm_num [padInner])
  · exact ear_le.mono fun p => ⟨p k l, le_rfl⟩

variable [DeviceOK]

private lemma haloNear (hj : Job k l) {x : Hy (V 4)}
    (hx : Ev (readHalo (h k) (ear k l) (start k) x)) :
    NearTime (start k) (x 0) := by
  have e : Ev ((ear k l - start k) - 3 * readPad (h k) - 3 ≤ x 0 - start k ∧
      x 0 - start k ≤ 3 * readPad (h k) + 3) :=
    hx.mono (fun q => ⟨by linarith only [q.2.1], by linarith only [q.2.2]⟩)
  have w : WaveOK (h k) := hj.year.wave
  have m : readPad (h k) ≺[Budget.level YY] L := (padLen_bounds hj.year.ok w.pos w.size true).2
  have p := earNear hj
  unfold NearTime at p ⊢
  ugrow [e, m, p, hj.year.ok.one_strict_L]

variable [ReaderAPI]

private lemma rd_cost' (hj : Job k l) {a : Hy ℝ} {n : Hy Fld}
    (hn : ∀ t : Hy ℝ, Ev (t ∈ earBand k l) → NearTime (start k) t → FldRead t a n) :
    ReadCost (a - 1) (rd k l n) := by
  have w := hj.year.wave
  refine cutRead_cost hj.year.ok w.pos w.size fun x hx => ?_
  have p := near_readWin hj.year.ok w.pos w.size (earNear hj) (.refl _) hx
  exact hn _ (ear_mem hj hx) p x
    ⟨p.alive (cycleTime hj.write), inner_readWin hx⟩ (.of_forall rfl)

private lemma rd_cost (hj : Job k l) {a : Hy ℝ} {n : Hy Fld}
    (hn : Reads k l a n) : ReadCost (a - 1) (rd k l n) :=
  rd_cost' hj fun t ht _ => hn t ht

end

private lemma restore [Scale] {k : Hy ℤ} {l : Hy Lane}
    (hj : Job k l) {a : Hy ℝ} {m : Hy Fld} (hm : ReadCost (a - 1) m) :
    ReadCost a (h k • m) := by
  apply hm.smul_to hj.year.ok
  simp only [sub_sub_cancel, Real.rpow_one]
  exact hj.year.wave.size.1

section
variable [DeviceOK] [PeriodExec] [ReaderExecAPI] [Session] {W : Work} {k : Var ℤ}

private lemma padComp (hk : PrintHere W k) (w : Bool) {i : Var ℤ}
    (ci : Comp (plan .low) W ((i : ℝ) - (cal.write k : ℝ))) {m : Var Fld}
    (sample : ∀ ⦃U : Work⦄, U ⊒[model] W → ∀ x : Var (V 4),
      Comp (plan .low) U (x - tx (start k) 0) →
      Here U (readHalo (h k) (cal.time i) (start k) x) →
      Comp (plan .low) U (m x)) :
    Comp (plan .low) W (cal.time i - start k) ∧
    ReadComp .low W (start k) (h k • cutRead w (h k) (cal.time i) (start k) m) := by
  have ct : Comp (plan .low) W (cal.time i - start k) := by
    simp only [start, Calendar.time, ← sub_mul]
    exact ci.mul PeriodExec.period
  have ch := hk.year.wavelength (p := .low)
  refine ⟨ct, (ReadComp.cut w ch (fun g => ?_) ct ?_ sample).smul ch⟩
  · have v := (hk.year.alive g).wave
    exact ⟨v.pos, v.size⟩
  · simp only [sub_self]
    exact .zero

private lemma rd_exec [ReaderAPI] (hk : PrintHere W k)
    {l : Hy Lane} (hl : Ev (l ∈ active)) {n : Var Fld} (hn : FieldExec W (start k) n) :
    ReadExec .low W (start k) (h k • (rd k l n)) := by
  have j [Point] (g : Active W) : Job k l := ⟨hk.year.alive g, hl⟩
  constructor
  · refine (padComp hk false (hk.readBeg (std_lane hl)) ?_).2
    intro U e x cx hx
    exact hn.comp e x ⟨fun g => haloNear (j (g.up e)) (hx.ev g), Here.left hx, cx⟩
  · intro _ g
    exact restore (j g) (rd_cost' (j g) fun t _ nt => hn.read g t nt)

end

/-! ## Terminal read -/

section

private lemma dial_cost [ReaderAPI] [Scale] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l)
    {a : Hy ℝ} {m : Hy Fld} (hm : ReadCost a m) :
    ReadCost a (dial k l m) :=
  have w := hj.year.wave
  restore hj (cutRead_cost hj.year.ok w.pos w.size fun x _ => hm x)

private lemma dial_exec [DeviceOK] [PeriodExec] [ReaderExecAPI] [ReaderAPI]
    [Session] {W : Work} {k : Var ℤ} (hk : PrintHere W k)
    {l : Hy Lane} (hl : Ev (l ∈ active)) {m : Var Fld}
    (hm : ReadExec .low W (start k) m) :
    ReadExec .low W (cal.time (cal.ending k l)) (dial k l m) :=
  have p := padComp hk true (hk.ending (std_lane hl)) (fun _ e x cx _ => hm.comp e x cx)
  ⟨p.2.rebase p.1, fun g => dial_cost ⟨hk.year.alive g, hl⟩ (hm.unit g)⟩

variable [WriterMap] [Built] [Schedule] [WriterOK] [ScheduleOK] [Scale]
  {k : Hy ℤ} {l : Hy Lane}

private lemma wire_eq (hj : Job k l) (i : Hy (Fin 4)) :
    Ev (wireReader (jobWire k l i) (cal.ending k l) (cal.yearOfStack k) =
      wireRead (h k) (cal.time (cal.ending k l)) (start k)) := by
  filter_upwards [(hj.receives i).at_arrival, hj.src_ordinary i] with _ a o
  unfold wireReader
  rw [← a, Gate.nextY, o, ite_eq_right (by decide)]
  rfl

private lemma dial_eq (hj : Job k l) (i : Hy (Fin 4)) (m : Hy Fld) :
    Ev (dial k l m =
      wireReader (jobWire k l i) (cal.ending k l) (cal.yearOfStack k) (h k • m)) := by
  filter_upwards [wire_eq hj i] with _ e
  rw [e, map_smul]
  rfl

private lemma dial_rd (hj : Job k l) (i : Hy (Fin 4)) (n : Hy Fld) :
    Ev (dial k l (rd k l n) =
      wireReader (jobWire k l i) (cal.ending k l) (cal.yearOfStack k) n) := by
  filter_upwards [wire_eq hj i, readBeg_lt, hj.year.wave.pos] with _ e lt pos
  rw [e, dial, LinearMap.smul_apply, ← map_smul]
  exact wireRead_writeRead pos.ne' (cal.time_strictMono (lt k l)).le le_rfl n

end

/-! ## Dark bridges -/

omit [Device] in
private lemma sense_fits (c : Calendar) (k : ℤ) (l : Lane) :
    c.time (c.ending k l) ≤ c.time (c.sense k l) - c.slip (c.yearOfStack k) * c.P ∧
    c.time (c.sense k l) + c.slip (c.yearOfStack k) * c.P ≤ c.time (c.write k) := by
  have hm : (1:ℝ) ≤ c.m := by exact_mod_cast c.m_pos
  have ha : (1:ℝ) ≤ c.stackAtoms := by exact_mod_cast c.stackAtoms_pos
  have hd : (1:ℝ) ≤ Lane.delay c.r l := by exact_mod_cast Lane.delay_pos c.r_pos l
  simp only [Calendar.time, ← sub_mul, ← add_mul, mul_le_mul_iff_left₀ c.P_pos]
  constructor
  · rw [Calendar.ending, Calendar.stackCycles]
    push_cast
    apply sub_le_sub_left
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hm) ha)
  · rw [Calendar.sense]
    push_cast
    exact (add_le_add_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hd) _).trans_eq
      (sub_add_cancel ..)

section
variable [DeviceOK] [WriterMap] [Built] [Schedule] [WriterOK] [ScheduleOK]
  [Cal.Program] [Annual] [AnnualOK] [Scale] {k : Hy ℤ} {l : Hy Lane}

private lemma dark_on (hj : Job k l) :
    Trial.On (actual (cal.label (cal.ending k l))) (cal.yearOfStack k) :=
  have e := (hj.receives 0).sends.emits
  AliveCycle.on e.alive e.active

private lemma dark_wired (hj : Job k l) :
    Wired (actual (cal.label (cal.ending k l))) (jobGate k l).bank :=
  ⟨(dark_on hj).live, filter_all _ => (congrArg _ ¡hj.bank).trans ¡(dark_on hj).Q⟩

private lemma dial_bridge (hj : Job k l) {x : Hy (V 4)}
    (hr : Ev (rad (sp x) ≤ 0.130)) {u : Hy ℝ} (hu : Lim u)
    (ht : Ev (|x 0 - cal.time (cal.sense k l)| ≤
      (actual (cal.label (cal.ending k l))).N (jobGate k l).bank * cal.P + u))
    (m : Hy Fld) :
    Ev (dial k l m x = m x) := by
  have w : WaveOK (h k) := hj.year.wave
  have g : u ≺[Budget.level YY] padLen true (h k) :=
    fun b => (padLen_bounds hj.year.ok w.pos w.size true).1 (b.trans hu)
  filter_upwards [w.pos, hr, ht, hj.bank, (dark_on hj).N, g.strict.lt]
    with _ p r t b N lt
  rw [b, Calendar.stackBank, N, abs_le] at t
  have f := sense_fits cal k l
  have b₁ := (one_le_readPad (h k)).trans (readPad_le true _)
  rw [abs_of_pos (zero_lt_one.trans_le b₁), abs_lt] at lt
  refine cutRead_inside p.ne' (r.trans (by norm_num [padInner])) ?_ ?_ m
  · linarith only [f.1, lt.2, t.1]
  · unfold start
    linarith only [f.2, lt.2, t.2]

end

section
variable [WriterMap] [Built] [Annual] [Paint]

@[instance_reducible, expose] public def makeMeter : Meter where
  hear k l :=
    Paint.sensor (actual (cal.label (cal.ending k l))) (jobGate k l) (cal.sense k l)

attribute [local instance] makeMeter

variable [DeviceOK] [Cal.Program] [Schedule] [WriterOK] [ScheduleOK] [AnnualOK]

section
variable [Scale] {k : Hy ℤ} {l : Hy Lane}

omit [Paint] in
private lemma dark (hj : Job k l) (hd : Ev (l.2 ≠ none)) :
    Dark (actual (cal.label (cal.ending k l))) (jobGate k l) :=
  ⟨filter_all _ => ⟨¡hj.gate_mem, (¡hj.dark).trans (Option.isSome_iff_ne_none.mpr ¡hd)⟩,
    dark_wired hj⟩

private lemma listen_sensor [SensorAPI] (hj : Job k l) (hd : Ev (l.2 ≠ none)) (m : Hy Fld) :
    Ev (listen k l m = Paint.sensor (actual (cal.label (cal.ending k l)))
      (jobGate k l) (cal.sense k l) (dial k l m)) := by
  refine (dark hj hd).locality fun x hx => ?_
  unfold InEar at hx
  have p : Lim cal.P := std_cal_P.level_bound
  refine (dial_bridge hj hx.left p ?_ m).mono
    (fun e => ⟨0, by rw [e, zero_smul, add_zero]⟩)
  exact hx.right.mono fun ht => by simpa only [add_mul, one_mul] using ht

variable [Stab.Bench] [Stab.Stock] [Flags] [Pass.Ink] [PaletteOK]

private lemma listen_smul (hj : Job k l) (hd : Ev (l.2 ≠ none)) (c : Hy ℝ) (m : Hy Fld) :
    Ev (listen k l (c • m) = c * listen k l m) :=
  (dark hj hd).sensor_smul.mono fun e => e _ _ _

private lemma hear_listen [SensorAPI] (hj : Job k l) (hd : Ev (l.2 ≠ none)) (n : Hy Fld) :
    Ev (listen k l n = h k * listen k l (rd k l n)) := by
  filter_upwards [listen_smul hj hd (h k) (rd k l n),
    listen_sensor hj hd n, listen_sensor hj hd (h k • rd k l n),
    dial_eq hj 0 n, dial_rd hj 0 n] with _ s a b e d
  rw [← s, a, b, e, map_smul, map_smul, d]

end

variable [SensorAPI] [PeriodExec] [ReaderAPI] [ReaderExecAPI]

public theorem makeDialAPI : DialAPI where
  dial_cost := dial_cost
  dial_exec := dial_exec
  dial_eq := dial_eq
  dial_rd := dial_rd
  listen_sensor := listen_sensor
  hear_sensor _ _ _ := .of_forall rfl

public theorem makeListenAPI [Stab.Bench] [Stab.Stock] [Flags] [Pass.Ink] [PaletteOK] :
    ListenAPI where
  valid_reads := valid_reads
  rd_cost := rd_cost
  rd_plateau := rd_plateau
  rd_exec := rd_exec
  listen_cost := by
    intro _ k l hj hd _ _ hm
    exact (dark hj hd).sensor (cal.sense k l) hm
  listen_smul := listen_smul
  hear_listen := hear_listen

end

omit [Device] in
public theorem makeRpowAPI : RpowAPI where
  comp := Comp.rpow

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.makeMeter SmoothBranching.CPU.Write.makeDialAPI
  SmoothBranching.CPU.Write.makeListenAPI SmoothBranching.CPU.Write.makeRpowAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write
