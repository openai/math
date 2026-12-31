module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeCalendarAlive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Update
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeParameters
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Model runtime

Ball and path systems for spectral signals and arrays; calendar solves and their
clearance. See Cm6, Ve. We work with actual internal operators, rather than
quotienting or specifying a formal expansion in advance. The year action is
local on the relevant active arrays; this takes care in particular of year
interfaces and dormant slots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Spec
open scoped FilterAll Ultra.LocalTactic

open Ultra Param Cal Code

/-! ## Frame range -/

section
open scoped Ultra.UPar

variable [Scale] [Device] {y : Hy ℕ}
variable [Built] [DeviceOK] [WireOK] {w : Hy Wire}

lemma frame_ok (hy : AliveYear y) (hw : Ev (w ∈ layout.wires)) :
    FrameOK (pulseFrame w y) := by
  have : Fact Scale.Ok := ⟨hy.ok⟩
  have hy' : AliveYear (w.src.nextY y) := alive_nextY.mp hy
  refine ⟨hy'.wave, hy.wave, hy'.wave.ap _, fun _ => hy.wave.lift _,
    hy'.wave.rpow_size (by upar), ?_⟩
  refine Budget.Bound.trans ?_ ((hy'.wave.rpow_size (.const 0.8)).1.trans
    (hy.ok.rpow_le (by upar)))
  exact .of_abs_le (filter_all _ =>
    ((¡(WireOK.dil_le hy'.late)) w ¡hw).trans (le_abs_self _))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Send.frame [Schedule] [WriterMap] [ScheduleOK]
    {i : Hy ℤ} (hw : Send w i y) : FrameOK (pulseFrame w y) :=
  frame_ok hw.emits.year hw.mem

end

/-! ## Train envelope -/

section

variable [Built] [BuiltOK] {t : Hy Terminal}

lemma std_count (ht : Ev (t ∈ layout.terms)) : Std YY (layout.count t) :=
  BuiltOK.std_layout.map₂ (std_terminal ht) _

lemma std_trainK (ht : Ev (t ∈ layout.terms)) : Std YY (trainK t) := by
  unfold trainK
  ustd [std_apM (layout.aperture t), std_count ht]

lemma trainK_three (ht : Ev (t ∈ layout.terms)) : Ev (3 ≤ trainK t) := by
  filter_upwards [apM_large (layout.aperture t), ht, BuiltOK.valid] with _ hm ht hv
  exact (show 3 ≤ 2*2*1 by decide).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (hv.count_pos ht))

lemma trainK_two (ht : Ev (t ∈ layout.terms)) : Ev (2 ≤ trainK t) :=
  (trainK_three ht).mono (le_trans (by decide) ·)

lemma train_shell [Shapes] [ShapesOK] [Scale] [Fact Scale.Ok] [SpecTheory]
    (ht : Ev (t ∈ layout.terms)) : Shell (trainK t) 0 (train t) := by
  simpa only [trainK, train, zero_mul] using (ShapesOK.shell (layout.aperture t)).pow (std_count ht)

end

/-! ## Array ball -/

/-- Qualitative path regularity for one signal, tested pointwise. -/
def SignalReg [Scale] (f : Hy (ℝ → Signal)) : Prop :=
  ∀ c : Hy Chan, Ev (c ∈ channels) → ∀ q : Hy ℝ, Regular (fun t ↦ f t c q)

@[local_rule] theorem signalRegLocal :
    Local YY (fun z : Hy (ℝ × (ℝ → Signal)) => @SignalReg ⟨z.1⟩ z.2) := by
  unfold SignalReg; show_local

lemma SignalReg.congr [Scale] {f g : Hy (ℝ → Signal)} (hf : SignalReg f)
    (e : Ev (f = g)) : SignalReg g :=
  ((show Local YY SignalReg from by show_local).congr e).mp hf

variable [Device] [Built]

def ArrBall (a : Hy ℝ) (f : Hy Arr) : Prop :=
  Scaled (∀ i : Hy ℤ, AliveCycle i →
    ∀ t : Hy Terminal, Ev (t ∈ layout.terms) → SignalOK a (f i t))

def ArrPath [Scale] (s : Hy ℝ) (f : Hy (ℝ → Arr)) : Prop :=
  ∀ i : Hy ℤ, AliveCycle i → Zone s (cal.time i) →
    ∀ t : Hy Terminal, Ev (t ∈ layout.terms) → SignalReg (fun r ↦ f r i t)

@[local_rule] theorem arrBallLocal :
    Local YY (fun z : Hy (ℝ × Arr) => ArrBall z.1 z.2) := by
  unfold ArrBall; show_local

@[local_rule] theorem arrPathLocal :
    Local YY (fun z : Hy (ℝ × ℝ × (ℝ → Arr)) => @ArrPath _ _ ⟨z.1⟩ z.2.1 z.2.2) := by
  unfold ArrPath; show_local

namespace ArrBall

variable {a b : Hy ℝ} {f g : Hy Arr}

lemma mk (hf : ∀ [Scale] (i : Hy ℤ), AliveCycle i →
    ∀ t : Hy Terminal, Ev (t ∈ layout.terms) → SignalOK a (f i t)) : ArrBall a f :=
  Scaled.mk hf

lemma get [Scale] (hf : ArrBall a f) {i : Hy ℤ} {t : Hy Terminal}
    (hi : AliveCycle i) (ht : Ev (t ∈ layout.terms)) : SignalOK a (f i t) :=
  Scaled.now hf i hi t ht

lemma congr (hf : ArrBall a f) (e : Ev (f = g)) : ArrBall a g :=
  ((show Local YY (ArrBall a) from by show_local).congr e).mp hf

lemma mono (hf : ArrBall a f) (e : Ev (b ≤ a)) : ArrBall b f :=
  .mk fun _ hi _ ht =>
    letI : Fact Scale.Ok := ⟨hi.year.ok⟩
    (hf.get hi ht).mono e

lemma zero : ArrBall a 0 := .mk fun _ _ _ _ => SignalOK.zero

lemma neg (hf : ArrBall a f) : ArrBall a (-f) :=
  .mk fun _ hi _ ht => (hf.get hi ht).neg

lemma add [SpecTheory] (hf : ArrBall a f) (hg : ArrBall a g) : ArrBall a (f+g) :=
  .mk fun _ hi _ ht =>
    letI : Fact Scale.Ok := ⟨hi.year.ok⟩
    (hf.get hi ht).add (hg.get hi ht)

lemma sub [SpecTheory] (hf : ArrBall a f) (hg : ArrBall a g) : ArrBall a (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end ArrBall

section

omit [Device]
variable [BuiltOK]

lemma mem_dst {w : Hy Wire} (hw : Ev (w ∈ layout.wires)) : Ev (w.dst ∈ layout.terms) :=
  filter_all _ => (¡BuiltOK.valid).dst ¡hw

lemma mem_src {w : Hy Wire} (hw : Ev (w ∈ layout.wires)) (r : Hy (Fin 4)) :
    Ev ((⟨w.src, r⟩ : Terminal) ∈ layout.terms) := by
  filter_upwards [BuiltOK.valid, hw] with _ hv hw
  exact layout.mem_terms.mpr (layout.mem_emitters.mp (hv.src hw)).1

lemma std_incoming {t : Hy Terminal} (ht : Ev (t ∈ layout.terms)) :
    Std YY ({w ∈ layout.wires | w.dst = t}) := by
  ustd [BuiltOK.std_layout, std_terminal ht]

end

/-! ## Reader localization and runtime contracts -/

section
open scoped Ultra.Grow
variable [Schedule]

lemma recv_cases [Scale] {w : Hy Wire} {j : Hy ℤ}
    (hw : Ev (w ∈ layout.wires)) (hj : AliveCycle j) :
    Ev (recv w j = none) ∨ ∃ i : Hy ℤ, ∃ y : Hy ℕ, Recv w j i y := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have : Ev (∃ p, recv w j = some p) := (ev_not.mpr h).mono Option.ne_none_iff_exists'.mp
  obtain ⟨p, hp⟩ := ev_exists.mp this
  exact ⟨p.1, p.2, hw, hj, hp⟩

lemma line_recv [Scale] [Cabinet] {w : Hy Wire} {i j : Hy ℤ} {y : Hy ℕ}
    (h : Recv w j i y) : Ev (∀ n f, line w j n f =
      shot w i y n (fun r => f i ⟨w.src, r⟩)) := by
  filter_upwards [h.eq] with _ h n f
  simp only [line, h]

/-- The sender always belongs to the backward zone. -/
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Recv.zone_sender [Scale] [WriterMap] [DeviceOK] [BuiltOK] [ScheduleOK]
    {w : Hy Wire} {i j : Hy ℤ} {y : Hy ℕ} (h : Recv w j i y) :
    Zone (cal.time j) (cal.time i) := by
  have e : Ev (max (cal.time j - cal.time i) 0 = cal.time j - cal.time i ∧
      max (cal.time i - cal.time j) 0 = 0) := by
    filter_upwards [h.lt] with _ lt
    have p := (cal.time_strictMono lt).le
    exact ⟨max_eq_left (sub_nonneg.mpr p), max_eq_right (sub_nonpos.mpr p)⟩
  unfold Zone
  ugrow [h.duration_time, e, h.alive.ok.one_strict_L]

lemma line_none [Cabinet] {w : Hy Wire} {j : Hy ℤ}
    (h : Ev (recv w j = none)) : Ev (∀ n f, line w j n f = 0) := by
  filter_upwards [h] with _ h n f
  simp only [line, h]

end

variable [Schedule]

/-- Laws for normalizing the smooth displacement in one enabled send.
Only need path regularity in the zone from the receiving slot. -/
class ScanAPI : Prop where
  wire_price [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} {n : Hy Fld} :
    Send w i y → ValidN n → ReadCost (nCost - 1) (wireReader w i y n)
  wire_unit [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} {n : Hy Fld} :
    Send w i y → ValidN n → ReadCost 0 (wireReader w i y n)
  wire_path [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ}
      {c : Hy ℝ} {n : Hy (ℝ → Fld)} :
    Send w i y → Alive c → Zone c (cal.time (arrive w i y)) →
    (∀ t : Hy ℝ, Lim t → ValidN (n t)) → ChPath c n →
    ReadPath (fun t ↦ wireReader w i y (n t))

export ScanAPI (wire_price wire_unit wire_path)

variable [Cabinet]

/-- Path laws under joint variations of signals and displacement. -/
class RuntimeAPI : Prop where
  arr_sound : Sound ArrBall ArrPath
  shot_path [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ}
      {c : Hy ℝ} {n : Hy (ℝ → Fld)} {f : Hy (ℝ → Fin 4 → Signal)} :
    Send w i y → Alive c → Zone c (cal.time (arrive w i y)) →
    (∀ t : Hy ℝ, Lim t → ValidN (n t)) → ChPath c n →
    (∀ t : Hy ℝ, Lim t → ∀ j : Hy (Fin 4), SignalOK 0 (f t j)) →
    (∀ j : Hy (Fin 4), SignalReg (fun t ↦ f t j)) →
    SignalReg (fun t ↦ shot w i y (n t) (f t))
  update_path [Scale] {c : Hy ℝ} {n : Hy (ℝ → Fld)} {f : Hy (ℝ → Arr)} :
    Alive c →
    (∀ t : Hy ℝ, Lim t → ValidN (n t)) → ChPath c n →
    (∀ t : Hy ℝ, Lim t → ArrBall 0 (f t)) → ArrPath c f →
    ArrPath c (fun t ↦ update (n t) (f t))

export RuntimeAPI (arr_sound shot_path update_path)

/-! ## Ball bounds -/

section

variable [Shapes] [Pilot] [CabinetOK] [ScanAPI]

lemma patch_ok [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} {n : Hy Fld}
    (hw : Send w i y) (hn : ValidN n) : TableOK (trainK w.dst) 0 (patch w i y n) :=
  CabinetOK.unit hw (wire_unit hw hn)

variable [DeviceOK] [WriterMap] [BuiltOK] [WireOK] [ScheduleOK] [SpecTheory]

lemma shot_out [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} {n : Hy Fld}
    {f : Hy (Fin 4 → Signal)} (hw : Send w i y) (hn : ValidN n)
    (hf : ∀ j : Hy (Fin 4), SignalOK 0 (f j)) :
    OutOK (pulseFrame w y) (trainK w.dst) 0 (shot w i y n f) := by
  have : Fact Scale.Ok := ⟨hw.emits.alive.ok⟩
  have hd := mem_dst hw.mem
  simpa only [mul_zero, zero_add, shot] using hw.frame.out (.const _) (.const _)
    (std_trainK hd) (trainK_two hd) (patch_ok hw hn) hf

lemma line_ok [Scale] {w : Hy Wire} {j : Hy ℤ} {n : Hy Fld} {f : Hy Arr}
    (hw : Ev (w ∈ layout.wires)) (hj : AliveCycle j)
    (hn : ValidN n) (hf : ArrBall 0 f) : SignalOK 0 (line w j n f) := by
  rcases recv_cases hw hj with h|⟨i, y, h⟩
  · exact SignalOK.zero.congr ((line_none h).mono (fun e => (e _ _).symm))
  have hin : ∀ r : Hy (Fin 4), SignalOK 0 (f i ⟨w.src, r⟩) :=
    fun r => hf.get h.sends.emits.alive (mem_src hw r)
  exact (shot_out h.sends hn hin).signal.congr ((line_recv h).mono (fun e => (e n f).symm))

lemma update_ok {n : Hy Fld} {f : Hy Arr}
    (hn : ValidN n) (hf : ArrBall 0 f) : ArrBall 0 (update n f) := by
  apply ArrBall.mk
  intro _ j hj t ht
  have : Fact Scale.Ok := ⟨hj.year.ok⟩
  unfold update
  exact SignalOK.sum (((std_incoming ht).map (fun s => (s.card : ℝ))).level_bound.mono level_le_sub)
    fun w hw => line_ok (hw.mono (fun h => (Finset.mem_filter.mp h).1)) hj hn hf

end

/-! ## Model solve contract -/

/-- Contract for the spectral solves. A small source at every terminal, not just at
emitters, is allowed. For clearance, on a cycle when a logic gate is *not*
scheduled to emit, three arms must be very faint (the unsourced statement
suffices). This will suppress the unwanted gate emissions in the physical replay. -/
class RunsModelOK [RunsModel] : Prop where
  ball {n : Hy Fld} {d : Hy Arr} :
    ValidN n → ArrBall ι d → ArrBall 0 (RunsModel.solve n d)
  fixed {n : Hy Fld} {d : Hy Arr} :
    ValidN n → ArrBall ι d → ∀ a : Hy ℝ, Std YY a →
    ArrBall a (RunsModel.solve n d - (d + update n (RunsModel.solve n d)))
  path [Scale] {c : Hy ℝ} {n : Hy (ℝ → Fld)} {d : Hy (ℝ → Arr)} :
    Alive c →
    (∀ t : Hy ℝ, Lim t → ValidN (n t)) → ChPath c n →
    (∀ t : Hy ℝ, Lim t → ArrBall ι (d t)) → ArrPath c d →
    ArrPath c (fun t ↦ RunsModel.solve (n t) (d t))
  clearance [Scale] {n : Hy Fld} {i : Hy ℤ} {g : Hy Gate} {j : Hy (Fin 4)} :
    ValidN n → AliveCycle i →
    Ev (g ∈ layout.emitters) → Ev (emit g i = none) → Ev (j ≠ 0) →
    SignalOK (3 * (A : ℝ)) (RunsModel.solve n 0 i ⟨g, j⟩)

end Spec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
