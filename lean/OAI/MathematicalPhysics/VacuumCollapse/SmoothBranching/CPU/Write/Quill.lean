module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Stroke.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.TerminalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ModelSense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeCodec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Exec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.TonesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import Mathlib.Analysis.Calculus.Taylor

/-!
# The stroke table for one write terminal

This file specializes the regrouping method to the job. We compute
the tables as functions of the Reader, and check the leading term
predicate: even though they formally contain all contributions,
the zeroth key dominates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Quill

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow Ultra.UPar
open Ultra Cal Code Spec Param Feas Stroke Low
open scoped ComplexConjugate

/-! ## Specific frame -/

@[upar_def] def rho : Hy ℝ := liftσ .F

def ap (i : Fin 4) : Aperture := if i = 0 then .E else .F

def sigma : Hy (Fin 4 → ℝ) := fun i => apσ (ap i)

def num : Hy (Fin 4 → ℕ) := fun i => if i = 0 then nE else nF

def depth : Hy (Fin 4 → ℕ) := fun i => 2 * apM (ap i) * num i

lemma std_depth (i : Fin 4) : Std YY (depth i) := by
  unfold depth ap num
  split <;> upar

lemma depth_lower (i : Fin 4) : Ev (2 ≤ depth i) := by
  unfold depth ap num
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    upar
  simp only [ite_eq_right hi]
  upar

section
open scoped FilterAll
variable [Device]

def z : Hy (ℤ → ℝ) := fun k => h k ^ β
def g : Hy (ℤ → ℝ) := fun k => Hg (cal.yearOfStack k)

def frm : Hy (ℤ → Fin 4 → Frame) :=
  fun k i => {
    h := h k
    hIn := h k
    H := h k ^ sigma i
    HIn := fun _ => h k ^ rho
    span := h k ^ (e / 2)
    d := 0
    ξ := 0 }

section
variable [Built] [WriterMap]

structure Settings (k : Hy ℤ) (l : Hy Lane) (i : Fin 4) : Prop where
  year : Ev ((jobWire k l i).src.nextY (cal.yearOfStack k) = cal.yearOfStack k)
  frame : Ev (pulseFrame (jobWire k l i) (cal.yearOfStack k) = frm k i)
  ap : Ev (layout.aperture (jobWire k l i).dst = ap i)
  num : Ev (layout.count (jobWire k l i).dst = num i)
  coeff : Ev (coeff (jobWire k l i) = 1)
  sensed : Ev (layout.sensed (jobWire k l i).dst = (l.2.isSome && i == 1))

lemma Settings.depth {k : Hy ℤ} {l : Hy Lane} {i : Fin 4} (s : Settings k l i) :
    Ev (trainK (jobWire k l i).dst = depth i) := by
  filter_upwards [s.ap, s.num] with _ e e'
  rw [trainK, e, e']; rfl

lemma settings [Scale] [BuiltOK] [WriterOK] {k : Hy ℤ} {l : Hy Lane}
    (J : Job k l) (i : Fin 4) : Settings k l i := by
  have w : Ev ((jobWire k l i).dst.gate.kind = .write) :=
    filter_all _ => (congrArg (fun t => t.gate.kind) ¡(J.dst i)).trans ¡J.kind
  have slot : Ev ((jobWire k l i).dst.slot = i) :=
    filter_all _ => congrArg Terminal.slot ¡(J.dst i)
  have year : Ev ((jobWire k l i).src.nextY (cal.yearOfStack k) = cal.yearOfStack k) := by
    filter_upwards [J.src_ordinary i] with _ e
    rw [Gate.nextY, e]; rfl
  have e : Ev (layout.aperture (jobWire k l i).dst = ap i) := by
    filter_upwards [BuiltOK.valid, J.wire_mem i, w, slot] with _ v m w s
    rw [v.write (v.dst m) w, s]; rfl
  refine ⟨year, ?_, e, ?_,
    filter_all _ => ((¡BuiltOK.write) _ ¡(J.wire_mem i) ¡w).1, ?_⟩
  · filter_upwards [BuiltOK.write, J.wire_mem i, w, year, e, WriterOK.valid, J.pen_mem]
      with _ c m w y e v pen
    have apin : ∀ j, layout.aperture ⟨(jobWire k l i).src,j⟩ = .F := v.last _ pen i
    simp only [pulseFrame, y, e, apin, ((c _ m w).2 _).1, ((c _ m w).2 _).2]; rfl
  · filter_upwards [w, slot, BuiltOK.nE, BuiltOK.nF] with _ w s e f
    rw [Layout.count, ite_eq_right, s, e, f]
    · rfl
    simp [Gate.Emits, w]
  · filter_upwards [J.dark, J.dst i] with _ d dst
    rw [dst, Layout.sensed]
    exact (congrArg (fun a => (i == 1) && a) d).trans (Bool.and_comm ..)
end

section
variable [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l)
include J

lemma power {a : Hy ℝ} (ha : Std YY a) : ExactCost a (h k ^ a) :=
  ⟨.of_forall (Real.rpow_pos_of_pos (cal.h_pos _) _),
    (J.year.same_rpow ha).1.mono level_le_sub, (J.year.same_rpow ha).2.mono level_le_sub⟩

lemma wave : ExactCost 1 (h k) := by
  simpa only [Real.rpow_one] using power J (.const 1)

lemma width : ExactCost β (z k) := power J (by upar)

lemma pitch : ExactCost (1 - 0.82 * δ) (g k) := power J (by upar)

lemma link (i : Fin 4) : Stroke.Link (z k) (g k) (frm k i) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  have s := power J (a := e/2) (by upar)
  have r := power J (a := rho) (by upar)
  have w : WaveOK (h k) :=
    ⟨(wave J).pos, by simpa only [Real.rpow_one] using (wave J).same⟩
  have aper {a : Hy ℝ} (ha : ExactCost a (h k ^ a))
      (lo : Ev (0 ≤ a)) (hi : Ev (a ≤ 0.5)) : ApertureOK (h k ^ a) :=
    ⟨ha.pos, (ha.cost.mono lo).real_one, (J.year.ok.rpow_le hi).trans ha.lower⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨w, w, ?_, fun _ => aper r (by upar) (by upar),
      s.same, Budget.Bound.zero⟩, width J, pitch J, ?_, .of_forall rfl, .of_forall rfl⟩
  · exact ((pitch J).cost.ofReal.div_ofReal (width J)).mono (by upar)
  · exact ((width J).cost.ofReal.div_ofReal s).mono (by upar)
  · exact fun _ => ((((Cost.const _).mul_left (wave J).cost.ofReal).div_ofReal
      r).div_ofReal (pitch J)).mono (by upar)
  · change ApertureOK (h k ^ apσ (if i = 0 then .E else .F))
    split <;> exact aper (power J (by upar)) (by upar) (by upar)
  · exact fun _ => (((wave J).cost.div (pitch J)).div r).mono (by upar)
end

/-! ## Charts on masks -/

def chart (i : Fin 4) : Mask →ₗ[ℂ] Spec1 :=
  if i = 0 then LinearMap.snd .. else LinearMap.fst ..

def cap (i : Fin 4) : Mask →ₗ[ℂ] ℂ :=
  (LinearMap.proj (0 : ℝ)).comp (chart i)

omit [Device] in
lemma chart_edge [Scale] {a : Hy ℝ} {n : Hy ℕ} {m : Hy Mask}
    (h : Shell n a m) (i : Fin 4) : Edge a (chart i m) := by
  unfold chart
  split
  · exact h.right
  exact h.left

omit [Device] in
lemma cap_cost [Scale] {a : Hy ℝ} {n : Hy ℕ} {m : Hy Mask}
    (h : Shell n a m) (i : Fin 4) : Cost a (cap i m) := by
  apply Cost.of_bound
  change ‖chart i m 0‖ ≲[sub] hh ^ a
  simpa only [iteratedDeriv_zero] using
    chart_edge h i 0 (.const _) 0 (.of_forall (by norm_num))

section
variable [Shapes]

def anchor : Hy (Fin 4 → ℂ) :=
  fun i => if i = 0 then (shape .E).2 0 ^ nE else 1

section
omit [Device]
variable [ShapesOK]

lemma anchor_ne (i : Fin 4) : Ev (anchor i ≠ 0) := by
  filter_upwards [ShapesOK.outside] with _ h
  unfold anchor; split
  · exact pow_ne_zero _ (h _)
  exact one_ne_zero

lemma std_anchor (i : Fin 4) : Std YY (anchor i) := by
  unfold anchor
  ustd [ShapesOK.std_shape.mono (show 1231 ≤ YY by decide), show Std YY nE by upar]
end

variable [Built] [WriterMap]

lemma Settings.cap_train [ShapesOK] {k : Hy ℤ} {l : Hy Lane} {i : Fin 4}
    (s : Settings k l i) :
    Ev (cap i (train (jobWire k l i).dst) = anchor i) := by
  filter_upwards [s.ap, s.num, ShapesOK.inside] with _ e n h
  rw [train, e, n, Quill.ap, Quill.num]
  simp only [anchor, cap, chart]
  split <;> simp [h]

/-! ## Leading table computation -/

variable [Pilot]

def pilotAt : Hy (ℤ → Lane → Fin 4 → Chan → ℂ) :=
  fun k l i => tag (cal.write k) ⟨jobGate k l, i⟩

def head : Hy (ℤ → Lane → Fin 4 → ℂ → Table) :=
  fun k l i d =>
    let w := jobWire k l i
    let j := cal.ending k l
    d • lead j (arrive w j (cal.yearOfStack k)) w

def clean : Hy (ℤ → Lane → Fin 4 → Slots) :=
  fun k l i a j => impulse (tag (cal.ending k l) (endingTerm k l i j) (a j))

abbrev slate : Hy (ℤ → Fin 4 → (Input → Powers → Mask) → Slots → Key → Mask) :=
  fun k i => tally cpOrder (z k) (g k) (frm k i)

section
variable [Scale] [DeviceOK] [ShapesOK] [BuiltOK] [WriterOK]
variable [Schedule] [ScheduleOK] [PilotOK]
variable {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
include J

omit [DeviceOK] [ShapesOK] [PilotOK] in
lemma head_eq (d : Hy ℂ) (c : Hy Chan) :
    Ev (head k l i d c = fun a p =>
      if p = 0 then (joinCoeff (cal.ending k l) (jobWire k l i).src a *
        (d * pilotAt k l i c)) • train (jobWire k l i).dst else 0) := by
  filter_upwards [(settings J i).coeff, J.dst i, (J.receives i).at_arrival] with _ h e e'
  funext a p
  simp only [head, Pi.smul_apply, lead, pilotAt, e, ← e', h, one_mul]
  split
  · rw [smul_smul, mul_left_comm]
  exact smul_zero _

lemma clean_eq (d : Hy ℂ) (c : Hy Chan) (r : Hy Key) :
    Ev (cap i (slate k i (head k l i d c) (clean k l i) r) =
      impulse (d * pilotAt k l i c) r * anchor i) := by
  filter_upwards [head_eq J i d c, (settings J i).cap_train,
    PilotOK.contract (J.receives i).sends.emits] with _ e e' h
  let u : Input → Fin 4 → ℂ :=
    fun a j => tag (cal.ending k l) (endingTerm k l i j) (a j)
  unfold clean
  have hp : 0 < cpOrder := giant_pos _
  rw [e, slate, tally_lead (u := u) hp _ _ _ h, map_smul, e']
  rfl

omit [Shapes] [ShapesOK] [DeviceOK] [ScheduleOK] in
lemma pilot_cost (c : Hy Chan) : Cost 0 (pilotAt k l i c) := by
  refine Cost.of_one ((PilotOK.tag_bound J.write ?_ c).mono level_le_sub)
  filter_upwards [BuiltOK.valid, J.wire_mem i, J.dst i] with _ v w dst
  exact dst ▸ v.dst w

lemma head_cost {a : Hy ℝ} {d : Hy ℂ} (hd : Cost a d)
    (c : Hy Chan) (j : Hy Input) (p : Hy Powers) :
    Cost a (cap i (head k l i d c j p)) := by
  by_cases hp : Ev (p = 0)
  · have h := Cost.of_one ((PilotOK.join_bound (J.receives i).sends.emits j).mono level_le_sub)
    refine ((h.mul_left (hd.mul_right (pilot_cost J i c))).mul_right
      (.std (std_anchor i))).of_eq ?_
    filter_upwards [head_eq J i d c, hp, (settings J i).cap_train] with _ e hp e'
    simp only [e, ite_eq_left hp, map_smul, e']; rfl
  refine .of_zero ?_
  filter_upwards [head_eq J i d c, ev_not.mpr hp] with _ e hp
  simp only [e, ite_eq_right hp, map_zero]
end

end

/-! ## Decoder coefficients -/

omit [Device] in
lemma weight_close [Scale] [Fact Scale.Ok] {w : Hy (Fld → ℂ)} {x : Hy ℂ}
    (hw : WeightOK w x) {m : Hy Fld} (hm : ReadCost (0.4 * ι) m) :
    Close (0.4*ι) (w m) x := by
  have h : Ev (0 ≤ 0.4*ι) := by upar
  have a := Cost.of_one (hw.bound (hm.mono Fact.out h))
  have b : Cost (0.4*ι) (w m - w 0) := by
    apply Cost.of_bound
    simpa only [mul_one] using hw.poly.lip Fact.out (fun _ => hw.bound)
      h .zero (m := m) (by simpa only [sub_zero])
  have c := b.tri ((Cost.of_bound hw.approx).mono (by upar))
  exact ⟨a, a.of_diff (c.symm.mono h), c⟩

section
variable [Codec]

def decodedSlots : Hy (ℤ → Lane → Fin 4 → Fld → Slots) :=
  fun k l i m a j r => Codec.decode k l i j m (a j) r.1 r.2

lemma decoded_eq [UIdx] (k : ℤ) (l : Lane) (i j : Fin 4) (m : Fld) (f : Spec1) (c : Chan) :
    decoded k l i j m f c =
      Stroke.decode cpOrder (z k) (g k) (fun r => Codec.decode k l i j m c r.1 r.2) f := by
  funext q
  simp only [Stroke.decode, box, Finset.sum_product, mon, X, Stroke.D,
    decoded, diffRead, z, g, h, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]

variable [WriterMap] [Pilot]

lemma decoded_weight [Scale] [CodecOK]
    {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
    {a : Hy Input} (ha : Ev (a ∈ inputs)) (j : Fin 4)
    {r : Hy Key} (hr : Ev (r ∈ box cpOrder)) :
    WeightOK (fun m => decodedSlots k l i m a j r) (clean k l i a j r) := by
  have h₁ := hr.mono fun h => Finset.mem_range.mp (Finset.mem_product.mp h).1
  have h₂ := hr.mono fun h => Finset.mem_range.mp (Finset.mem_product.mp h).2
  simp only [clean, impulse, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  exact CodecOK.entry J i j (ha.mono fun h => (mem_inputs _).mp h j) h₁ h₂

end

/-! ## Instructions as seen at a writing terminal -/

def black (l : Lane) (i : Fin 4) : Bool := l.2.isSome && i == 1

/-- Leading cost of this terminal. -/
def opacity : Hy (Lane → Fin 4 → ℝ) :=
  fun l i => if black l i then 1.4 * ι else 0

variable [Shapes] [Meter]

def shade : Hy (ℤ → Lane → Fin 4 → Fld → ℂ) :=
  fun k l i m => if black l i then dye k l m else 1

omit [Device] [Shapes] [Meter] in
lemma lane_dark {l : Hy Lane} {i : Fin 4} (e : Ev (black l i = true)) :
    Ev (l.2 ≠ none) := by
  filter_upwards [e] with _ h h'
  simp [black, h'] at h

lemma shade_cost [Scale] [ShapesOK] [ListenAPI]
    {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
    {m : Hy Fld} (hm : ReadCost (0.4*ι) m) :
    Cost (opacity l i) (shade k l i m) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  by_cases e : Ev (black l i = true)
  · have h := (Cost.of_real (ListenAPI.listen_cost J (lane_dark e) hm)).ofReal
    have r := Cost.std (ShapesOK.std_ratio.mono (show 1231 ≤ YY by decide))
    have d : Cost (ι + 0.4*ι) (dye k l m) :=
      (power J (by upar)).cost.ofReal.mul (((Cost.const _).mul_right r).mul_left h)
    exact (d.of_eq (e.mono fun h => ite_eq_left h)).mono (e.mono fun h => by
      rw [opacity, ite_eq_left h]; exact le_of_eq (by ring))
  · have f := ev_not.mpr e
    exact ((Cost.const 1).of_eq (f.mono fun h => ite_eq_right h)).mono
      (f.mono fun h => le_of_eq (ite_eq_right h))

open Pass
variable [WriterMap] [Cabinet]

def imprint : Hy (ℤ → Lane → Fin 4 → Fld → Table) :=
  fun k l i m => instr (cal.ending k l) (jobWire k l i) (dial k l m)

variable [Pilot] [Built] [Schedule] [Annual] [Paint]

section
variable [DeviceOK] [Scale] [WriterOK] [ScheduleOK] [DialAPI] [CabinetOK]
variable {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
include J

lemma imprint_ok {m : Hy Fld} (hm : ReadCost 0 m) :
    TableOK (trainK (jobWire k l i).dst) 0 (imprint k l i m) :=
  CabinetOK.unit (J.receives i).sends (DialAPI.dial_cost J hm)

lemma imprint_poly : ReadPoly (imprint k l i) :=
  fun _ hm => CabinetOK.poly (J.receives i).sends _
    ⟨hm.1.map (dial k l), fun t ht => DialAPI.dial_cost J (hm.2 t ht)⟩

lemma imprint_entry (c : Hy Chan) (a : Hy Input) (p : Hy Powers) :
    ReadPoly (fun m => imprint k l i m c a p) :=
  fun m hm =>
    (((imprint_poly J i m hm).map (LinearMap.proj c)).map (LinearMap.proj a)).map
      (LinearMap.proj p)

variable [BuiltOK]

omit [CabinetOK] in
lemma imprint_black [CabinetSense] (e : Ev (black l i = true))
    {m : Hy Fld} (hm : ReadCost (0.4*ι) m) :
    TableOK (trainK (jobWire k l i).dst) (1.8*ι)
      (imprint k l i m - head k l i (shade k l i m)) := by
  refine (CabinetSense.sense (J.receives i).sends
    (filter_all _ => (¡(settings J i).sensed).trans ¡e)
    (DialAPI.dial_cost J hm)).congr ?_
  filter_upwards [e, (settings J i).year, J.dst i, J.echo_test i,
    DialAPI.listen_sensor J (lane_dark e) m] with _ e y d z u
  rw [y, d, z, shade, ite_eq_left e, dye, u]; rfl

omit [Annual] [Paint] [DialAPI] in
lemma imprint_clear (e : Ev (¬ black l i = true)) (m : Hy Fld) :
    TableOK (trainK (jobWire k l i).dst) (0.8*ι)
      (imprint k l i 0 - head k l i (shade k l i m)) := by
  refine (CabinetOK.ordinary (J.receives i).sends
    (filter_all _ => (¡(settings J i).sensed).trans
      (Bool.eq_false_iff.mpr ¡e))).congr ?_
  filter_upwards [e] with _ e
  rw [shade, ite_eq_right e, head, one_smul, imprint, map_zero]

lemma imprint_close [CabinetSense]
    {m : Hy Fld} (hm : ReadCost (0.4*ι) m)
    {c : Hy Chan} (hc : Ev (c ∈ channels)) {a : Hy Input} (ha : Ev (a ∈ inputs))
    {p : Hy Powers} (hp : Ev (p ∈ powers order)) :
    Cost (opacity l i + 0.4*ι)
      (cap i (imprint k l i m c a p) - cap i (head k l i (shade k l i m) c a p)) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  by_cases e : Ev (black l i = true)
  · exact ((cap_cost (imprint_black J i e hm c hc a ha p hp) i).congr
      (.of_forall (map_sub ..))).mono
      (e.mono fun h => by rw [opacity, ite_eq_left h]; exact le_of_eq (by ring))
  have w : WeightOK (fun n => cap i (imprint k l i n c a p))
      (cap i (head k l i (shade k l i m) c a p)) := {
    bound := fun hu => (cap_cost (imprint_ok J i hu c hc a ha p hp) i).bound_one
    poly := fun n hn => (imprint_entry J i c a p n hn).map ((cap i).restrictScalars ℝ)
    approx := ((cap_cost (imprint_clear J i (ev_not.mpr e) m c hc a ha p hp) i).congr
      (.of_forall (map_sub ..))).bound
  }
  exact (weight_close w hm).gap.mono
    ((ev_not.mpr e).mono fun h => by rw [opacity, ite_eq_right h, zero_add])
end

/-! ## Compiled table -/

variable [Codec]

/-- The mask to apply after differentiation, at each channel and
monomial. All instruction/codec algebra has been performed already. -/
def tile : Hy (ℤ → Lane → Fin 4 → Fld → Chan → Key → Mask) :=
  fun k l i m c => slate k i (imprint k l i m c) (decodedSlots k l i m)

section
variable [Scale] [DeviceOK] [WriterOK] [ScheduleOK] [DialAPI] [CabinetOK] [CodecOK]
variable {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
include J

lemma tile_poly (c : Hy Chan) (r : Hy Key) :
    ReadPoly (fun m => tile k l i m c r) :=
  fun m hm => apoly_tally _ _ _
    (fun a _ p _ => imprint_entry J i c a p m hm)
    (fun _ ha j _ hr => (decoded_weight J i ha j hr).poly m hm) r

variable [BuiltOK]
variable {m : Hy Fld} {c : Hy Chan} {r : Hy Key}

lemma tile_shell [SpecTheory] (hm : ReadCost 0 m)
    (hc : Ev (c ∈ channels)) (hr : Std 1242 r) :
    Shell (depth i) 0 (tile k l i m c r) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  have q : Shell (trainK (jobWire k l i).dst) 0 (tile k l i m c r) :=
    (link J i).toRatios.shell (imprint_ok J i hm c hc)
      (fun _ ha j _ hs => .of_one ((decoded_weight J i ha j hs).bound hm)) hr
  exact ⟨filter_all _ => (¡(settings J i).depth) ▸ ¡q.fit, q.left, q.right⟩

variable [ShapesOK] [PilotOK] [CabinetSense] [ListenAPI]

lemma tile_lead (hm : ReadCost (0.4*ι) m)
    (hc : Ev (c ∈ channels)) (hr : Std 1242 r) :
    Cost (opacity l i + 0.4*ι)
      (cap i (tile k l i m c r) -
        impulse (shade k l i m * pilotAt k l i c) r * anchor i) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  exact ((link J i).toRatios.stable
    (fun a ha p hp =>
      ⟨head_cost J i (shade_cost J i hm) c a p, imprint_close J i hm hc ha hp⟩)
    (fun _ ha j _ hs => weight_close (decoded_weight J i ha j hs) hm) hr).congr
      ((clean_eq J i _ c r).mono (congrArg (fun y => _ - y)))
end

/-- Output of a write wire after decoding ending payloads. -/
def post : Hy (ℤ → Lane → Fin 4 → Fld → (Fin 4 → Spec1) → Signal) :=
  fun k l i n f =>
    shot (jobWire k l i) (cal.ending k l) (cal.yearOfStack k) n
      (fun j => decoded k l i j (rd k l n) (f j))

def strike : Hy (ℤ → Lane → Fin 4 → Fld → Chan → Spec1 → Spec1) :=
  fun k l i m c T u => ∑ r ∈ keys cpOrder order,
    (tile k l i m c r).1 (u / h k ^ sigma i) * demod (h k) (z k) (g k) r T u

lemma strike_wave [Scale] [DeviceOK] [WriterOK] [ScheduleOK]
    [DialAPI] [CabinetOK] [CodecOK] [BuiltOK] [SpecTheory]
    {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
    {f : Hy (Fin 4 → Spec1)} (hf : ∀ j : Hy (Fin 4), Tight (z k) (g k) (f j))
    (hp : Ev (Plateau f)) {u : Hy ℝ} (hu : Cost 0 u)
    {T : Hy Spec1} (hq : Quiet (syn (h k) (f 0) - T) u)
    {n : Hy Fld} (hm : ReadCost 0 (rd k l n))
    {c : Hy Chan} (hc : Ev (c ∈ channels))
    {a : Hy ℝ} (ha : Std YY a) :
    Cost a (syn (h k) (post k l i n f c) u - strike k l i (rd k l n) c T u) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  have s := settings J i
  let d : Hy (Fin 4 → Chan → Key → ℂ) :=
    fun j c r => Codec.decode k l i j (rd k l n) c r.1 r.2
  refine ((link J i).play_wave hf hp (d := d) ?_
    ((std_depth i).congr (s.depth.mono Eq.symm))
    (filter_all _ => (¡s.depth).symm ▸ ¡(depth_lower i))
    (imprint_ok J i hm) hc ha hu hq).of_eq ?_
  · intro j c hc r hr
    exact Cost.of_one ((CodecOK.entry J i j hc
      (hr.mono fun h => Finset.mem_range.mp (Finset.mem_product.mp h).1)
      (hr.mono fun h => Finset.mem_range.mp (Finset.mem_product.mp h).2)).bound hm)
  · filter_upwards [s.frame, DialAPI.dial_rd J i n] with _ e v
    have e' : post k l i n f = Spec.play (frm k i) (imprint k l i (rd k l n))
        (fun j c => decode cpOrder (z k) (g k) (d j c) (f j)) := by
      rw [post, shot, e, imprint, v]
      exact congrArg _ (funext fun j => funext fun c => decoded_eq ..)
    rw [e']; rfl

end

/-! ## Execution -/

section

variable [Session] {W : Work}

/-- Computable, early exponents such as β, etc. -/
structure Power (W : Work) (a : Hy ℝ) : Prop where
  std : Std ReaderLvl a
  comp : Comp (plan .low) W a

namespace Power
variable {a b : Hy ℝ}

lemma neg (ha : Power W a) : Power W (-a) :=
  ⟨ha.std.map Neg.neg, ha.comp.neg⟩

lemma add (ha : Power W a) (hb : Power W b) : Power W (a+b) :=
  ⟨ha.std.map₂ hb.std (·+·), ha.comp.add hb.comp⟩

lemma sub (ha : Power W a) (hb : Power W b) : Power W (a-b) :=
  ⟨ha.std.map₂ hb.std (·-·), ha.comp.sub hb.comp⟩

lemma mul (ha : Power W a) (hb : Power W b) : Power W (a*b) :=
  ⟨ha.std.map₂ hb.std (·*·), ha.comp.mul hb.comp⟩

lemma div (ha : Power W a) (hb : Power W b) (hp : Ev (1 ≤ b)) : Power W (a/b) :=
  ⟨ha.std.map₂ hb.std (·/·), ha.comp.div hb.comp (fun _ => .of_le (.of_forall zero_le_one) hp)⟩

lemma one : Power W 1 := ⟨.const _, .one⟩
lemma ofNat {n : ℕ} [n.AtLeastTwo] : Power W (OfNat.ofNat n) := ⟨.const _, .ofNat⟩

lemma half (ha : Power W a) : Power W (a/2) :=
  ha.div .ofNat (.of_forall (by norm_num))

lemma dec {m e : ℕ} {s : Bool} : Power W (OfScientific.ofScientific m s e) :=
  ⟨.const _, .decimal⟩

lemma nat {n : Hy ℕ} (h : Std ReaderLvl n) : Power W (Nat.cast n) :=
  ⟨h.map Nat.cast, .nat_std (h.mono (show ReaderLvl ≤ TicketLvl by decide))⟩

lemma inv (ha : Power W a) (hp : Ev (1 ≤ a)) : Power W a⁻¹ :=
  ⟨ha.std.map Inv.inv, ha.comp.inv fun _ => .of_le (.of_forall zero_le_one) hp⟩

lemma alpha : Power W α := ⟨by upar, alpha_comp⟩
lemma iota : Power W ι := ⟨by upar, iota_comp⟩
lemma delta : Power W δ := alpha.div .ofNat (by upar)
lemma beta : Power W β := (nat (by upar)).inv (by upar)
lemma sig0 : Power W σ0 := (nat (by upar)).inv (by upar)
lemma small : Power W e := (nat (by upar)).inv (by upar)

private lemma train {n : Hy ℕ} (hs : Std ReaderLvl n) (hp : Ev (1 ≤ 2*(n:ℝ))) :
    Power W ((1-2*ι)/(2*n)) :=
  (one.sub (ofNat.mul iota)).div (ofNat.mul (nat hs)) hp

lemma sigF : Power W σF := train (by upar) (by upar)
lemma sigE : Power W σE := train (by upar) (by upar)

lemma lift : Power W rho :=
  ((train (by upar) (by upar)).add (train (by upar) (by upar))).half

lemma pitch : Power W (1 - 0.82 * δ) := one.sub (dec.mul delta)

variable [Device] [DeviceOK] [RpowAPI] {k : Var ℤ}

lemma pow (ha : Power W a) (hk : PrintHere W k) : Comp (plan .low) W (h k ^ a) :=
  h_pow_comp hk ha.std ha.comp

lemma divide (ha : Power W a) (hk : PrintHere W k) {x : Var ℝ}
    (hx : Comp (plan .low) W x) :
    Comp (plan .low) W (x / h k ^ a) :=
  (hx.mul (ha.neg.pow hk)).congr (.of_all (by
    intros; rw [Real.rpow_neg (h_pos _).le, div_eq_mul_inv]))

lemma divideC (ha : Power W a) (hk : PrintHere W k) {x : Var ℂ}
    (hx : Comp (plan .low) W x) :
    Comp (plan .low) W (x / ((h k ^ a : ℝ) : ℂ)) :=
  (hx.mul_complex (ha.neg.pow hk).ofReal).congr (.of_all (by
    intros; rw [Real.rpow_neg (h_pos _).le, Complex.ofReal_inv, div_eq_mul_inv]))
end Power

section
variable [Shapes] [ShapesOK] [ShapesExec]

lemma comp_anchor (i : Fin 4) : Comp (plan .low) W (anchor i) := by
  unfold anchor
  split
  · refine (ShapesExec.mask .E Comp.zero (.of_all (by intros; norm_num))).2.pow_stage
      (show Std TicketLvl nE by upar) (fun _ => ?_)
    exact (Cost.std (std_anchor 0)).bound_one.mono Precision.low.sub_le
  exact Comp.one_complex

lemma comp_inv_anchor (i : Fin 4) : Comp (plan .low) W (anchor i)⁻¹ := by
  refine (comp_anchor i).inv_complex fun _ => ?_
  have s := ExactCost.std ((std_anchor i).map norm) ((anchor_ne i).mono norm_pos_iff.mpr)
  simpa only [Real.rpow_zero] using s.lower.mono Precision.low.sub_le
end

variable [Device] [DeviceOK]
variable {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} {l : Hy Lane}

lemma ratios_exec [RpowAPI] (hk : PrintHere W k) (i : Fin 4) :
    RatiosExec W (z k) (g k) (frm k i) where
  diff := Power.beta.divideC hk (Power.pitch.pow hk).ofReal
  span := Power.small.half.divideC hk (Power.beta.pow hk).ofReal
  mu _ := Power.pitch.divideC hk (Power.lift.divideC hk
    (Comp.I.mul_complex (h_comp hk).ofReal))

variable [Built] [WriterMap] [Schedule] [Annual] [Pass.Paint] [Meter] [Cabinet]
variable [DialAPI] [WriterOK] [ScheduleOK] [CabinetExec]

lemma imprint_exec (hk : WriteHere W k b s) (hl : Ev (l ∈ active)) (i : Fin 4)
    {m : Var Fld} (hm : ReadExec .low W (start k) m)
    (c : Hy Chan) (j : Hy Input) (p : Hy Powers) :
    MaskExec .low W (imprint k l i m c j p) := by
  let w : Hy Wire := endingWire b ((s,l),i)
  have eq : Here W (jobWire k l i = w) := hk.wire
  have send : ∀ [Point], Active W → Send w (cal.ending k l) (cal.yearOfStack k) := by
    intro _ a
    obtain ⟨h₁, h₂, h₃⟩ := ((hk.job hl a).receives i).sends
    refine ⟨?_, h₂, ?_⟩
    · filter_upwards [eq.ev a, h₁] with _ e h using e ▸ h
    · filter_upwards [eq.ev a, h₃] with _ e h using e ▸ h
  intro U e v hv hv'
  obtain ⟨h₁, h₂⟩ := CabinetExec.comp hk.toPrintHere.year (hk.toPrintHere.plate_ending hl)
    send (DialAPI.dial_exec hk.toPrintHere hl hm) c j p e v hv hv'
  unfold imprint
  exact ⟨h₁.congr (here_all by dsimp only; rw [¿(eq.mono e)]),
    h₂.congr (here_all by dsimp only; rw [¿(eq.mono e)])⟩

lemma tile_exec [Codec] [CodecExec] [RpowAPI]
    (hk : WriteHere W k b s) (hl : Ev (l ∈ active)) (i : Fin 4)
    {m : Var Fld} (hm : ReadExec .low W (start k) m)
    (c : Hy Chan) {r : Hy Key} (hr : Std 1242 r) :
    MaskExec .low W (tile k l i m c r) :=
  (ratios_exec hk.toPrintHere i).tally
    (fun a _ p _ => imprint_exec hk hl i hm c a p)
    (fun _ ha j _ h => CodecExec.comp hk hl i j hm
      (ha.mono fun h => (mem_inputs _).mp h _)
      (h.mono fun h => Finset.mem_range.mp (Finset.mem_product.mp h).1)
      (h.mono fun h => Finset.mem_range.mp (Finset.mem_product.mp h).2)) hr

end

/-! ## Mask Taylor polynomials -/

open scoped ContDiff

def series (n : ℕ) (x : ℂ) (c : ℕ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), ((j.factorial : ℂ)⁻¹ * x^j) * c j

lemma series_zero (n : ℕ) (c : ℕ → ℂ) : series n 0 c = c 0 := by
  rw [series, Finset.sum_range_succ']
  simp

open Set in
lemma remainder {f : Spec1} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x y : ℝ) :
    ∃ t ∈ uIcc x y,
      ‖f y - series n (↑(y-x)) (fun j => iteratedDeriv j f x)‖ ≤
        |y-x|^(n+1) * ‖iteratedDeriv (n+1) f t‖ := by
  rcases eq_or_ne x y with rfl | ne
  · exact ⟨x, left_mem_uIcc, by simp [series_zero]⟩
  have aux (j : ℕ) := hf.of_le (show (j : ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top)
  have rep (j : ℕ) {t : ℝ} (ht : t ∈ uIcc x y) :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ne) (aux j).contDiffAt ht
  obtain ⟨t, ht, h⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc
    (hf.continuous_iteratedDeriv (n+1) (WithTop.coe_le_coe.mpr le_top)).norm.continuousOn
  have e := taylor_within_apply f n (uIcc x y) x y
  simp only [rep _ left_mem_uIcc, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow] at e
  refine ⟨t, ht, ?_⟩
  rw [series, ← e, taylor_integral_remainder (aux _).contDiffOn, pow_succ, mul_right_comm]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => ?_
  have hz := uIoc_subset_uIcc hz
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, rep _ hz]
  refine mul_le_mul (le_trans (div_le_self (by positivity) ?_)
    (pow_le_pow_left₀ (abs_nonneg _) ?_ _)) (h hz) (norm_nonneg _) (by positivity)
  · exact le_trans (by exact_mod_cast n.factorial_pos) (le_abs_self _)
  exact abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hz right_mem_uIcc)

lemma extend (n : ℕ) :
    ∃ L : Spec1 →ₗ[ℂ] ℂ, ∀ f, ContDiff ℝ ∞ f → L f = iteratedDeriv n f 0 := by
  let s : Submodule ℂ Spec1 := {
    carrier := {f | ContDiff ℝ ∞ f}
    zero_mem' := by change ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)); exact contDiff_const
    add_mem' := fun {a b} (h : ContDiff ℝ ∞ a) (h' : ContDiff ℝ ∞ b) => h.add h'
    smul_mem' := fun c f (h : ContDiff ℝ ∞ f) => h.const_smul c }
  have h (f : s) : ContDiffAt ℝ n (f : Spec1) 0 :=
    ((show ContDiff ℝ ∞ _ from f.2).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  let l : s →ₗ[ℂ] ℂ := {
    toFun := fun f => iteratedDeriv n (f : Spec1) 0
    map_add' := fun f g => iteratedDeriv_add (h f) (h g)
    map_smul' := fun c f => iteratedDeriv_const_smul (h f) c }
  obtain ⟨L, e⟩ := l.exists_extend
  exact ⟨L, fun f hf => LinearMap.congr_fun e ⟨f,hf⟩⟩

def dot (i : Fin 4) (n : ℕ) : Mask →ₗ[ℂ] ℂ :=
  (extend n).choose.comp (chart i)

lemma chart_smooth (i : Fin 4) {m : Mask} {k : ℕ} (h : Fit k m) :
    ContDiff ℝ ∞ (chart i m) := by
  unfold chart; split
  · exact h.smooth_out
  exact h.smooth

lemma dot_eq (i : Fin 4) (n : ℕ) {m : Mask} {k : ℕ} (h : Fit k m) :
    dot i n m = iteratedDeriv n (chart i m) 0 :=
  (extend n).choose_spec _ (chart_smooth i h)

lemma dot_zero (i : Fin 4) {m : Mask} {k : ℕ} (h : Fit k m) :
    dot i 0 m = cap i m := by rw [dot_eq i 0 h, iteratedDeriv_zero]; rfl

@[upar_def] def steps : Hy ℕ := giant 1240

def fill : Hy (Fin 4 → Mask → ℂ → ℂ) :=
  fun i m x => series steps x (fun n => dot i n m)

section
variable [Scale] (i : Fin 4) {k : Hy ℕ} {m : Hy Mask} (h : Shell k 0 m)
include h

lemma dot_cost {n : Hy ℕ} (hn : Std YY n) : Cost 0 (dot i n m) :=
  (Cost.of_bound (chart_edge h i n hn 0 (.of_forall (by norm_num)))).of_eq
    (h.fit.mono (dot_eq i n))

open Set in
lemma fill_approx [Fact Scale.Ok] {x : Hy ℝ} (hx : Cost ι x) :
    Cost (20 * (A : ℝ)) (chart i m x - fill i m x) := by
  have lt : Ev (|x| ≤ 2) :=
    (hx.norm_lt (ExactCost.const (show (0:ℝ)<2 by norm_num)) (by upar)
      (by upar) (by upar)).mono le_of_lt
  obtain ⟨t, ht⟩ := ev_exists.mp (h.fit.mono fun h => remainder (chart_smooth i h) steps 0 x)
  have lt' : Ev (|t| ≤ 2) := by
    filter_upwards [lt, ht] with _ h ht
    rcases mem_uIcc.mp ht.1 with h'|h' <;> rw [abs_le] at h ⊢ <;> constructor <;> linarith only [h,h']
  have st : Std YY (steps + 1) := by upar
  have bound := (hx.abs.pow st).mul_right (Cost.of_bound (chart_edge h i _ st t lt')).norm
  refine (bound.mono (by upar)).of_le ?_
  filter_upwards [ht, h.fit] with _ ht f
  simpa only [fill, dot_eq i _ f, sub_zero] using ht.2
end

lemma dot_exec [Session] {W : Work} (i : Fin 4) {k : Var ℕ}
    {m : Var Mask} (h : MaskExec .low W m)
    (good : ∀ [Point], Active W → Shell k 0 m)
    {n : Hy ℕ} (hn : Std YY n) :
    Comp (plan .low) W (dot i n m) := by
  have small (x : Hy ℝ) (hx : x ≺[Budget.level TicketLvl] 1) : Ev (|x| ≤ 2) :=
    (show Ev (|x| < 1) by ugrow [hx]).mono fun h => le_trans h.le (by norm_num)
  have s := hn.mono (show YY ≤ TicketLvl by decide)
  refine (Comp.iteratedDeriv_gap (E := ℂ) (chart i m) (x := 0) s s
    ⟨1, .const _, .of_forall (mul_one _).ge⟩ ?_ ?_).congr ?_
  · intro _ a x hx _
    simp only [zero_add]
    have b := Cost.of_bound (chart_edge (good a) i (n+n) (by ustd [hn]) x (small x hx))
    exact ⟨(good a).fit.mono (fun f =>
      ((chart_smooth i f).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),
      b.bound_one.mono Precision.low.sub_le⟩
  · intro x cx hx
    simp only [zero_add]
    have p := h .rfl x cx (.of fun a => small x (hx a).1)
    unfold chart; split
    · exact p.2
    exact p.1
  · exact .of fun a => (good a).fit.mono (fun f => (dot_eq i n f).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Quill
