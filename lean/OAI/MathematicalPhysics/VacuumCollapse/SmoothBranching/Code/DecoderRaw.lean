module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Dither
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeDecoderScalar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Modes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Table

/-!
# Decoder blocks

See Cp4–5. Abstract from the whole circuit: the decoding instructions,
from **after** the seed, at one fixed job. There are quartic gates D(j)
and P(j). Wires D(j) → P(j) → D(j+1), along with direct wires
D(j) → D(j+1) for all needed harmonic modes, do one reset.
We use cpOrder resets, and a final wire gives the printed output.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param CPU CPU.Spec Cal

/-! ## Principal kernels -/

section

variable [Device] [UIdx]

def compactK (y : ℕ) (H : ℝ) (m : Spec1) : Spec1 :=
  widen (cal.h y / H) (cut (cal.h y ^ (-ι)) (core m))

def liftK (y : ℕ) (ap : Aperture) : Spec1 :=
  compactK y (cal.h y ^ liftσ ap) (moment 0)

end

def logicOrder [UIdx] (ap : Aperture) : ℕ :=
  2 * apM ap * nLogic

def logicMask [Shapes] [UIdx] (ap : Aperture) : Mask :=
  shape ap ^ nLogic

def logicK [Device] [Shapes] [UIdx] (y : ℕ) (ap : Aperture) : Spec1 :=
  compactK y (cal.h y ^ apσ ap) (logicMask ap).1

def kernels [Device] [Shapes] [UIdx] (y : ℕ) : Kernels where
  lift := liftK y .R
  r := logicK y .R
  s := logicK y .S
  f := logicK y .F

class KernelsAPI : Prop where
  liftK_ok [Device] [DeviceOK] [Scale] {y : Hy ℕ} (hy : AliveYear y)
    (ap : Hy Aperture) : RefKernel (liftσ ap) (liftK y ap)
  logicK_ok [Device] [DeviceOK] [Shapes] [ShapesOK] [Scale]
    {y : Hy ℕ} (hy : AliveYear y)
    (ap : Hy Aperture) : RefKernel (apσ ap) (logicK y ap)

export KernelsAPI (liftK_ok logicK_ok)

theorem kernels_ok [Device] [DeviceOK] [Shapes] [ShapesOK] [Scale] [KernelsAPI]
    {y : Hy ℕ} (hy : AliveYear y) : KernelOK (kernels y) :=
  ⟨liftK_ok hy .R, logicK_ok hy .R, logicK_ok hy .S, logicK_ok hy .F⟩

/-! ## Graph -/

namespace Decoder

inductive Dot
  | d (j : ℕ)
  | p (j : ℕ)
  deriving DecidableEq, Inhabited

def Dot.ap : Dot → Aperture
  | .d _ => .S
  | .p _ => .I

abbrev Port := Option (Dot × Fin 4)

def portAp : Port → Aperture
  | some (x,_) => x.ap
  | none => .F

inductive Op
  | rise (j : ℕ) (s : Fin 4)
  | fall (j : ℕ) (s : Fin 4)
  | direct (j : ℕ) (s : Fin 4) (k : Mode)
  | out
  deriving DecidableEq, Inhabited

def Op.dst : Op → Port
  | .rise j s => some (.p j, s)
  | .fall j s | .direct j s _ => some (.d (j+1), s)
  | .out => none

section
variable [UIdx]

def modes (j : ℕ) : Finset Mode := stampModes (stampM j * 12)

def Op.src : Op → Dot
  | .rise j _ | .direct j _ _ => .d j
  | .fall j _ => .p j
  | .out => .d cpOrder

def Op.factor (gain : ℂ) : Op → ℂ
  | .rise .. => 1
  | .fall .. => -1/3
  | .direct j _ k => 4/3 * stampCoeff (stampM j * 12) k
  | .out => gain

def Op.delay [Device] (y : ℕ) : Op → ℝ
  | .direct _ _ k => cal.h y * grid.stampRate y k
  | .out => cal.h y * grid.heteroRate y
  | _ => 0

def Op.frame [Device] (op : Op) (y : ℕ) : Frame where
  h := cal.h y
  hIn := cal.h y
  H := cal.h y ^ apσ (portAp op.dst)
  HIn := fun _ => cal.h y ^ liftσ op.src.ap
  span := cal.h y ^ (e/2)
  d := 0
  ξ := op.delay y

open Finset

def dots : Finset Dot :=
  (range (cpOrder+1)).image Dot.d ∪ (range cpOrder).image Dot.p

def ports : Finset Port :=
  insert none ((dots ×ˢ univ).image some)

def ops : Finset Op :=
  insert .out ((range cpOrder).biUnion fun j => univ.biUnion fun s =>
    insert (.rise j s) (insert (.fall j s) ((modes j).image (Op.direct j s))))

@[simp] lemma d_mem (j) : Dot.d j ∈ dots ↔ j ≤ cpOrder := by
  simp [dots]

@[simp] lemma p_mem (j) : Dot.p j ∈ dots ↔ j < cpOrder := by simp [dots]

@[simp] lemma none_mem : none ∈ ports := mem_insert_self ..

@[simp] lemma some_mem (p : Dot × Fin 4) : some p ∈ ports ↔ p.1 ∈ dots := by simp [ports]

@[simp] lemma rise_mem (j s) : Op.rise j s ∈ ops ↔ j < cpOrder := by simp [ops]

@[simp] lemma fall_mem (j s) : Op.fall j s ∈ ops ↔ j < cpOrder := by simp [ops]

@[simp] lemma direct_mem (j s k) :
    Op.direct j s k ∈ ops ↔ j < cpOrder ∧ k ∈ modes j := by cases k; simp [ops]

@[simp] lemma out_mem : Op.out ∈ ops := mem_insert_self ..

lemma src_mem {op : Op} (h : op ∈ ops) : op.src ∈ dots := by
  cases op with
  | rise j s => exact (d_mem _).mpr ((rise_mem _ _).mp h).le
  | fall j s => exact (p_mem _).mpr ((fall_mem _ _).mp h)
  | direct j s k => exact (d_mem _).mpr ((direct_mem _ _ _).mp h).1.le
  | out => exact (d_mem _).mpr le_rfl

lemma dst_mem {op : Op} (h : op ∈ ops) : op.dst ∈ ports := by
  cases op with
  | rise j s => exact (some_mem _).mpr ((p_mem _).mpr ((rise_mem _ _).mp h))
  | fall j s => exact (some_mem _).mpr ((d_mem _).mpr ((fall_mem _ _).mp h))
  | direct j s k => exact (some_mem _).mpr ((d_mem _).mpr ((direct_mem _ _ _).mp h).1)
  | out => exact none_mem

end

lemma std_cpOrder : Std 1221 cpOrder :=
  (std_giant (k := 1220) (by decide)).mono (by decide)

lemma std_stampM : Std 1221 stampM :=
  (std_giant (k := 1221) (by decide)).map (fun m j => m * 16^j)

lemma std_modes : Std 1221 modes :=
  std_stampM.map (fun m j => stampModes (m j * 12))

lemma std_dots : Std 1221 dots := by
  unfold dots
  ustd [std_cpOrder]

lemma std_ports : Std 1221 ports := by
  unfold ports
  ustd [std_dots]

lemma std_ops : Std 1221 ops := by
  unfold ops
  ustd [std_cpOrder, std_modes]

/-! ## Running -/

abbrev Slots := Fin 4 → Signal

/-- Evaluation on each wire. -/
abbrev Runner := Op → Slots → Signal

namespace Runner

def halfway (f : Runner) (j : ℕ) (x : Slots) : Slots :=
  fun s => f (.rise j s) x

variable [UIdx]

def bypass (f : Runner) (j : ℕ) (x : Slots) : Slots :=
  fun s => ∑ k ∈ modes j, f (.direct j s k) x

def reset (f : Runner) (j : ℕ) (x : Slots) : Slots :=
  fun s => f (.fall j s) (f.halfway j x) + f.bypass j x s

def stage (f : Runner) (x : Slots) : ℕ → Slots
  | 0 => x
  | j+1 => f.reset j (stage f x j)

def run (f : Runner) (x : Slots) : Signal :=
  f .out (f.stage x cpOrder)

end Runner

end Decoder

/-- One decoder block. Tags and joins are carried for comparison;
among them only D₀ tags can affect compiled coefficients. -/
structure Decoder where
  tag : Decoder.Port → Chan → ℂ
  joinCoeff : Decoder.Dot → Input → ℂ
  table : Decoder.Op → Table

namespace Decoder

def embed (d : Decoder) (p : Port) (f : Spec1) : Signal :=
  fun c => d.tag p c • f

def atD (d : Decoder) (j : ℕ) (f : Spec1) : Slots :=
  fun s => d.embed (some (.d j, s)) f

def act [Device] [UIdx] (d : Decoder) (y : ℕ) : Runner :=
  fun op => play (op.frame y) (d.table op)

def run [Device] [UIdx] (d : Decoder) (y : ℕ) : Slots → Signal :=
  (d.act y).run

def lead [Shapes] [UIdx] (d : Decoder) (gain : ℂ) (op : Op) : Table :=
  fun c i p => if p = 0 then
    (op.factor gain * d.joinCoeff op.src i * d.tag op.dst c) • logicMask (portAp op.dst)
  else 0

/-! ## Hypotheses -/

variable [Scale]

/-- Unit cost bounds for use with block orders and compilation. -/
structure OK (d : Hy Decoder) : Prop where
  tag (p : Hy Port) (hp : Ev (p ∈ ports)) (c : Hy Chan) (hc : Ev (c ∈ channels)) :
    ‖d.tag p c‖ ≲[sub] 1
  table (op : Hy Op) (ho : Ev (op ∈ ops)) :
    TableOK (logicOrder (portAp op.dst)) 0 (d.table op)

/-- Approximation hypotheses to invoke decoder accuracy.
We only need this when the actual behavior, or the leading term
of a compiled coefficient, is at issue. -/
structure Calibrated [Shapes] (d : Hy Decoder) (g : Hy ℂ) : Prop where
  join (v : Hy Dot) (hv : Ev (v ∈ dots)) (i : Hy Input) (hi : Ev (i ∈ inputs)) :
    ‖d.joinCoeff v i‖ ≲[sub] 1
  normed (v : Hy Dot) (hv : Ev (v ∈ dots)) :
    Ev (∑ i ∈ inputs, d.joinCoeff v i * quad (fun s => d.tag (some (v,s)) (i s)) = 1)
  approx (op : Hy Op) (ho : Ev (op ∈ ops)) :
    TableOK (logicOrder (portAp op.dst)) (0.8*ι) (d.table op - d.lead g op)

/-- Input to the reset chain: nearly a stamped bit. -/
structure Start (y : Hy ℕ) (d : Hy Decoder) (bits : Hy (ℤ → Bool))
    (x : Hy Slots) : Prop where
  unit (s : Hy (Fin 4)) : SignalOK 0 (x s)
  near (s : Hy (Fin 4)) (c : Hy Chan) (hc : Ev (c ∈ channels)) (q : Hy ℝ) :
    ‖x s c q - d.atD 0 (stamped y stampOrder bits) s c q‖ ≲[sub] hh ^ (0.25*ι)

end Decoder

/-! ## Decoding API -/

/-- Compile a decoder to differential coefficients.
Only valid coefficient indices (powers and derivatives under cpOrder,
channel in channels) are used. -/
class DecoderData [Device] where
  decode : Hy (Decoder → ℕ → Chan → ℕ → ℕ → ℂ)

export DecoderData (decode)

open Decoder

structure DecodeOK [Device] [Shapes] [DecoderData] [Scale]
    (y : Hy ℕ) (d : Hy Decoder) : Prop where
  /-- Control even without the leading term hypotheses. -/
  bound (c : Hy Chan) (hc : Ev (c ∈ channels))
    (a b : Hy ℕ) (ha : Ev (a < cpOrder)) (hb : Ev (b < cpOrder)) :
    ‖decode d y c a b‖ ≲[sub] 1

  leading (h : Calibrated d (printGain finalM))
    (c : Hy Chan) (hc : Ev (c ∈ channels))
    (a b : Hy ℕ) (ha : Ev (a < cpOrder)) (hb : Ev (b < cpOrder)) :
    ‖decode d y c a b - (if a = 0 ∧ b = 0 then d.tag none c else 0)‖ ≲[sub] hh ^ (0.8*ι)

  /-- Marking the edge in a guard job. -/
  mark (h : Calibrated d (grid.guardGain finalM))
    {x : Hy Slots} (hx : Start y d (grid.guardBit y) x)
    (c : Hy Chan) (hc : Ev (c ∈ channels)) (q : Hy ℝ) :
    ‖d.run y x c q - d.embed none (guardTarget y (kernels y)) c q‖ ≲[sub] hh ^ (0.8*ι)

  /-- Clearance on muted jobs. -/
  off {x : Hy Slots} (hx : Start y d (fun _ => false) x)
    (c : Hy Chan) (hc : Ev (c ∈ channels)) (q : Hy ℝ) :
    ‖d.run y x c q‖ ≲[sub] hh ^ (30 * (A:ℝ))

  /-- Print accuracy with actual dithered bits. -/
  accurate (h : Calibrated d (printGain finalM))
    {g : Hy Spec1} (hg : RequestOK y g)
    {bits : Hy (ℤ → Bool)} (hb : Ev (BitsFit y bits))
    {w : Hy FilterShape} (hw : Std YY w) (ho : Ev (w.Order cpOrder))
    (hd : Ev (w.Good grid y (cal.h y ^ (40 * (A:ℝ))) g bits))
    {x : Hy Slots} (hx : Start y d bits x)
    (c : Hy Chan) (hc : Ev (c ∈ channels)) (q : Hy ℝ) :
    ‖d.run y x c q - diffRead y g (decode d y c) q‖ ≲[sub] hh ^ (20 * (A:ℝ))

class DecoderAPI [Device] [DecoderData] : Prop where
  decode_ok [DeviceOK] [Shapes] [ShapesOK] [Scale]
    {y : Hy ℕ} (hy : AliveYear y) {d : Hy Decoder} (hok : OK d) :
    DecodeOK y d

export DecoderAPI (decode_ok)

/-! ## Execution

`APoly` is needed for reader dependence.
Coefficients can be chosen exactly polynomial in tags and tables,
without assuming bounds on that polynomiality test.
The `Comp` clause, separately, requires bounds.
-/

open Feas

class ProfileExec : Prop where
  printGain_comp [Session] (p : Precision) (W : Work) :
    Comp (plan p) W (printGain finalM)
  guardGain_comp [Session] (p : Precision) (W : Work) :
    Comp (plan p) W (grid.guardGain finalM)

export ProfileExec (printGain_comp guardGain_comp)

structure Decoder.ArcOK (d : Hy (ℝ → Decoder)) : Prop where
  tag (s : Hy (Fin 4)) (c : Hy Chan) (hc : Ev (c ∈ channels)) :
    APoly (fun t => (d t).tag (some (.d 0, s)) c)
  table (op : Hy Op) (ho : Ev (op ∈ ops)) (c : Hy Chan) (hc : Ev (c ∈ channels))
    (i : Hy Input) (hi : Ev (i ∈ inputs)) (p : Hy Powers) (hp : Ev (p ∈ powers order)) :
    APoly (fun t => (d t).table op c i p)

structure Decoder.Access [Session] (W : Work) (d : Var Decoder) : Prop where
  tag (s : Hy (Fin 4)) (c : Hy Chan) (hc : Ev (c ∈ channels)) :
    Comp (plan .low) W (d.tag (some (.d 0, s)) c)
  table (op : Hy Op) (ho : Ev (op ∈ ops)) (c : Hy Chan) (hc : Ev (c ∈ channels))
    (i : Hy Input) (hi : Ev (i ∈ inputs)) (p : Hy Powers) (hp : Ev (p ∈ powers order))
    {U : Work} (hU : U ⊒[model] W)
    {v : Var ℝ} (hv : Comp (plan .low) U v) (hv' : Here U (|v| ≤ 2)) :
    Comp (plan .low) U ((d.table op c i p).1 v) ∧
    Comp (plan .low) U ((d.table op c i p).2 v)

class DecoderExec [Device] [DecoderData] : Prop where
  decode_apoly (y : Hy ℕ) {d : Hy (ℝ → Decoder)} (hd : ArcOK d)
    (c : Hy Chan) (hc : Ev (c ∈ channels))
    (a b : Hy ℕ) (ha : Ev (a < cpOrder)) (hb : Ev (b < cpOrder)) :
    APoly (fun t => decode (d t) y c a b)

  decode_comp [DeviceOK] [Session] {W : Work} {y : Var ℕ} {d : Var Decoder}
    (hy : ∀ [Point], Active W → AliveYear y)
    (hw : Comp (plan .low) W (cal.h y))
    (hd : ∀ [Point], Active W → OK d)
    (h : Access W d)
    (c : Hy Chan) (hc : Ev (c ∈ channels))
    (a b : Hy ℕ) (ha : Ev (a < cpOrder)) (hb : Ev (b < cpOrder)) :
    Comp (plan .low) W (decode d y c a b)

export DecoderExec (decode_apoly decode_comp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
