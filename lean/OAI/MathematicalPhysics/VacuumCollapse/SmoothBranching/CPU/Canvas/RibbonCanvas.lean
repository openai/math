module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.ReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Construction of clean Ribbon faces

From an Hb sample:

* Phase and center at each socket are literal readings.
* At a link the side chart is also lifted from the reading, shared.
  At gate arms choose any two transverse spatial coordinate axes by
  transversality at generic, and keep using the same axes.
* At write keep a copy of the comoving labels scaled to the write
  event, and also the quotient polynomial. We read the relative
  normalization off a single time component.

See also Hb6, Ci. Here we implement the recipe and prove the basic
calculations on plain samples.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas

set_option autoImplicit false
@[expose] public section
noncomputable section
section
open SmoothBranching.Extensions

open Code Hb Stab Ultra Param _root_.Matrix _root_.Filter
open Stab.Display (cmd)
open Colors (sample labels)
open Stab.Scope (rates)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology _root_.ContDiff

set_option genSizeOf false
set_option genInjectivity false

/-! ## Recipe -/

abbrev Axes := Arm → Fin 3

def axes (s : Sample) : Axes :=
  fun a => Classical.epsilon fun i => sp (grad (s.U (.arm a)) (s.gate a.gate)) i ≠ 0

def off (i : Fin 3) : V 3 →L[ℝ] V 2 :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i.succAbove j)

section
variable (o : Axes) (d : Design) (s : Sample)

def sides : Socket → V 3 → V 2
  | .arm a => off (o a)
  | .link e _ => linkLat d s.z e

def leaf (x : Socket) : Face := Face.complete {
  center := s.event x.cord
  phase := s.U x
  side := fun y => sides o d s x (y - sp (s.event x.cord))
  pos := 0 }

def hinge (g : Gate) : Hinge :=
  ⟨s.gate g, fun i => leaf o d s (.arm (.mk g i))⟩

/-- Four gate inputs. -/
def inputs (g : Gate) (y : V 4) (i : Fin 4) : ℝ := s.U (.arm (.into ⟨g, i⟩)) y

/-- To gate coordinates, used at write. -/
def affine (g : Gate) (x : V 4) : V 4 :=
  (s.frame g)⁻¹ *ᵥ (x - s.gate g)

def swatch (g : Gate) (v : V 4 → ℝ) :=
  ((s.frame g)ᵀ *ᵥ grad v (s.gate g)) 0

def fuse (g : Gate) (v : V 4 → ℝ) (y : V 4 → V 2) : RedFuse :=
  let a := (swatch s g v)⁻¹
  let b := fun x => a * quotient d s.z g (affine s g x)
  { V := v
    Y := y
    T := fun x => inputs s g x 0 + v x * b x
    B := b
    a := a }

end

/-! ### Implementation -/

section
variable [Bench] [Venue] [Display]

def basis [Stock] : Hy Axes := axes (sample generic)

variable [Scope]

def wash (θ : Turf) (s : Station) (g : Gate) (x : V 4) : V 3 :=
  (rates s).dil ((sample s).gate g 0) * labels θ s x

def ink (θ : Turf) (s : Station) (g : Gate) : RedFuse :=
  fuse (cmd s).job.d (sample s) g
    (fun x => wash θ s g x 0) (fun x => sp (wash θ s g x))

variable [Stock] [Cal.Device]

@[instance_reducible] def colors : Colors where
  face s x i := (leaf basis (cmd s).job.d (sample s) x).echo (cal.time i)
  mark s g i := (sample s).gate g + tx (cal.time i) 0
  red s g i := (ink turf s g).echo (cal.time i)
  frame s := (sample s).frame
  scale s := (sample s).scale

class Brush [Colors] : Prop where
  face [UIdx] (s x i) : Colors.face s x i =
    (leaf basis (cmd s).job.d (sample s) x).echo (cal.time i)
  mark [UIdx] (s g i) : Colors.mark s g i = (sample s).gate g + tx (cal.time i) 0
  red [UIdx] (s g i) : Colors.red s g i = (ink turf s g).echo (cal.time i)
  frame [UIdx] (s) : Colors.frame s = (sample s).frame
  scale [UIdx] (s) : Colors.scale s = (sample s).scale

theorem brush : @Brush _ _ _ _ _ _ colors := by
  let := colors
  constructor <;> intros <;> rfl

namespace Brush
variable [Colors] [Brush] [UIdx] (s : Station) (x : Socket) (g : Gate)

lemma face₀ : Colors.face s x 0 = leaf basis (cmd s).job.d (sample s) x := by
  rw [face, Calendar.time_zero, Face.echo_zero]

lemma mark₀ : Colors.mark s g 0 = (sample s).gate g := by
  rw [mark, Calendar.time_zero, tx_zero_zero, add_zero]

lemma red₀ : Colors.red s g 0 = ink turf s g := by
  rw [red, Calendar.time_zero, RedFuse.echo_zero]

lemma hinge_echo (i : ℤ) : Colors.hinge s g i =
    (hinge basis (cmd s).job.d (sample s) g).echo (cal.time i) := by
  simp only [Colors.hinge, mark, face]
  rfl

lemma hinge₀ : Colors.hinge s g 0 = hinge basis (cmd s).job.d (sample s) g := by
  rw [hinge_echo, Calendar.time_zero, Hinge.echo_zero]

lemma face_add (i j : ℤ) :
    Colors.face s x (i+j) = (Colors.face s x i).echo (cal.time j) := by
  rw [face, face, Calendar.time_add, Face.echo_add]

lemma hinge_add (i j : ℤ) :
    Colors.hinge s g (i+j) = (Colors.hinge s g i).echo (cal.time j) := by
  rw [hinge_echo, hinge_echo, Calendar.time_add, Hinge.echo_add]

lemma mark_add (i j : ℤ) :
    Colors.mark s g (i+j) = Colors.mark s g i + tx (cal.time j) 0 :=
  congrArg Hinge.mark (hinge_add s g i j)

lemma red_add (i j : ℤ) :
    Colors.red s g (i+j) = (Colors.red s g i).echo (cal.time j) := by
  rw [red, red, Calendar.time_add, RedFuse.echo_add]

lemma coords (x) : tx ((Colors.red s g 0).V x) ((Colors.red s g 0).Y x) =
    (rates s).dil (Colors.mark s g 0 0) * labels turf s x := by
  rw [red₀, mark₀]
  exact tx_sp (wash turf s g x)

lemma axes (a : Arm) (i : ℤ) (x : V 3) :
    let f := Colors.face s (.arm a) i
    f.side (sp f.center + x) = off (basis a) x := by
  dsimp only
  rw [face, Face.sp_center_echo, Face.side_echo]
  change off _ (_ - sp _) = _
  exact congrArg _ (add_sub_cancel_left _ _)

lemma match_T (i : ℤ) (x) :
    (Colors.red s g i).T x = (Colors.hinge s g i).U x 0 +
      (Colors.red s g i).V x * (Colors.red s g i).B x := by
  rw [red, hinge_echo]
  rfl

end Brush
end

lemma std_basis [Bench] [Venue] [Display] [Stock] [StockOK] : Std YY basis :=
  StockOK.std_generic.map (axes ∘ sample)

namespace Brush
variable [Bench] [Venue] [Display] [Scope] [Stock] [Cal.Device] [Colors] [Brush]

lemma std_frame : Std YY Colors.frame := by
  have : ∀ [UIdx], Colors.frame = fun s => (sample s).frame := fun {_} => funext frame
  simp only [this]
  exact .const _

lemma std_scale : Std YY Colors.scale := by
  have : ∀ [UIdx], Colors.scale = fun s => (sample s).scale := fun {_} => funext scale
  simp only [this]
  exact .const _

variable [Cal.DeviceOK]

lemma std_mark : Std YY Colors.mark := by
  change Std YY (fun s g i => Colors.mark s g i)
  simp only [mark]
  ustd [std_cal_time]

lemma std_red (h : Std YY turf) : Std YY Colors.red := by
  change Std YY (fun s g i => Colors.red s g i)
  simp only [red]
  ustd [std_cal_time, h]

lemma std_face [StockOK] : Std YY Colors.face := by
  change Std YY (fun s x i => Colors.face s x i)
  simp only [face]
  ustd [std_cal_time, std_basis]

end Brush

/-! ## Leaf reductions -/

section
variable (o : Axes) (d : Design) (s : Sample) (x : Socket)

lemma center : (leaf o d s x).center = s.event x.cord := rfl

lemma phase : (leaf o d s x).phase = s.U x := rfl

lemma side : (leaf o d s x).side = fun y => sides o d s x (y - sp (s.event x.cord)) := rfl

lemma complete : (leaf o d s x).complete = leaf o d s x := rfl

lemma mark (g : Gate) : (hinge o d s g).mark = s.gate g := rfl

lemma arms (g : Gate) (i) : (hinge o d s g).arm i = leaf o d s (.arm (.mk g i)) := rfl

lemma centers (g : Gate) (i) : ((hinge o d s g).arm i).center = s.gate g := by
  cases i <;> rfl

lemma sides_arm (a) : sides o d s (.arm a) = off (o a) := rfl

lemma sides_link (e b) : sides o d s (.link e b) = linkLat d s.z e := rfl

variable [ReadingAPI]

lemma sides_zero : sides o d s x 0 = 0 := by
  cases x with
  | arm a => exact map_zero (off (o a))
  | link e _ => exact ReadingAPI.linkLat_zero d s.z e

lemma side_zero : (leaf o d s x).side (sp (leaf o d s x).center) = 0 := by
  simp only [center, side, sub_self, sides_zero]

lemma cd_sides : ContDiff ℝ ∞ (sides o d s x) := by
  cases x with
  | arm a => exact (off (o a)).contDiff
  | link e _ => exact ReadingAPI.cd_linkLat d s.z e

lemma cd_side : ContDiff ℝ ∞ (leaf o d s x).side :=
  (cd_sides o d s x).comp (contDiff_id.sub contDiff_const)

end

/-! ## Nondegeneracy -/

lemma jacdet_from_ker {n : ℕ} {f : V n → V n} {x}
    (h : ∀ v, fderiv ℝ f x v = 0 → v = 0) : (jacmat f x).det ≠ 0 := by
  intro e
  obtain ⟨v, hv, hk⟩ := exists_mulVec_eq_zero_iff.mpr e
  rw [jacmat_mulVec] at hk
  exact hv (h v hk)

lemma diff_tx {m n : ℕ} {f : V m → ℝ} {g : V m → V n} {x}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v) :
    fderiv ℝ (fun y => tx (f y) (g y)) x v = tx (fderiv ℝ f x v) (fderiv ℝ g x v) :=
  DFunLike.congr_fun ((txCLE n).hasFDerivAt.comp x (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).fderiv v

lemma tx_null {n : ℕ} {s : ℝ} {v : V n} (h : tx s v = 0) : s = 0 ∧ v = 0 :=
  ⟨congrFun h 0, by rw [← sp_tx s v, h]; rfl⟩

private lemma leaf_det_from_sp [ReadingAPI] (o d s x)
    (hu : DifferentiableAt ℝ (s.U x) (s.event x.cord))
    (h : ∀ w, sp (grad (s.U x) (s.event x.cord)) ⬝ᵥ w = 0 →
      fderiv ℝ (sides o d s x) 0 w = 0 → w = 0) :
    (jacmat (leaf o d s x).chart (leaf o d s x).center).det ≠ 0 := by
  refine jacdet_from_ker fun v hk => ?_
  let p := s.event x.cord
  let g := sides o d s x
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let z := fun y => spCLM 3 y - sp p
  have zp : z p = 0 := sub_self _
  have dz : HasFDerivAt z (spCLM 3) p := (spCLM 3).hasFDerivAt.sub_const _
  have dg : DifferentiableAt ℝ g (z p) := (cd_sides ..).differentiable (by simp) _
  change fderiv ℝ (fun y => tx (L y - p 0) (tx (s.U x y) ((g ∘ z) y))) p v = 0 at hk
  have c := dg.comp _ dz.differentiableAt
  rw [diff_tx (L.differentiableAt.sub_const _) (hu.tx c), diff_tx hu c, fderiv_sub_const, L.fderiv,
    fderiv_comp _ dg dz.differentiableAt, zp, dz.fderiv, ← grad_dot] at hk
  obtain ⟨h₀ : v 0 = _, hk⟩ := tx_null hk
  obtain ⟨h₁, h₂⟩ := tx_null hk
  rw [← tx_sp v, h₀, Bichar.dot_tx_zero] at h₁
  rw [← tx_sp v, h₀, h _ h₁ h₂, tx_zero_zero]

private lemma off_kernel {i : Fin 3} {d w : V 3} (hd : d i ≠ 0)
    (hu : d ⬝ᵥ w = 0) (hw : off i w = 0) : w = 0 := by
  have hz (j) : w (i.succAbove j) = 0 := congrFun hw j
  rw [dotProduct, Fin.sum_univ_succAbove _ i] at hu
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero] at hu
  exact funext (Fin.succAboveCases i ((mul_eq_zero.mp hu).resolve_left hd) hz)

structure Registered (j : Job) (s : Sample) (tilt : TiltKey → ℝ) : Prop where
  good : j.Good
  top : j.tier = .top
  regular : s.Regular j
  margins : s.Margins j
  rows : s.ZeroRows j tilt

lemma cut_zero (z e) : linkCut z e 0 = linkEvent z e := by
  rw [linkCut, tx_zero_zero, add_zero]

lemma cd_cut (z e) {m : ℕ∞ω} : ContDiff ℝ m (linkCut z e) :=
  contDiff_const.add (contDiff_const.tx contDiff_id)

namespace Registered
variable {j : Job} {s : Sample} {tilt} (h : Registered j s tilt)
include h

lemma depth : j.depth = j.d.J := Job.depth_of_top h.top

lemma diff_U {x} (hx : x ∈ j.c.sockets) : DifferentiableAt ℝ (s.U x) (s.event x.cord) :=
  (h.regular.cd_U x hx).differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt h.good.depth)

lemma grad_sp {x} (hx : x ∈ j.c.sockets) : sp (grad (s.U x) (s.event x.cord)) ≠ 0 := by
  have ho := (h.regular.optical _ hx).self_of_nhds
  exact Bichar.Wav.sp_ne ⟨ho.1, ho.2⟩
    (h.regular.metric _ (j.c.mem_sockets.mp hx)).sliced_near.self_of_nhds

lemma cd_cutPhase {e} (he : e ∈ j.c.links) (b) :
    ContDiffAt ℝ j.d.J (s.cutPhase e b) 0 := by
  rw [← h.depth]
  refine ContDiffAt.comp 0 ?_ (cd_cut ..).contDiffAt
  rw [cut_zero]
  exact h.regular.cd_U _ (j.c.link_mem_sockets.mpr he)

variable [ReadingAPI]

private lemma link_kernel {e} (he : e ∈ j.c.links) (w)
    (hu : sp (grad (s.U (.link e .stable)) (linkEvent s.z e)) ⬝ᵥ w = 0)
    (hs : fderiv ℝ (linkLat j.d s.z e) 0 w = 0) : w = 0 := by
  apply (h.margins.link _ he).1
  rw [map_zero]
  have hdu := (h.cd_cutPhase he .stable).differentiableAt
    (by exact_mod_cast (lt_of_lt_of_le (by decide) h.good.J).ne')
  have hdl := (ReadingAPI.cd_linkLat j.d s.z e).differentiable (by simp) 0
  -- use ReadingAPI formula to get first component, differentiation to get side
  generalize hv : fderiv ℝ (s.linkCoords j.d e) 0 w = v
  have a : v 0 = 0 := by
    rw [← hv, ReadingAPI.fderiv_linkCoords h.good h.regular he, tx_zero, hu]
  have b : sp v = 0 := by
    rw [← hv]
    unfold Sample.linkCoords
    rw [diff_tx (hdu.sub_const _) hdl, sp_tx, hs]
  rw [← tx_sp v, a, b, tx_zero_zero]

omit h in
lemma leaf_det (h : Registered j s 0) {x} (hx : x ∈ j.c.sockets) :
    let f := leaf (axes s) j.d s x
    (jacmat f.chart f.center).det ≠ 0 := by
  refine leaf_det_from_sp _ _ _ _ (h.diff_U hx) ?_
  cases x with
  | arm a =>
    have ha : sp (grad (s.U (.arm a)) (s.gate a.gate)) (axes s a) ≠ 0 :=
      Classical.epsilon_spec (Function.ne_iff.mp (h.grad_sp hx))
    rw [sides_arm, (off _).fderiv]
    exact fun _ => off_kernel ha
  | link e b =>
    have he := j.c.link_mem_sockets.mp hx
    rw [Socket.cord, Sample.event, sides_link]
    cases b with
    | stable => exact h.link_kernel he
    | unstable =>
      rw [ReadingAPI.link_grad h.good h.regular h.rows he]
      exact h.link_kernel he

end Registered

/-! ## Gate identities -/

/-- The design properties needed specifically at logic gates. -/
structure LogicDesign (d : Design) (g : Gate) (r : ℝ) : Prop where
  balance : d.phase g none = r • ∑ i, sign i • d.phase g (some i)
  indep : LinearIndependent ℝ (fun i => d.phase g (some i))

lemma det_via_frame {f : V 4 → V 4} {x} (hf : DifferentiableAt ℝ f x) (F : Mat 4 4)
    (h : LinearIndependent ℝ (fun i => Fᵀ *ᵥ grad (fun y => f y i) x)) :
    (jacmat f x).det ≠ 0 := by
  have e : (jacmat f x).row = (fun i => grad (fun y => f y i) x) :=
    funext fun i => funext fun _ => (pd_apply hf i).symm
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit, e]
  exact LinearIndependent.of_comp Fᵀ.mulVecLin h

lemma in_arm {c : Circuit} {g} (hg : g ∈ c.gates) (i) : .into ⟨g,i⟩ ∈ c.arms :=
  c.mem_arms.mpr ⟨hg, Gate.uses_some g i⟩

lemma in_mem {c : Circuit} {g} (hg : g ∈ c.gates) (i) : .arm (.into ⟨g,i⟩) ∈ c.sockets :=
  c.arm_mem_sockets.mpr (in_arm hg i)

namespace Registered
variable {j : Job} {s : Sample} {tilt} (h : Registered j s tilt) {g : Gate}
include h

lemma cd_inputs (hg : g ∈ j.c.gates) : ContDiffAt ℝ j.d.J (inputs s g) (s.gate g) := by
  rw [← h.depth]
  exact contDiffAt_pi.mpr fun i => h.regular.cd_U _ (in_mem hg i)

lemma diff_inputs (hg : g ∈ j.c.gates) : DifferentiableAt ℝ (inputs s g) (s.gate g) :=
  differentiableAt_pi.mpr fun i => h.diff_U (in_mem hg i)

lemma frame_ne (hg : g ∈ j.c.gates) : (s.frame g).det ≠ 0 :=
  (h.regular.tetrad _ hg).orient.ne'

variable [ReadingAPI]

lemma inputs_zero (hg : g ∈ j.c.gates) : inputs s g (s.gate g) = 0 :=
  funext fun i => ReadingAPI.phase_zero h.rows (in_arm hg i)

lemma arm_zero {a} (ha : a ∈ j.c.arms) (o) :
    let f := leaf o j.d s (.arm a)
    f.phase f.center = 0 :=
  ReadingAPI.phase_zero h.rows ha

lemma stable_zero {e} (he : e ∈ j.c.links) (o) :
    let f := leaf o j.d s (.link e .stable)
    f.phase f.center = 0 :=
  ReadingAPI.root h.rows he

lemma normal {a} (ha : a ∈ j.c.arms) (o) :
    (s.frame a.gate)ᵀ *ᵥ (leaf o j.d s (.arm a)).normal = j.d.normal a :=
  ReadingAPI.phase_grad h.good h.regular h.rows ha

lemma frame_inputs (hg : g ∈ j.c.gates) (i) :
    (s.frame g)ᵀ *ᵥ grad (fun y => inputs s g y i) (s.gate g) = j.d.phase g (some i) :=
  h.normal (in_arm hg i) (axes s)

lemma logic_det (hg : g ∈ j.c.gates) {r} (hl : LogicDesign j.d g r) :
    (jacmat (inputs s g) (s.gate g)).det ≠ 0 := by
  apply det_via_frame (h.diff_inputs hg) (s.frame g)
  simp only [h.frame_inputs hg]
  exact hl.indep

lemma resonant (he : g ∈ j.c.emitters) {r} (hl : LogicDesign j.d g r) (o) :
    (hinge o j.d s g).Resonant r := by
  have hg := (j.c.mem_emitters.mp he).1
  have kin (i) : (s.frame g)ᵀ *ᵥ ((hinge o j.d s g).arm (some i)).normal =
      j.d.phase g (some i) := h.frame_inputs hg i
  have kout : (s.frame g)ᵀ *ᵥ ((hinge o j.d s g).arm none).normal = j.d.phase g none :=
    h.normal (j.c.away_mem_arms.mpr he) _
  have hu : IsUnit (s.frame g)ᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact (h.frame_ne hg).isUnit
  apply mulVec_injective_of_isUnit hu
  simp only [kout, mulVec_smul, mulVec_sum, kin]
  exact hl.balance

omit [ReadingAPI] in
lemma write_data (hg : g ∈ j.c.writes) : WriteData (fun i => j.d.phase g (some i)) :=
  let ⟨_, hd⟩ := h.good.2; hd.write _ hg

lemma replace (hg : g ∈ j.c.writes) (i) {v : V 4 → ℝ}
    (hv : DifferentiableAt ℝ v (s.gate g)) {c : ℝ} (hc : c ≠ 0)
    (hk : (s.frame g)ᵀ *ᵥ grad v (s.gate g) = c • Hb.red) :
    (jacmat (fun x => Function.update (inputs s g x) i (v x)) (s.gate g)).det ≠ 0 := by
  have hm := (j.c.mem_writes.mp hg).1
  refine det_via_frame (differentiableAt_pi.mpr fun k => ?_) (s.frame g) ?_
  · by_cases e : k = i
    · simpa only [e, Function.update_self] using hv
    · simpa only [Function.update_of_ne e] using differentiableAt_pi.mp (h.diff_inputs hm) k
  let w (k : Fin 4) : ℝˣ := if k = i then Units.mk0 c hc else 1
  convert ((h.write_data hg).indep i).units_smul w using 1
  funext k
  by_cases e : k = i
  · simp only [Pi.smul_apply', w, e, ↓reduceIte, Function.update_self]
    exact hk
  · simpa only [Pi.smul_apply', w, ite_eq_right e, one_smul, Function.update_of_ne e]
      using h.frame_inputs hm k

end Registered

/-! ## Mark times -/

namespace Registered
variable {j : Job} {s : Sample} {tilt} (h : Registered j s tilt)
include h

lemma gate_time {g} (hg : g ∈ j.c.gates) : s.gate g 0 ∈ Set.Ioo 0 j.P := by
  rw [h.regular.time g hg]
  exact h.margins.ordered.gates _ hg

lemma event_time {x} (hx : x ∈ j.c.sockets) : s.event x.cord 0 ∈ Set.Ioo 0 j.P := by
  cases x with
  | arm _ => exact h.gate_time (j.c.mem_arms.mp (j.c.arm_mem_sockets.mp hx)).1
  | link _ _ => exact h.margins.ordered.links _ (j.c.link_mem_sockets.mp hx)

lemma gate_inj : Set.InjOn (fun g => s.gate g 0) ↑j.c.gates := by
  obtain ⟨_, d⟩ := h.good.2
  intro g hg g' hg' e
  dsimp only at e
  rw [h.regular.time _ hg, h.regular.time _ hg'] at e
  rcases lt_trichotomy (j.d.order g) (j.d.order g') with lt|eq|gt
  · exact ((h.margins.ordered.ordered g hg g' hg' lt).ne e).elim
  · exact d.order hg hg' eq
  · exact ((h.margins.ordered.ordered g' hg' g hg gt).ne e.symm).elim

lemma link_inj : Set.InjOn (fun e => s.event (.link e) 0) ↑j.c.links :=
  h.margins.ordered.unique

lemma apart {g e} (hg : g ∈ j.c.gates) (he : e ∈ j.c.links) :
    s.gate g 0 ≠ s.event (.link e) 0 := by
  rw [h.regular.time _ hg]
  exact h.margins.ordered.apart g hg e he

end Registered

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Canvas.colors SmoothBranching.CPU.Canvas.brush

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas
