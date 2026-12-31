module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Motor
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.LiftOfSolution
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Fuel
import OAI.Analysis.AsymptoticField.Trajectory.Basic


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.AsymptoticField.Trajectory
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Guard

open Analysis.AsymptoticField Set
open scoped FastCol

open Bore Metric Transfer

/-! ## Scaling -/

section

variable [Scale] [p : Params]

public theorem radius_eq : rb powerM = jp (-0.04 / (2 * (3 * p.K 1055))) := by
  rw [rb, powerM, Ex.cap]
  push_cast
  rfl

variable [FarApart]

theorem radius_lt : ‖rb powerM‖ < 1 := by rw [radius_eq]; tfast

public theorem nest_gt : 1 < nest := by rw [nest, radius_eq]; tfast

public theorem nest_lt : nest < ‖Rc‖ :=
  mul_lt_of_lt_one_right (by tfast) radius_lt

theorem nest_pos : 0 < nest := zero_lt_one.trans nest_gt

variable {x : AsymptoticVector3}

theorem aperture_lt (hx : ‖x‖ ≤ nest) : ‖Rc⁻¹ • x‖ < 1 := by
  trop [hx, nest_lt]

public abbrev home := Metric.closedBall (0 : AsymptoticVector3) nest

theorem homeDisk : home ⊆ unitDisk := Metric.closedBall_subset_closedBall nest_lt.le

public theorem homeOpen : IsOpen home := IsUltrametricDist.isOpen_closedBall 0 nest_pos.ne'

theorem homeZero : (0 : AsymptoticVector3) ∈ home := Metric.mem_closedBall_self nest_pos.le

omit [FarApart] in
theorem homeThick : JetThick home home := by
  simpa only [um_box_eq] using JetThick.closedBall (0 : AsymptoticVector3) nest

theorem homeHub {s} (hs : s ∈ driveTime) (hx : x ∈ home) :
    (s, Rc⁻¹ • x) ∈ hub := by
  have h := aperture_lt (mem_closedBall_zero_iff.mp hx)
  set y := Rc⁻¹ • x
  have a : area y < 1 / 8 := col_lt (by norm_num) (by trop [h, norm3 y])
  exact ⟨⟨slow_life (driveLife hs), in_bore (a.le.trans (by norm_num))⟩, a,
    (norm_le_pi_norm y 2).trans h.le⟩

/-- Restore slot units in inner spatial jets certified in the aperture coordinates. -/
theorem unitJet (hx : x ∈ home) {F : AsymptoticVector3 → AsymptoticVector3} {A : ℝ}
    (h : JetBound {v | ‖v‖ ≤ 1} F (Rc⁻¹ • x) A) :
    JetBound unitDisk (fun y => Rc • F (Rc⁻¹ • y)) x (‖Rc‖ * A) := by
  have j := JetBound.id_closedBall (mem_closedBall_zero_iff.mp (homeDisk hx))
  exact (JetBound.const Rc).smul (h.comp_ball (f := fun y => Rc⁻¹ • y)
    (((JetBound.const _).smul j).mono (by tfast)))

/-! ### Raw (unaveraged) cap

The time-dependent cap is linearly mixed from two profiles; both have
vanishing jets up through the degree we must control by matching.
-/

open Cap.Ornament Cap.Modulation
variable [Cap.Modulation] [Cap.Ornament]

abbrev crankCap := slotField (cap crown)

theorem crankCapReg {s} (hs : s ∈ driveTime) : RegularOn (crankCap s) home :=
  (RegularOn.const Rc).smul ((crown.reg_velocity s).comp
    ((RegularOn.const Rc⁻¹).smul .id) (fun _ hx => (homeHub hs hx).1.2))

omit [FarApart] in
theorem crankCapZero (s) (vs : List AsymptoticVector3) (hv : vs.length < Ex.cap) :
    cds univ vs (crankCap s) 0 = 0 := by
  let L : AsymptoticVector3 →L[𝓡] AsymptoticVector3 := Rc⁻¹ • ContinuousLinearMap.id _ _
  have a : RegularAt (crown.velocity s) (L 0) := (crown.reg_velocity s).regAt
    (Cap.op_bore.mem_nhds (by rw [map_zero]; exact Cap.zero_in_bore))
  have eqn := ((RegularAt.const Rc).smul a).cdr.cds_comp_clm L vs
  rw [a.cdr.cds_const_smul, map_zero,
    crown.zero_velocity _ _ ((List.length_map ..).trans_lt hv), smul_zero] at eqn
  exact eqn

wvariable Repertoire

theorem crankReg {s} (hs : s ∈ driveTime) :
    RegularOn (crank s) home :=
  (((Repertoire.reg s).mono (subset_univ _)).add (crankCapReg hs) : _)

end

/-! ## Updraft force -/

section
variable [Scale]

theorem windNorm (x : AsymptoticVector3) {X A W : 𝓡} {b : ℝ}
    (hx : ‖x‖ ≤ 1) (hX : ‖X‖ ≤ b) (hA : ‖A‖ ≤ b) (hW : ‖W‖ ≤ b) :
    ‖polarVec x X A W‖ ≤ b := by
  rw [norm3, tradius, polarVec_zero, polarVec_one, polarVec_two]
  refine max_le ?_ hX
  trop [hx, hA, hW, norm3 x]

/-- Exact strength in height; all components bounded, losing two
orders of vanishing (including swirl). -/
theorem windCore {n} (d : Cap.Shape n) {x : AsymptoticVector3}
    (hx : x ∈ Cap.bore) (hr : ‖x‖ < 1) :
    0 ≤ Cap.vel d.F d.spin x 2 ∧
    ‖Cap.vel d.F d.spin x 2‖ = ‖Cap.base‖ * ‖x‖ ^ n ∧
    ‖Cap.vel d.F d.spin x‖ ≤ ‖Cap.base‖ * ‖x‖ ^ (n - 2) := by
  have face : Cap.rz x ∈ Cap.face := Cap.area_bore hx
  have size : ‖Cap.size (Cap.rz x)‖ = ‖x‖ := Design.extent_norm (0, x)
  have u := (col_lt zero_le_one ((size.trans_lt hr).trans_eq norm_one.symm)).le
  have ax := (d.axial.norm _ face).trans (d.speed_small (Cap.size (Cap.rz x))
    (Design.extent_nn (0, x)) (size.trans_le hr.le))
  rw [size] at ax
  have sp := Arch.norm_le (d.core_spin _ face u 0 0)
  have z := Arch.norm_le (d.core _ face u 0 1)
  rw [norm_mul, norm_pow, size] at sp z
  have drop (k) (hk : n - 2 ≤ k) := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) hr.le hk) (norm_nonneg Cap.base)
  rw [Cap.vel, polarVec_two]
  refine ⟨d.axial.nonneg _ face, ax, windNorm _ hr.le
    (ax.trans_le (drop n (Nat.sub_le ..))) sp ?_⟩
  rw [norm_div, norm_neg, norm_ofNat_col, div_one]
  exact z.trans (drop (n - 1) (by omega))

variable [Params]

public abbrev unitDirs := closedBall (0 : AsymptoticVector3) 1

variable [FarApart] {s : 𝓡} {x : AsymptoticVector3}

theorem slotJet {F : Flow} {A : ℝ}
    (hx : x ∈ home) (j : JetBound (space 1) F (s, Rc⁻¹ • x) A) :
    JetBound unitDisk (slotField F s) x (‖Rc‖ * A) :=
  unitJet hx (j.right (x := s) (y := Rc⁻¹ • x) (fun _ hv => ⟨rfl, by rw [inv_one]; exact hv⟩))

theorem unitHome : unitDirs ⊆ home := closedBall_subset_closedBall nest_gt.le

variable [Cap.Modulation] [Cap.Ornament]
open Cap.Ornament Cap.Modulation

omit [FarApart] in
theorem spinUp :
    EqOn (averaged crown) (Spinner.alone crown).new region :=
  fun _ hp => ((Spinner.new _ (.const 0) hp).trans (add_zero _)).symm

theorem kickReg (hs : s ∈ driveTime) : RegularOn (kick s) home :=
  (RegularOn.const Rc).smul
    (((Spinner.sound_alone _).reg_new.congr spinUp).comp
      ((RegularOn.const s).prod ((RegularOn.const Rc⁻¹).smul .id))
      (fun _ hx => (homeHub hs hx).1))

theorem coarseKick (hs : s ∈ driveTime) (hx : x ∈ home) :
    JetBound unitDirs (kick s) x (‖Rc‖ * (secondA / 1)) := by
  apply JetBound.mono_set _ (unitHome.trans homeDisk)
  apply slotJet hx
  have hp := (homeHub hs hx).1
  apply JetBound.congr (Spinner.price_alone crown hp).jet_new
  filter_upwards [op_region.mem_nhds hp] with q hq
  exact spinUp hq

/-- Cap force in slot units (before time modulation). -/
@[expose] public def fan (x : AsymptoticVector3) :=
  Rc • Cap.vel crown.shape.F crown.shape.spin (Rc⁻¹ • x)

omit [FarApart] in
public theorem kick_eq (s) : kick s = fun x => f s • fan x :=
  funext fun _ => smul_comm ..

@[expose] public def strength (x : AsymptoticVector3) := ‖Rc‖ * ‖Cap.base‖ * ‖Rc⁻¹ • x‖ ^ powerM

omit [Cap.Modulation] in
theorem strengthPoint (hs : s ∈ driveTime) (hx : x ∈ home) :
    0 ≤ fan x 2 ∧ ‖fan x 2‖ = strength x ∧
    ‖fan x‖ ≤ ‖Rc‖ * ‖Cap.base‖ * ‖Rc⁻¹ • x‖ ^ (powerM - 2) := by
  obtain ⟨a, b, c⟩ := windCore crown.shape (homeHub hs hx).1.2
    (aperture_lt (mem_closedBall_zero_iff.mp hx))
  rw [fan, Pi.smul_apply, norm_smul, norm_smul, strength, mul_assoc, mul_assoc]
  exact ⟨mul_nonneg Slot.Rc_pos.le a, congrArg _ b,
    mul_le_mul_of_nonneg_left c (norm_nonneg _)⟩

omit [Cap.Modulation] [Cap.Ornament] in
theorem cellCost {x y : AsymptoticVector3} (hy : ‖y - x‖ ≤ 1) :
    ‖Rc‖ * ‖Cap.base‖ * ‖Rc⁻¹ • y‖ ^ (powerM - 2) ≤ logCost 171 * max 1 (strength x) := by
  set r := max ‖Rc‖⁻¹ ‖Rc⁻¹ • x‖
  have h : ‖Rc⁻¹ • y‖ ≤ r := by trop [hy]
  have pay : ‖Rc‖ * ‖Cap.base‖ * r ^ powerM ≤ max 1 (strength x) := by
    rcases max_choice ‖Rc‖⁻¹ ‖Rc⁻¹ • x‖ with e | e
    · rw [show r = _ from e]
      exact le_max_of_le_left (by tfast)
    · rw [show r = _ from e]
      exact le_max_right 1 (strength x)
  have n : 2 ≤ powerM := by
    have w : (2 : ℝ) ≤ powerM := by unfold powerM Ex.cap; push_cast; tfast
    exact_mod_cast w
  have pow : r ^ (powerM - 2) * r ^ 2 = r ^ powerM := by rw [← pow_add, Nat.sub_add_cancel n]
  trop [pay, pow, pow_le_pow_left₀ (norm_nonneg _) h (powerM - 2)]

/-- Promote to variation control on each cell. We can't just charge
a fraction of global cap cost even in derivatives; the bill is paid
by actual height traveled. -/
theorem cellJet (hs : s ∈ driveTime) (hx : x ∈ home) :
    JetBound unitDirs (kick s) x (‖f s‖ * (logCost 171 * max 1 (strength x))) := by
  have sub : closedBall x 1 ⊆ home :=
    (closedBall_subset_closedBall nest_gt.le).trans (IsUltrametricDist.closedBall_eq_of_mem hx).ge
  have thick := JetThick.closedBall x 1
  rw [um_box_eq] at thick
  refine (kickReg hs).interp homeOpen sub thick.step
    (fun _ h => coarseKick hs (sub h)) ?_ x (mem_closedBall_self zero_le_one)
  intro y hy
  rw [kick_eq, norm_smul]
  apply mul_le_mul_of_nonneg_left ((strengthPoint hs (sub hy)).2.2.trans _) (norm_nonneg _)
  exact cellCost (mem_closedBall_iff_norm.mp hy)

public theorem fanJet (hs : s ∈ driveTime) (hx : x ∈ home) :
    JetBound unitDirs fan x (logCost 171 * max 1 (strength x)) := by
  have j := (JetBound.const (f s)⁻¹).smul (cellJet hs hx)
  have h := (pos s).ne'
  rw [norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h), kick_eq] at j
  simpa only [inv_smul_smul₀ h] using j

public theorem kickUp (hs : s ∈ driveTime) (hx : x ∈ home) :
    0 ≤ kick s x 2 ∧ JetBound unitDirs (kick s) x (logCost 171 * max 1 ‖kick s x 2‖) := by
  obtain ⟨a, b, -⟩ := strengthPoint hs hx
  constructor
  · simp only [kick_eq, Pi.smul_apply]
    exact mul_nonneg (pos s).le a
  · refine (cellJet hs hx).mono ?_
    simp only [kick_eq, Pi.smul_apply, norm_smul, b]
    trop [(jet s).norm]

wvariable Repertoire

public theorem motorReg (hs : s ∈ driveTime) : RegularOn (motor s) home :=
  ((Repertoire.reg s).mono (subset_univ _)).add (kickReg hs)

end

/-! ## Driving the bore via Taylor matching -/

section
variable [Scale] [Params] [FarApart]
variable {x : AsymptoticVector3}

variable [Cap.Modulation] [Cap.Ornament] [DryFlow] [DryLaw]
variable {s : 𝓡}

open DryFlow

theorem columnReg (hs : s ∈ driveTime) : RegularOn (column s) home :=
  (RegularOn.const Rc).smul (DryLaw.sheltered.reg.comp
    ((RegularOn.const s).prod ((RegularOn.const Rc⁻¹).smul .id))
    (fun _ hx => (homeHub hs hx).1))

omit [DryLaw] in
theorem restore (hx : x ∈ home) {A : ℝ}
    (jet : JetBound {v | ‖v‖ ≤ 1} (fun y => dry (s, y) - cap Cap.Ornament.crown (s, y))
      (Rc⁻¹ • x) A) :
    JetBound unitDisk (column s - crankCap s) x (‖Rc‖ * A) := by
  have h := unitJet hx jet
  simp only [smul_sub] at h
  exact h

wvariable Repertoire

theorem coarse (hs : s ∈ driveTime) (x) (hx : x ∈ home) :
    JetBound unitDisk (column s - crank s) x (je 0.002) := by
  have a := restore hx (DryLaw.sheltered.center (homeHub hs hx) hs.1)
  have b := Repertoire.jet s hs x (homeDisk hx)
  change JetBound _ (_ - (regular s + crankCap s)) _ _
  rw [add_comm, ← sub_sub]
  exact (a.sub b).mono (by tfast)

theorem quiet (hs : s ∈ driveTime) (early : s ≤ 0) :
    JetBound unitDisk (column s - crank s) 0 slack := by
  change JetBound _ (_ - (regular s + crankCap s)) _ _
  rw [Repertoire.zero early, zero_add]
  exact (restore homeZero (DryLaw.sheltered.calm (homeHub hs homeZero)
    hs.1 ⟨hs.1, early⟩)).mono (by tfast)

wvariable Capacity.PortLaw Panoramic PlateApprox

/-- At matched times, regular field and plate have the same jet to
port degree, and unaveraged cap contributes zero. -/
theorem fitted (hs : s ∈ driveTime) (vs : List AsymptoticVector3) (hn : vs.length < Ex.port)
    (hv : ∀ v ∈ vs, v ∈ unitDisk) :
    ‖cds univ vs (column s - crank s) 0‖ ≤ slack := by
  rcases le_total s 0 with early | pos
  · exact (quiet hs early).bound _ hv
  have n := homeOpen.mem_nhds homeZero
  have e : cds univ vs (crank s) 0 = cds univ vs (plate s) 0 := by
    refine (((Repertoire.reg s).regAt Filter.univ_mem).cdr.cds_add
      ((crankCapReg hs).regAt n).cdr vs).trans ?_
    rw [crankCapZero s vs (by unfold Ex.port at hn; unfold Ex.cap; omega), add_zero]
    exact (Panoramic.plate_cds s ⟨pos, (driveLife hs).2⟩ vs
      (by rw [Capacity.PortLaw.degree_eq]; exact hn.le)).symm
  have delta := PlateApprox.center s (driveLife hs)
  have c := ((columnReg hs).regAt n).cdr
  have w : cds univ vs (plate s) 0 =
      cds univ vs (plate s - column s) 0 + cds univ vs (column s) 0 := by
    nth_rw 1 [← sub_add_cancel (plate s) (column s)]
    exact delta.reg.cdr.cds_add c vs
  change ‖cds _ _ (fun x => column s x - crank s x) 0‖ ≤ _
  rw [c.cds_sub ((crankReg hs).regAt n).cdr, e, w, norm_sub_rev, add_sub_cancel_right]
  exact (delta.bound _ hv).trans (by tfast)

/-- Taylor gains the rb factor for each aperture-width direction;
the lower coefficients already fitted at the origin. -/
theorem fire : ∀ s ∈ driveTime, ∀ x, ‖x‖ ≤ nest → VGap column crank slack s x := by
  intro s hs x hx
  have h : x ∈ home := mem_closedBall_zero_iff.mpr hx
  have reg : RegularOn (column s - crank s) home := (columnReg hs).sub (crankReg hs)
  have cost : (nest / ‖Rc‖) ^ Ex.port * je 0.002 ≤ slack := by
    rw [nest, radius_eq, mul_div_cancel_left₀ _ (by tfast)]
    tfast
  exact VGap.of_jetNorm_sub (reg.tune_ball nest_pos nest_lt.le _ (coarse hs) (fitted hs) cost x h)
    ((crankReg hs).regAt (homeOpen.mem_nhds h)).diff nest_pos le_rfl
    (div_le_self (by tfast) nest_gt.le)

end

/-! ## Applying the averaging lens under the drive command -/

section
variable [Scale] [Params]
variable {s : 𝓡} {x : AsymptoticVector3}

abbrev twirl := je (-0.5)

/-- Slot change of coordinates of the raw discrepancy. -/
theorem restore_disc {F G Y : Flow} (r : RegularAt Y (s, Rc⁻¹ • x)) :
    Push.discrepancy (slotField Y) (slotField F) (slotField G) s x =
    slotField (Bore.discrepancy F G Y) s x := by
  let v : BX := (1, slotField F s x)
  have inv (z : AsymptoticVector3) : Rc⁻¹ • Rc • z = z := inv_smul_smul₀ Slot.Rc_pos.ne' _
  have i := HasRegularDerivAlongAt.id (x := (s, x)) (v := v)
  have c := ((HasRegularDerivAlongAt.const Rc).smul
    ((i.fst.prod ((HasRegularDerivAlongAt.const Rc⁻¹).smul i.snd)).after Y r)).eqn
  simp only [v, slotField, zero_smul, zero_add, inv] at c
  unfold Push.discrepancy
  simp only [slotField, Bore.discrepancy, smul_sub, inv]
  exact congrArg (· - _) c

omit [Params] in
theorem shift_dirDerivWithin (g : AsymptoticVector3 → AsymptoticVector3)
    (h : RegularAt g x) (v : AsymptoticVector3) :
    dirDerivWithin univ v (fun y => g y - y) x = dirDerivWithin univ v g x - v := by
  rw [h.cdr.dirDerivWithin_sub RegularAt.id.cdr, dirDerivWithin_id_univ]

omit [Params] in
/-- Discrepancy incurred by an added field `u` under map `g`: a Jacobian
error and a displacement error. -/
theorem both_disc (g u v w : Wind)
    (h : RegularAt (Function.uncurry g) (s, x)) (hs : RegularAt (g s) x) :
    Push.discrepancy g (u + v) (u + w) s x =
    Push.discrepancy g v w s x + dirDerivWithin univ (u s x) (fun y => g s y - y) x -
      (u s (g s x) - u s x) := by
  have a : dirDerivWithin univ (0, u s x) (Function.uncurry g)
    (s, x) = dirDerivWithin univ (u s x) (g s) x :=
    (h.dirDerivWithin_right _).symm
  have e : ((1 : 𝓡), (u + v) s x) = (0, u s x) + (1, v s x) := Prod.ext (zero_add _).symm rfl
  rw [Push.discrepancy, e, dirDerivWithin_add_dir, a,
    Pi.add_apply, Pi.add_apply, shift_dirDerivWithin _ hs,
    Push.discrepancy]
  abel

variable [FarApart] {g : Wind}

def Nimble (g : Wind) (s) :=
  RegularOn (g s) home ∧ ∀ x ∈ home, JetBound home (fun y => g s y - y) x twirl

namespace Nimble

variable (h : Nimble g s)
include h

theorem jet (hx : x ∈ home) : JetBound home (g s) x nest := by
  have i := JetBound.id_closedBall (mem_closedBall_zero_iff.mp hx)
  have j := (h.2 _ hx).add i
  simp only [sub_add_cancel] at j
  exact j.mono (max_le ((show twirl < 1 by tfast).trans nest_gt).le le_rfl)

theorem maps (hx : x ∈ home) : g s x ∈ home :=
  mem_closedBall_zero_iff.mpr (h.jet hx).norm

theorem jac (hx : x ∈ home) : Push.Jacobian g s x 1 where
  one_le := le_rfl
  forward v := by
    refine (((h.jet hx).dirDerivWithin_ball nest_pos v).norm).trans ?_
    rw [div_self nest_pos.ne', mul_one, one_mul]
  backward v := by
    have a := ((h.2 _ hx).dirDerivWithin_ball nest_pos v).norm
    rw [shift_dirDerivWithin _ (h.jet hx).reg] at a
    unfold Push.J
    trop [a, nest_gt]
  second v w := by
    apply (((h.jet hx).dirDerivWithin_ball nest_pos w).dirDerivWithin_ball nest_pos v).norm.trans
    trop [nest_gt]

wvariable Repertoire

theorem jacError (hs : s ∈ driveTime) (hx : x ∈ home) :
    JetBound home (fun y => dirDerivWithin univ (regular s y) (fun z => g s z - z) y) x slack := by
  let d z := g s z - z
  have e : (fun y => dirDerivWithin univ (regular s y) (fun z => g s z - z) y) =
      fun y => ∑ i, regular s y i • dirDerivWithin univ (asymptoticUnitVec i) d y := by
    exact funext fun y => dirDerivWithin_eq_sum_asymptoticUnitVec ..
  rw [e]
  apply JetBound.sum (by tfast)
  intro i _
  have v : asymptoticUnitVec i ∈ home := mem_closedBall_zero_iff.mpr
    ((norm_asymptoticUnitVec _).trans_le nest_gt.le)
  exact ((((Repertoire.jet s hs x (homeDisk hx)).mono_set homeDisk).apply i).smul
    ((h.2 _ hx).cd v)).mono (by tfast)

/-- Added field across the displacement: crudely controlled jets +
sharp Lipschitz imply sharp jets. -/
theorem displacement (hs : s ∈ driveTime) :
    ∀ x ∈ home, JetBound home (fun y => regular s (g s y) - regular s y) x slack := by
  have f x (hx : x ∈ home) := (Repertoire.jet s hs x (homeDisk hx)).mono_set homeDisk
  have r := (Repertoire.reg s).mono (subset_univ home)
  have m x (hx : x ∈ home) : PositiveOrderJetBound home (g s) x home :=
    (h.jet hx).map.mono (fun _ => mem_closedBall_zero_iff.mpr)
  apply ((r.comp h.1 (fun _ => h.maps)).sub r).interp homeOpen Subset.rfl homeThick.step
    (fun x hx => ((f _ (h.maps hx)).comp (m x hx)).sub (f x hx))
  intro x hx
  have dx := (h.2 x hx).norm
  change ‖g s x - x‖ ≤ twirl at dx
  exact (r.lip_of_cjet homeOpen (fun _ => seg_closedBall' hx (h.maps hx)) nest_pos f).trans
    (by trop [dx, nest_gt])

end Nimble

/-! ### Making the lens -/

open Cap.Ornament
variable [Cap.Modulation] [Cap.Ornament]
variable (l : Umbrella (cap crown) (averaged crown))

abbrev room : Set BX := (fun p => (p.1, Rc⁻¹ • p.2)) ⁻¹' hub

omit [FarApart] [Cap.Modulation] [Cap.Ornament] in
theorem opened : IsOpen room :=
  op_hub.preimage (by fun_prop)

omit [FarApart] in
theorem reg : RegularOn (Function.uncurry (slotField l.y)) room :=
  (RegularOn.const _).smul (l.reg.comp (RegularOn.id.fst.prod
    ((RegularOn.const _).smul RegularOn.id.snd)) (fun _ h => h))

theorem moves (hs : s ∈ driveTime) : Nimble (slotField l.y) s := by
  refine ⟨(reg l).comp ((RegularOn.const s).prod .id) (fun _ hx => homeHub hs hx), fun x hx => ?_⟩
  have e : slotField (fun p => l.y p - p.2) s = fun y => slotField l.y s y - y := by
    funext y
    simp only [slotField, smul_sub, smul_inv_smul₀ Slot.Rc_pos.ne']
  rw [← e]
  exact ((slotJet hx (l.small (homeHub hs hx))).mono_set homeDisk).mono (by tfast)

wvariable Repertoire

theorem residual (hs : s ∈ driveTime) (hx : x ∈ home) :
    JetBound home (Push.discrepancy (slotField l.y) crank motor s) x slack := by
  have m := moves l hs
  have j := (slotJet hx (l.error (homeHub hs hx))).mono_set homeDisk
  refine ((((j.add (m.jacError hs hx)).sub (m.displacement hs x hx)).mono (by tfast)).congr ?_)
  filter_upwards [homeOpen.mem_nhds hx] with y hy
  have e := both_disc (slotField l.y) regular crankCap kick
    ((reg l).regAt (opened.mem_nhds (show (s, y) ∈ room from homeHub hs hy)))
    (m.jet hy).reg
  rw [kick, crankCap, restore_disc (l.reg.regAt (op_hub.mem_nhds (homeHub hs hy)))] at e
  exact e

theorem works (hs : s ∈ driveTime) (hx : x ∈ home) :
    Push.Error (slotField l.y) crank motor s x slack where
  du := (crankReg hs).regAt (homeOpen.mem_nhds hx)
  dv := (motorReg hs).regAt (homeOpen.mem_nhds ((moves l hs).maps hx))
  value := (residual l hs hx).norm
  diff v := (((residual l hs hx).dirDerivWithin_ball nest_pos v).norm).trans (by trop [nest_gt])

theorem build [DryFlow] [DryLaw] : Nonempty Loupe := by
  obtain ⟨l⟩ := DryLaw.sheltered.umbrella
  exact ⟨{
    g := slotField l.y
    reg := ⟨room, opened, reg l,
      fun _ hs _ hx => homeHub hs (mem_closedBall_zero_iff.mpr hx)⟩
    near _ hs _ hx := ((moves l hs).2 _ (mem_closedBall_zero_iff.mpr hx)).norm
    jac _ hs _ hx := (moves l hs).jac (mem_closedBall_zero_iff.mpr hx)
    error _ hs _ hx := works l hs (mem_closedBall_zero_iff.mpr hx)
  }⟩

end

public theorem ignition_step :
    WStep (FarApart Capacity.PortLaw Repertoire Panoramic PlateApprox DryLaw) (: Ignition) := by
  filter_upwards
  intros
  exact ⟨fire, build⟩

end HarmonicTransfer.Guard

end

end OAI.MathematicalPhysics.NavierStokes
