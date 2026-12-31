module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.PicardWithTimePrice
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Emulsion
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard
import OAI.Analysis.AsymptoticField.ChangeOfChart
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Readout

/-!
# Individual legs of the short solver (Paper III RX.e)

* `Voyage` format (data of a leg); `Afloat` (price, timing, reference
  motion); `Stowed` (stored slip and its prices).
* Workspace and lanes, including preservation by small displacements.
* From single-pitch sections to joint estimates (`tame_of_good`);
  the slipping-disc lemma (`disc_shift`).
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters Signature
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Sloop
open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open VorticityClearance NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section Voyages

/-- Label: free yaw (phase offset), then space. -/
abbrev Seat (I : Type) := Yaw I × AsymptoticVector3

/-- A time slice. -/
abbrev State (I : Type) := Seat I → AsymptoticVector3

/-- A history such as a pitch family of motions. Time and seat → vector. -/
abbrev Scroll (I : Type) := Script (Seat I)

/-- Where we need the history. -/
abbrev stage [Material.Farm] (I : Type) : Set (Seat I) := univ ×ˢ workspace

/-- Taking a section of a history. -/
abbrev sectionAt {I : Type} (w : Scroll I) (σ : Yaw I) : Path :=
  fun p => w (p.1, σ, p.2)

/-- A single leg (possibly a hypothetical test pulse).
`S` is the reset reference path. -/
structure Voyage where
  leg : Leg
  S : Path
  c : 𝓡 → Col (VJet 2)
  R : ℝ
  Z : ℝ

variable [p : Params]

/-- Time-disc width to maintain on each leg. -/
abbrev spanT := Real.exp (-p.S 209.95)

lemma timely {r : ℝ} {a b : 𝓡} (h : spanT ≤ r) (l : r ≤ 1)
    (hab : a ≤ b) (d : ‖b - a‖ ≤ 1) :
    Timely spanT ⟨thicken r (Icc a b), a⟩ := by
  have pos : 0 < spanT := Real.exp_pos _
  have pr := pos.trans_le h
  refine ⟨pos, openRep_thicken_Icc pr a b, ordConnected_thicken ordConnected_Icc,
    subset_thicken pr (left_mem_Icc.mpr hab),
    fun ht g => mem_thicken_of_close ht (g.trans_le h), ?_⟩
  have c {x} (hx : x ∈ thicken r (Icc a b)) : ‖x - a‖ ≤ 1 := by
    obtain ⟨y, m, g⟩ := hx
    exact um_trans (g.le.trans l)
      ((norm_mono (sub_nonneg.mpr m.1) (sub_le_sub m.2 le_rfl)).trans d)
  exact fun _ _ ht hs => um_trans' (c hs) (c ht)

/-- Flat depth R and axial rate Z (reciprocal of a cap width). In the dip,
Z remains fixed and R describes the **reset** motion; the genuine
motion receives a more complicated set of lane-wise prices. -/
structure Prices (R Z : ℝ) : Prop where
  deep : Real.exp (0.29 * Cadence.delta) ≤ R
  tall : Real.exp (1.09 * Cadence.delta) ≤ Z
  wide : R ^ 2 * rate 490 ≤ Z
  slim : Z ≤ R ^ 4 * Real.exp (-0.057 * Cadence.delta)

wvariable LaunchLabels.Address

/-- Input guarantees for a leg. -/
structure Afloat (v : Voyage) : Prop extends Sloop.Prices v.R v.Z where
  time : Timely spanT v.leg
  pane : Pane (fun _ => v.R) v.leg.J (Function.curry v.S) v.c

wvariable Interlude

/-- Voyage at the j-th step of the neck reel. -/
def atSea (j : ℕ) : Voyage where
  leg := ⟨reel.band j, reel.cut j⟩
  S := Function.uncurry (reel.runBase j)
  c := (reel.play j).cmd
  R := reel.base j
  Z := exitRate

abbrev slipCost := rate 493

/-- Slip displacement box, in labels: horizontal and vertical budgets. -/
def reach (R : ℝ) := window (slipCost / R) (slipCost / R ^ 4)

variable {I : Type} {J : ℕ}

/-- Slipped placement in resetting coordinates. -/
def reroute (v : Voyage) (w : Scroll I) : Scroll I :=
  fun p => v.S (p.1, p.2.2 + w p)

variable [Fintype I] [DecidableEq I] [Material.Farm]

/-- Banner suited to running the solver. -/
structure Named (b : Banner I J) : Prop where
  ticket : Ticket b
  stage : b.W = workspace

/-- Slip currency. -/
structure Stowed (b : Banner I J) (Z R : ℝ) (w : State I) : Prop where
  good : Good b workspace Z (Function.curry w)
  bound : ∀ x ∈ stage I, w x ∈ reach R

/-- Slip as a history with spending and disc certificates. -/
abbrev Carried (b : Banner I J) (v : Voyage) : Scroll I → Prop :=
  Funded spanT v.leg (stage I) (Stowed b v.Z v.R)

wvariable Day Act Encore Hall

/-- Date and price conditions on a flat leg. -/
structure Calm (v : Voyage) (i : ℕ) (t : 𝓡) : Prop where
  date : t ∈ v.leg.J
  base : v.R ≤ R₂ i
  tall : v.Z ≤ secZ i
  clock (c) : d₂ c i t ≤ buckle * v.R ∧ v.R ≤ buckle * d₂ c i t

end Voyages

section WorkspaceAndLanes

/-! ## The workspace and its lanes -/

open LaunchLabels

variable [p : Params] {x d : AsymptoticVector3} {R Z : ℝ}

/-- Perturbations that preserve the workspace and lane tests. -/
structure Soft (d : AsymptoticVector3) : Prop where
  val : ‖d‖ ≤ Real.exp (-p.B 281)
  axis : ‖d 2‖ < (rate 800)⁻¹

section Workspace
wvariable YardLaws

lemma work_open : OpenRep workspace := YardLaws.region _

lemma Soft.work (h : Soft d) (hx : x ∈ workspace) : x + d ∈ workspace :=
  YardLaws.add hx h.val

wvariable Day Address Act

lemma spark_inset : MovingDomain.Inset workspace sparkCore :=
  Inset.mono (YardLaws.margin (r := 6.28) (s := 8) (by norm_num) (by norm_num))
    .rfl inter_subset_left

omit p [YardLaws] in
lemma spark_work : sparkCore ⊆ workspace :=
  inter_subset_left.trans (yard_mono (by norm_num))

end Workspace

section Disk
open PortEnvironment
wvariable HarmonicTransfer.FarApart ReferenceMotion.Plate.OnScreen AddressOK

lemma wax_inset [Act] : MovingDomain.Inset Address.disk waxCore :=
  Shelf.inset.mono .rfl inter_subset_left

lemma work_disk : workspace ⊆ Address.disk :=
  yard8_band.trans (Shelf.band.trans Shelf.sub)

end Disk

section Lanes
wvariable Day Address Act

wvariable GridOK

omit [Address] in
lemma Soft.fee (h : Soft d) : ‖d 2‖ < ‖kappa‖⁻¹ := by
  rw [GridOK.norm_kappa]
  exact h.axis

lemma Soft.lantern (h : Soft d) (hx : x ∈ lantern) : x + d ∈ lantern :=
  Fans.fan_local _ _ (phase_close (by simpa using h.fee)) hx

lemma Soft.lanes [ArcOK] (h : Soft d) {b} (hx : x ∈ lanes b) : x + d ∈ lanes b :=
  ArcOK.lanes_local b (by simpa using h.fee) hx

wvariable YardLaws

lemma Soft.spark (h : Soft d) (hx : x ∈ sparkCore) : x + d ∈ sparkCore :=
  ⟨YardLaws.add hx.1 h.val, h.lantern hx.2⟩

lemma closed_spark : IsClosed sparkCore := by
  let r := min (Real.exp (-p.B 281)) (rate 800)⁻¹
  have pr : 0 < r := lt_min (Real.exp_pos _) (inv_pos.mpr (Real.exp_pos _))
  refine (clopen_of_stable pr ?_).isClosed
  intro x y hx h
  have e : Soft (y - x) := ⟨h.le.trans (min_le_left _ _),
    (norm_le_pi_norm _ _).trans_lt (h.trans_le (min_le_right _ _))⟩
  simpa using e.spark hx

end Lanes

variable [HarmonicTransfer.FarApart]

lemma soft_row (hz : waxZ ≤ Z) (hd : d ∈ rowDirs Z) : Soft d where
  val := hd.1.trans (by tfast)
  axis := hd.2.trans_lt ((inv_anti₀ (by tfast) hz).trans_lt (by tfast))

lemma line_row : lineDirs Z ⊆ rowDirs Z :=
  fun _ h => ⟨h.1.trans (by tfast), h.2⟩

omit [HarmonicTransfer.FarApart] in
lemma step_row : VorticityClearance.step Z ⊆ rowDirs Z :=
  fun _ h => ⟨h.1.le, h.2.le⟩

section
wvariable YardLaws

lemma work_row (hx : x ∈ workspace) (hd : d ∈ rowDirs Z) : x + d ∈ workspace :=
  YardLaws.add hx (hd.1.trans (by tfast))

lemma work_line (hx : x ∈ workspace) (hd : d ∈ lineDirs Z) : x + d ∈ workspace :=
  work_row hx (line_row hd)

end

lemma line_eq (hz : waxZ ≤ Z) :
    lineDirs Z = window (rate 485)⁻¹ Z⁻¹ := by
  have le : Z⁻¹ ≤ (rate 485)⁻¹ :=
    (inv_anti₀ (by tfast) hz).trans (by tfast)
  refine Set.ext fun x => ⟨fun h => ⟨(norm_hor_le x).trans h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  rw [norm_asymptoticVector3]
  exact max_le h.1 (h.2.trans le)

/-! ### Prices -/

namespace Prices

variable (h : Sloop.Prices R Z)
include h

theorem one : 1 ≤ R := le_trans (by tfast) h.deep

omit [HarmonicTransfer.FarApart] [Scale] in
theorem pos : 0 < R := (Real.exp_pos _).trans_le h.deep

theorem wax : waxZ ≤ Z := le_trans (by tfast) h.tall

omit [HarmonicTransfer.FarApart] [Scale] in
theorem zpos : 0 < Z := (Real.exp_pos _).trans_le h.tall

theorem reach_norm (hd : d ∈ reach R) : ‖d‖ ≤ slipCost / R := by
  rw [norm_asymptoticVector3]
  exact max_le hd.1 (hd.2.trans (by trop [h.one]))

omit [Scale] in
theorem reach_x : slipCost / R < (rate 485)⁻¹ := by trop [h.deep]

omit [Scale] in
theorem reach_z : slipCost / R ^ 4 < Z⁻¹ := by trop [h.slim, h.pos, h.zpos]

theorem reach_line : reach R ⊆ lineDirs Z :=
  fun _ hd => ⟨(h.reach_norm hd).trans h.reach_x.le, hd.2.trans h.reach_z.le⟩

theorem soft (hd : d ∈ reach R) : Soft d :=
  soft_row h.wax (line_row (h.reach_line hd))

end Prices

/-! ### Width on the workspace -/

wvariable YardLaws
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}

omit [Fintype I] [DecidableEq I] in
theorem Named.width (h : Named b) (hz : waxZ ≤ Z) : Width b workspace Z where
  tall := le_trans (by tfast) hz
  sub := h.stage.ge
  region := work_open
  move _ hx _ hd := work_row hx (step_row hd)

theorem Named.lens [Optics] (h : Named b) (hz : waxZ ≤ Z) :
    Eyepiece b workspace Z :=
  Optics.lens h.ticket (h.width hz)

theorem Stowed.work {w : State I} (h : Stowed b Z R w)
    (g : Sloop.Prices R Z) (σ : Yaw I) (hx : x ∈ workspace) :
    x + w (σ, x) ∈ workspace :=
  (g.soft (h.bound _ ⟨trivial, hx⟩)).work hx

end WorkspaceAndLanes

/-! ## Evaluating on a slipping disc -/

open Metric Topology Filter

variable [p : Params] {Z : ℝ}

theorem line_box (hz : 0 < Z) : IsBox (lineDirs Z) := by
  let pr : AsymptoticVector3 →L[𝓡] 𝓡 := ContinuousLinearMap.proj 2
  simpa [lineDirs, closedBall, pr, preimage_ofPred_eq, ofPred_and, rate] using
    (IsBox.closedBall (X := AsymptoticVector3)
      (inv_nonneg.mpr (Real.exp_pos (p.B 485)).le)).inter_closed
      ((IsDisk.closedBall (inv_nonneg.mpr hz.le)).preimage pr)
      (isClosed_closedBall.preimage pr.continuous)

wvariable HarmonicTransfer.FarApart YardLaws

theorem lineRegion (hz : 0 < Z) : DiscRegion 𝓡 workspace (lineDirs Z) where
  nhds := by
    refine mem_of_superset (closedBall_mem_nhds 0
      (lt_min (inv_pos.mpr (Real.exp_pos (p.B 485))) (inv_pos.mpr hz))) fun v hv => ?_
    obtain ⟨a, b⟩ := le_min_iff.mp (mem_closedBall_zero_iff.mp hv)
    exact ⟨a, (norm_le_pi_norm _ _).trans b⟩
  add_smul _ _ hx hv _ ha := work_line hx ((line_box hz).smul ha.le hv)

/-- Follow a slipping disc while varying the placement in a disc plot.
At each disc parameter the displacement from the central value is a
strict scale of a direction in the closed box, so Taylor substitution
can use that direction even though the box is quite anisotropic. -/
theorem disc_shift (hz : 0 < Z) {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {A : ℝ}
    (h : ∀ z, ‖z‖ < 1 → Tame workspace (lineDirs Z) (f z) A)
    (plot : Sig.Plot workspace f)
    {w : 𝓡 → AsymptoticVector3} (hw : Disc w) (wm : ∀ z, ‖z‖ < 1 → w z ∈ lineDirs Z)
    {x} (hx : x ∈ workspace) :
    Disc (fun z => f z (x + w z)) := by
  have op := work_open.isOpen
  have m := work_line hx (wm 0 (by simp))
  refine Disc.substitute_cap op m (fun _ v _ t => (lineRegion hz).add_smul m v t)
    (fun z h' => (h z h').reg) plot (fun z h' => ⟨A, fun _ => (h z h').jet⟩)
    ((Disc.const _).add hw) ?_
  intro z hd
  obtain ⟨r, lo, hi⟩ := exists_between hd
  obtain ⟨θ, rfl⟩ := NormSurj.exists_eq (K := 𝓡) ((norm_nonneg _).trans_lt lo)
  have box := line_box hz
  obtain ⟨v, hv, eq⟩ := hw.schwarz box.toIsDisk box.isClosed wm hd lo
  exact ⟨θ, v, hi, hv, (add_sub_add_left_eq_sub ..).trans eq.symm⟩

/-! ## Joint caps -/

/-- Stage directions, yaw then (turned) section widths. -/
def stageDirs (I : Type) [Fintype I] (Z : ℝ) : Set (Seat I) :=
  closedBall 0 angularRate⁻¹ ×ˢ lineDirs Z

variable {I : Type} [Fintype I]

omit [Material.Farm] [YardLaws] in
private lemma yaw_region : DiscRegion 𝓡 (univ : Set (Yaw I)) (closedBall 0 angularRate⁻¹) :=
  ⟨closedBall_mem_nhds _ (by tfast), fun _ _ _ _ _ _ => trivial⟩

theorem stageRegion (hz : 0 < Z) :
    DiscRegion 𝓡 (stage I) (stageDirs I Z) :=
  yaw_region.prod (lineRegion hz)

variable [DecidableEq I] {J : ℕ} {b : Banner I J}

/-- Joint allowance from seat quality and a value bound. -/
theorem tame_of_good (h : Eyepiece b workspace Z) {f : State I}
    (hg : Good b workspace Z (Function.curry f)) {A} (ha : 0 ≤ A)
    (hf : ∀ x ∈ stage I, ‖f x‖ ≤ A) :
    Tame (stage I) (stageDirs I Z) f A := by
  have reg := lineRegion ((Real.exp_pos _).trans_le h.width.tall)
  have rules := h.book.rules hg
  have e := rules.improve ha (fun σ _ hx => hf (σ, _) ⟨trivial, hx⟩)
  refine Reads.tamePair yaw_region reg rules.joint.ni hf ?_ ?_
  · have ht : Tame (workspace ×ˢ univ) (lineDirs Z ×ˢ closedBall 0 angularRate⁻¹)
        (seat b (Function.curry f)) A :=
      ⟨rules.seat_reg, fun hx => (e.seatJet _ hx.1 _).mono_set fun _ hv =>
        ⟨line_row hv.1, mem_closedBall_zero_iff.mp hv.2⟩⟩
    intro x hx σ _ d hd
    have zh := mem_of_mem_nhds (reg.prod (yaw_region (I := I))).nhds
    have eq := (ht.right zh hx).reads yaw_region (mem_univ (σ + b.theta x)) d hd
    refine eq.congr fun z _ => ?_
    change f (_, x) = _
    rw [add_right_comm, add_sub_cancel_right]
  · exact fun σ _ => Tame.reads (A := A)
      ⟨rules.reg σ, fun hx => e.jet σ _ hx⟩ reg

wvariable Optics

theorem Stowed.tame (n : Named b) {R} (p : Sloop.Prices R Z)
    {w : State I} (h : Stowed b Z R w) :
    Tame (stage I) (stageDirs I Z) w (slipCost / R) :=
  tame_of_good (n.lens p.wax) h.good
    (div_nonneg (Real.exp_pos _).le p.pos.le)
    (fun _ hx => p.reach_norm (h.bound _ hx))

wvariable LaunchLabels.Address

theorem Carried.tame (n : Named b) {v} (hv : Sloop.Afloat v)
    {w} (h : Carried b v w) :
    Tame (v.leg.J ×ˢ stage I) (closedBall 0 spanT ×ˢ stageDirs I v.Z) w
      (slipCost / v.R) :=
  Funded.tame h hv.time (stageRegion hv.zpos)
    (fun _ => Stowed.tame n hv.toPrices)

end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
