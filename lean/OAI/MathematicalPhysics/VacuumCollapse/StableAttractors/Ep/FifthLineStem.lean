module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCloseFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClosePMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PrintVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall.FifthPlotOn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSenseSharp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTip
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Express.FifthLineCorrection
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex

/-!
# Packet comparison (PLine.3)

Feeds symbol and planner estimates into the correction construction
(`Fifth.Line.Correction`) to get per-birth error estimates for use in
the overall delivery theorem (`Fifth.Delivery.Theorem`).

* `SharpArc.taylor`: Taylor estimates on low prescriptions.
* `cancel`: reconstruction of the reduced variation.
* `Trial.transmission`: corrected launch at early epoch zero.
* `compare_stamp`: sharp comparison, per birth, of slot-time
  acceleration with target.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open scoped Price VDom
open ER Fifth Packet Line
open scoped Matrix.Norms.Elementwise Accelerate FastAdditive FastComplex

variable [Epoch]

namespace Del.Express

/-- Inputs used here in addition to the schedule, post, screen and planner
setup of the preceding files (`Kit`). -/
class Services : Prop where
  kit : Kit
  lf : LFKit
  clean : CleanKit
  reset : ResetKit
  probe : SenseQ

attribute [scoped instance] Services.kit Services.lf Services.reset Services.probe

end Del.Express

variable {h : ℋ TenF}

local notation "U" => uBudget

/-! ## Basic properties on sharp tests -/

namespace SharpTest
open Del Del.Express
variable [Ladder] [Services]

theorem low (hh : SharpTest h) : lfView.Band 0 z (-1.6*b) (lowLF h) :=
  ((LFKit.lowLF_rough hh.coarse (by price only)).restrict View.of_sub_all).grow (by price only)

theorem lin (hh : SharpTest h) : lfView.Band 0 z (-1.6*b) (linLowLF h) :=
  ((LFKit.linLowLF_rough hh.coarse).restrict View.of_sub_all).grow (by price only)

theorem quad (hh : SharpTest h) :
    lfView.Band 0 z (-2*b) (lowLF h - linLowLF h) :=
  (LFKit.lowLF_quadratic hh.coarse (by price only)).weaken View.of_sub_all
    le_rfl (by simp) (by price only)

theorem euler (hh : SharpTest h) : EulerClean 20 (-1.80*b) (lowLF h) := by
  have e : -(U-0.061+0.14*b) ≤ -1.80*b := by price only
  have g := Services.clean.actual (v := U-0.061) (by price only) (by price only) hh
  exact ⟨g.closed, g.constraint.mono e, g.residual.mono e, g.stress.mono e⟩

theorem reset (hh : SharpTest h) (j : ℋ ℤ) : K.Bd (-U+20) (rFrame h j) := by
  have h0 := ResetKit.rFrame_ok.smul (ready_clean hh) (inv_planGain.mono (by price only)) j
  simp only [planGain_cancel] at h0
  vdom [h0, inv_planGain, ResetKit.rFrame_ok.bd (ready_clean hh) j]

theorem paid (hh : SharpTest h) (i : ℋ BID)
    {F : ℋ FVec} (hF : K.Bd (-U+0.061) F) :
    Paid i (linLowLF h) F :=
  ⟨range i hh.lin (by price only), hF.mono (by price only)⟩

theorem good (hh : SharpTest h) {d : ℋ LowDrive}
    (hd : LowDrive.Good (-1000) d) : Low.Good (lowLF h, d) :=
  ⟨hh.low.grow (by price only), hd⟩

end SharpTest

namespace Del.Express
open scoped EvRW

/-! ## Taylor estimates in low prescriptions -/

open PrintVariation (Disk)

abbrev ball : PowerBall K LF := lfView.ball _ 0 z

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℋ (LF → E)}

/-- Rough regularity on the low-prescription disk. -/
abbrev SharpArc (g : ℋ (LF → E)) := ball.On (K.ball E) (-1.008) 2000 g

namespace SharpArc

variable [Services]

theorem line {l : ℋ LF} (hl : PrintDir l) : ball.Arc (-1.008) (printLine l) := by
  have : Disk (printLine l 1) := PrintKit.line hl (K.const_bd _)
  have hh : ball.Arc (-1.008) (fun t => 0 + t • printLine l 1) := .line .zero this
  unfold printLine at *
  simpa only [div_eq_mul_inv, one_mul, smul_smul, zero_add] using hh

theorem lin_eq (hh : SharpTest h) :
    Ev (planGain⁻¹ • linLowLF (planGain • h) = linLowLF h) := by
  evt [LFKit.linLowLF_smul hh.coarse.cap planGain] with he
  rw [he, planGain_cancel]

variable [Ladder]

theorem print_gain (G : SharpArc g) (hh : SharpTest h) :
    K.Negl (printVar (linLowLF h) g -
      planGain⁻¹ • printVar (linLowLF (planGain • h)) g) := by
  have a : K.ArcMap Disk g := fun _ _ hx hy => (G.plot (.line hx hy)).normed
  evrw [← lin_eq hh]
  exact PrintVariation.var_smul a (PrintKit.clean_dir hh) (inv_planGain.mono (by price only))

/-- Expand along the line in direction of the magnified linear LF;
use Lipschitz cost to restore actual (nonlinear) LF. -/
theorem taylor (G : SharpArc g) (hh : SharpTest h) :
    K.Bd (-U-100)
      (g (lowLF h) - g 0 -
        planGain⁻¹ • printVar (linLowLF (planGain • h)) g) := by
  have e : K.Bd (-U-100) (g (lowLF h) - g (linLowLF h)) :=
    (G.lip (hh.low.grow (by price only)) (hh.lin.grow (by price only)) hh.quad).mono (by price only)
  have arc := G.arc (line (PrintKit.clean_dir hh))
  have taylor := arc.plot.normed.linear arc.bd (inv_planGain.mul PrintKit.gain.bd) (by price only)
  refine (e.add (taylor.mono (by price only))).congr ?_
  evt [PrintKit.gain.2.ne_zero, lin_eq hh] with hn he
  rw [printLine, mul_div_cancel_right₀ _ hn, he, printLine, zero_div, zero_smul,
    printVar, smul_smul, ← add_sub_assoc, sub_add_sub_cancel]

end SharpArc
end

/-! ## At early launch

We work with the constraint and physical blocks of the branch symbol.
`rows` restricts to such a block. The derivative for the constraint block
is tiny on magnified clean tests; for the physical block it matters at actual
scale and we'll use planning on the part remaining after reset.
-/

abbrev Block (ι : Type) := Matrix ι (Fin 2) ℂ
abbrev All := Block BIndex

variable {ι : Type} [Fintype ι]

abbrev rows (ρ : ι → BIndex) (A : All) := A.submatrix ρ id

omit [Epoch] in
theorem rows_bd {r : ℝ} {A : ℋ All} (ρ : ι → BIndex) (h : K.Bd r A) :
    K.Bd r (rows ρ A) := by
  change K.Bd _ (fun j => A (ρ j))
  change K.Bd _ (fun j => A j) at h
  exact .pi fun j => h.coord (ρ j)

omit [Epoch] in
theorem rows_plot {A : ℋ (ℝ → All)} (ρ : ι → BIndex) (h : K.Plot .arc A) :
    K.Plot .arc (fun t => rows ρ (A t)) := by
  change K.Plot _ (fun t j => A t (ρ j))
  change K.Plot _ (fun t j => A t j) at h
  exact .pi fun j => h.eval (ρ j)

variable {i : ℋ BID} {w : ℋ PS.Z3} {d : ℋ LowDrive}

theorem drive_zero : LowDrive.Good (-1000) 0 :=
  fun _ _ _ => Scale.Rapid.zero

section
variable [Ladder] [Services]

theorem arc (hi : Born i) {m : Ply} (hw : Mode i m w)
    (hd : LowDrive.Good (-1000) d) (ρ : ι → BIndex) :
    SharpArc (fun l => rows ρ (branch i m (l, d) w)) where
  bd {l} hl :=
    let hg : Low.Good (l, d) := ⟨hl, hd⟩
    rows_bd ρ (.of_dom ((aim_branch i m hg _).sym _ (hw.zone hi)).val)
  plot {f} hf := by
    have hl : Low.Plots .arc (fun t => (f t, d)) :=
      ⟨View.of_ball_plot hf.plot rfl, fun j hj n x => .const_bd ((hd j hj n).pays x)⟩
    exact (rows_plot ρ ((report i m).branch_plot (v := fun t => (f t, d))
      (fun _ ht => ⟨hf.bd _ ht, hd⟩) hl _ (hw.zone hi))).ball

variable (hi : Born i) (hw : Mode i .early w)
include hi hw

/-- Early launch independent of drive. -/
theorem early_drive {l : ℋ LF} (hl : Disk l) (hd : LowDrive.Good (-1000) d) :
    K.Negl (branch i .early (l, d) w - branch i .early (l, 0) w) := by
  have same : RefTime.here.Agrees lfView l l :=
    RefTime.here_agrees.mpr fun _ _ => by simp only [sub_self]; exact .zero
  simpa only [RefTime.here, add_zero] using!
    (report i .early).branch_sync (v := (l, d)) (v' := (l, 0))
      ⟨hl, hd⟩ ⟨hl, drive_zero⟩ same (by intro h; cases h)
      (i := i.1) (RefTime.here_has _) (hw.zone hi)

variable (hh : SharpTest h) (hd : LowDrive.Good (-1000) d)
include hh hd

theorem early_taylor (ρ : ι → BIndex) :
    K.Bd (-U-100)
      (rows ρ (branch i .early (lowLF h, d) w) - rows ρ (branch i .early 0 w) -
        planGain⁻¹ • printVar (linLowLF (planGain • h))
          (fun l => rows ρ (branch i .early (l, 0) w))) := by
  have hn : K.Bd (-U-100) (rows ρ (branch i .early (lowLF h, d) w) -
      rows ρ (branch i .early (lowLF h, 0) w)) :=
    -- Keep the inference of 'rows_bd' independent of this ascription:
    -- submatrix of difference is *definitionally* difference of submatrices.
    (rows_bd ρ (early_drive hi hw (hh.low.grow (by price only)) hd (-U-100)) :)
  refine (hn.add ((arc hi hw drive_zero ρ).taylor hh)).congr (Ev.all ?_)
  intro _
  rw [← add_sub_assoc, sub_add_sub_cancel]
  rfl

/-- Taylor and calibration: first variation predicts physical symbol. -/
theorem early_phys :
    K.Bd (-U-100) (physical i .early (lowLF h, d) w - 1 -
      (target i.2 .early).dPhys i.1 (linLowLF h) (center w)) := by
  have hn : K.Bd (-U-100) (physical i .early 0 w - 1) :=
    ((report i _).early (by intro h; cases h) _).physical (hw.core hi) _
  let F : ℋ (TenF → Block (Fin 2)) :=
    fun x => (target i.2 .early).dPhys i.1 (linLowLF x) (center w)
  have ht : K.Bd (-U-100) (physical i .early (lowLF h, d) w - physical i .early 0 w -
      planGain⁻¹ • F (planGain • h)) :=
    early_taylor hi hw hh hd BIndex.y
  have he : K.Negl (F h - planGain⁻¹ • F (planGain • h)) :=
    (arc hi hw drive_zero BIndex.y).print_gain hh
  change K.Bd _ (_ - F h)
  vdom [hn, ht, he]

/-- For constraints both constant and first-order terms are tiny. -/
theorem early_con :
    K.Bd (-U-100) (constraint i .early (lowLF h, d) w) := by
  let con : ℋ (TenF → Block (Fin 4)) :=
    fun f => (target i.2 .early).dCon i.1 (linLowLF f) (center w)
  have hn : K.Bd (-1.94*b) (constraint i .early 0 w) :=
    ((report i _).early (by intro h; cases h) _).constraint (hw.zone hi)
  have hl : K.Bd (-0.065*b) (con (planGain • h)) :=
    .of_dom ((response i).constraint i.1 hh (hw.zone hi)).val
  have ht : K.Bd (-U-100)
      (constraint i .early (lowLF h, d) w - constraint i .early 0 w -
        planGain⁻¹ • con (planGain • h)) :=
    early_taylor hi hw hh hd BIndex.c
  vdom [hn, hl, ht, inv_planGain]

end

/-- The planned contribution cancels the reduced physical variation. -/
theorem cancel [Services] [Ladder] {n : ℋ ℕ}
    (hi : Born (0, n)) (hw : Mode (0, n) .early w)
    {y : ℋ Sense.Pack} (ok : Cancellation h y) :
    K.Bd (-U-0.30)
      (reduced (0, n) h w - ∑ j, planRead y j • reduced (0, n) (planBasis j) w) := by
  have cap {x : ℋ TenF} (hx : Clean x) : (workV 20).Cap 1 x :=
    (hx.band.widen (by norm_num)).cap
  have r := response (0, n)
  refine ok.reconstruct Services.clean SamplePlan.clean (fun x => reduced (0, n) x w) ?_ ?_ ?_
  · intro x y hx hy
    unfold reduced
    evrw [LFKit.linLowLF_add (cap hx) (cap hy)]
    exact r.add 0 (PrintKit.clean_dir hx) (PrintKit.clean_dir hy) (hw.zone hi)
  · intro c x hc hx
    unfold reduced
    evrw [LFKit.linLowLF_smul (cap hx) c]
    exact r.smul 0 (PrintKit.clean_dir hx) hc (hw.zone hi)
  · have hz : K.Bd (-0.44 + 0.002) (reduced (0, n) (planResid h y) w) :=
      .of_dom (r.sharp 0 ok.clean le_rfl (by norm_num) ok.sz (hw.core hi)).val
    exact hz.mono (by price only)

/-! ## The shift of frame absorbs the low reset -/

def inFrame (w : PS.Z3) : FVec →ₗ[ℝ] Block (Fin 2) where
  toFun F := frame F w
  map_add' F H := by rw [frame, FVec.lo_add]; rfl
  map_smul' s F := by rw [frame, FVec.lo_smul]; rfl

theorem scalar (F : FVec) (s : ℝ) (w : PS.Z3) :
    inFrame w (FVec.mk F.low (F .scalar + s)) =
      inFrame w F + s • 1 := by
  have : FVec.mk F.low (F .scalar + s) = F + FVec.mk 0 s := by
    funext k
    cases k
    · exact (add_zero _).symm
    · exact (add_zero _).symm
    · rfl
  rw [this, map_add]
  exact congrArg _ (FVec.lo_scalar ..)

theorem reset_eq [Cur] (i : ℤ) (l : LF) (F : FVec) (w : PS.Z3) :
    reset p i l 1 (rootZ w) =
      cue i l F w - inFrame w (F - resetF i l) := by
  rw [map_sub, reset, mul_one, resetF]
  simp only [scalar]
  change _ = (_ - inFrame w _ + inFrame w F) - _
  unfold pScope
  abel

theorem dPhys_eq [Cur] (i : BID) (w : PS.Z3) (h : TenF) (F : FVec) :
    (target i.2 .early).dPhys i.1 (linLowLF h) (center w) =
      reduced i h w + cue i.1 (linLowLF h) F w -
      inFrame w (F - rFrame h i.1) := by
  rw [rFrame, add_sub_assoc, ← reset_eq]
  exact (sub_add_cancel _ _).symm

/-! ## Testing the scheduled drive -/

theorem pay_eq [Cur] (i : BID) (w : PS.Z3) (y : Sense.Pack) (F : FVec) :
    ∑ j, amount j (y, F) • pen i j w =
      inFrame w F - ∑ j, planRead y j • reduced i (planBasis j) w := by
  rw [Fintype.sum_sum_type]
  change ∑ j, F j • inFrame w (Pi.single j 1) +
    ∑ j, planRead y j • -reduced i (planBasis j) w = _
  have : ∑ j, F j • (Pi.single j 1 : FVec) = F := by
    classical
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [← map_smul, ← map_sum, this, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Sharp test at early epoch zero.

`F` = frame, `F'` = estimate (of frame minus low reset), `y` = sample pair
(up to negligible error). We only need these and drive match at the epochs
for this birth. -/
structure Trial (n : ℋ ℕ) (h : ℋ TenF) (F F' : ℋ FVec) (y : ℋ Sense.Pack)
    (d : ℋ LowDrive) : Prop where
  born : Born (0, n)
  sharp : SharpTest h
  size : K.Bd (-U+0.061) F
  est : K.Bd (-U-0.09) (F' - (F - rFrame h 0))
  sample : K.Negl (samplePair (sampleQ h) 0 - y)
  drive : LowDrive.Good (-1000) d
  close (j : ℋ Spout) (_ : Ev (j ∈ drives)) :
    K.Pays (U + 10^4)
      (d j (0 + 3*B) - act j (y, F') • busTpl (.inr j))

namespace Trial

variable {n : ℋ ℕ} {F F' : ℋ FVec} {y : ℋ Sense.Pack}
variable (H : Trial n h F F' y d)
include H

theorem follows (j : Column) (k : ℋ Spout)
    (hk : Ev (∃ s ∈ (target n (.late j)).slots,
      (target n (.late j)).loom s = .late k)) :
    K.Pays (U+10^4) (d k (0 + 3*B) -
      amount j (y, F') • tplDrive k (0 + 3*B)) := by
  have key := act_used n j k hk
  apply (H.close k (key.mono fun h => h.1)).congr
  evt [key] with h
  rw [h.2, Complex.coe_smul]
  rfl

variable [Services]

theorem ok : Cancellation h y := SamplePlan.cancel H.sharp H.sample

variable [Ladder]

theorem good : Low.Good (lowLF h, d) := H.sharp.good H.drive

theorem amount_bd (j : Column) : K.Bd (-U+100) (amount j (y, F')) := by
  cases j with
  | inl j =>
    have : K.Bd (-U+100) F' := by
      vdom [H.est, H.size, H.sharp.reset 0]
    exact this.coord j
  | inr j => exact (H.ok.coeff.coord j).mono (by price only)

/-- The physical symbol plus planned corrections supplies nominal (identity)
plus desired cue. Three errors: Taylor/calibration, planner, and the error in
the estimate of frame minus low reset. -/
theorem early :
    Sends (0, n) .early (lowLF h, d) 1
      ((∑ j, amount j (y, F') • pen (0, n) j) - cue 0 (linLowLF h) F)
      (-U-0.08) := by
  intro w hw
  refine ⟨?_, (early_con H.born hw H.sharp H.drive).mono (by price only)⟩
  have he := early_phys H.born hw H.sharp H.drive
  have hc := (cancel H.born hw H.ok).mono (by price only : -U-0.30 ≤ -U-0.08)
  have hf := ((port H.born _).frame_sym H.est).sym _ _ hw.pos hw.freq
  have hf : K.Bd (-U-0.08) (inFrame w (F' - (F - rFrame h 0))) :=
    (Scale.Bd.of_dom hf.val).mono (by price only)
  refine (((he.mono (by price only)).add hc).add hf).congr (Ev.all ?_)
  intro _
  rw [map_sub, dPhys_eq _ _ _ F]
  simp only [one_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  rw [pay_eq]
  abel

/-- Transfer nominal calibration (`A` = zero or identity) to the delayed
launch, driven by a small multiple of the template. -/
theorem late_rows {j : Column} (hw : Mode (0, n) (.late j) w)
    (ρ : ι → BIndex) (A : ℋ (Block ι))
    (hA : K.Bd (-1.94*b) (rows ρ (branch (0, n) (.late j) (0, tplDrive) w) - A)) :
    K.Bd (-U-100) (rows ρ (branch (0, n) (.late j) (lowLF h, d) w) - amount j (y, F') • A) := by
  let c : ℋ ℝ := amount j (y, F')
  have hc : K.Bd (-U+100) c := H.amount_bd j
  have hv := Schedule.target_valid n (.late j)
  have h0 : LowDrive.Good (-1000) tplDrive := fun k hk j =>
    (ScreenKit.drive k hk j).mono le_rfl (by norm_num)
  have ht : K.Bd (-U-100)
      (branch (0, n) (.late j) (lowLF h, d) w -
        c • branch (0, n) (.late j) (lowLF h, tplDrive) w) :=
    (Scale.Bd.of_dom (ScreenKit.transfer hv H.good _
      (hc.mono (by price only)) _ (by price only)
      (H.follows j) (hw.zone H.born)).val).mono (by price only)
  have hp : K.Bd (-U-100) (rows ρ (branch (0, n) (.late j) (lowLF h, d) w) -
      c • rows ρ (branch (0, n) (.late j) (lowLF h, tplDrive) w)) :=
    (rows_bd ρ ht :)
  have hl := (arc H.born hw h0 ρ).lip_zero H.sharp.low (by price only)
  refine (hp.add ((hc.smul (hl.add (hA.mono (by price only)))).mono (by price only))).congr
    (Ev.all ?_)
  intro _
  rw [sub_add_sub_cancel, smul_sub, sub_add_sub_cancel]

theorem late (j : Column) :
    Sends (0, n) (.late j) (lowLF h, d) (amount j (y, F')) 0 (-U-100) := by
  intro w hw
  simp only [Pi.zero_apply, add_zero]
  have hn := ScreenKit.late (Schedule.target_valid n (.late j)) ((Ply.late j).emit 0)
  refine ⟨H.late_rows hw .y 1 (hn.physical (hw.core H.born) _), ?_⟩
  simpa only [smul_zero, sub_zero] using! H.late_rows hw .c 0
    (by simpa only [sub_zero] using! hn.constraint (hw.zone H.born))

/-- All inputs to the flight correction comparison (`actual_stamp`). -/
theorem transmission :
    Transmission (0, n) (lowLF h, d) (linLowLF h) F (fun j => amount j (y, F')) where
  born := H.born
  calm := Services.clean.nominal20.toEulerClean
  good := H.good
  small := range _ H.sharp.low le_rfl
  clean := H.sharp.euler
  paid := H.sharp.paid _ H.size
  quadratic := range _ H.sharp.quad le_rfl
  coeff := H.amount_bd
  early := H.early
  late := H.late

end Trial

/-! ## Comparison at any epoch by echo -/

variable {F est : ℋ (ℤ → FVec)}

section

open SharpTest (pan panTime pan_agrees panTime_has)

def panDrive : ℋ (BID → LowDrive → LowDrive) :=
  fun i d k j => d k (j + i.1)

variable [Ladder]

theorem carries_drive (hd : Carries act h est d) :
    LowDrive.Good (-1000) d :=
  fun j hj k => (hd.good j hj k).mono le_rfl (by price only)

variable [Services]

theorem pan_sync (hh : SharpTest h) :
    Low.Sync (panTime i.1) (lowLF (pan i.1 h), panDrive i d) (lowLF h, d) :=
  ⟨fun x _ => LFKit.lowLF_agrees (hh.echo Services.clean i.1).ok hh.ok (pan_agrees i.1 h) x trivial,
   fun _ _ _ _ => .refl⟩

theorem pan_lin (hh : SharpTest h) :
    LFEcho (0, i.2) i.1 (linLowLF (pan i.1 h)) (linLowLF h) :=
  fun _ _ x _ => LFKit.linLowLF_agrees (hh.echo Services.clean i.1).ok.cap hh.ok.cap
    (pan_agrees i.1 h) (chart x) trivial panTime_has

variable (hh : Delivery h F est) (hd : Carries act h est d)
include hh hd

theorem actual_good : Low.Good (lowLF h, d) :=
  SharpTest.good hh.clean (carries_drive hd)

/-- Replay this birth with early epoch zero. -/
theorem trial (hi : Born i) :
    Trial i.2 (pan i.1 h) (F i.1) (est i.1) (samplePair (sampleQ h) i.1) (panDrive i d) where
  born := hi
  sharp := SharpTest.echo hh.clean Services.clean i.1
  size := hh.frame _
  est := by
    have he := SharpTest.resetEcho hh.clean Services.clean ResetKit.rFrame_ok i.1
    exact ((hh.est i.1).add (he _)).congr (Ev.all (by intro; abel))
  sample := SharpTest.sample hh.clean Services.clean i.1
  drive := fun k hk j => carries_drive hd k hk (j+i.1)
  close k hk := (hd.close i.1 k hk).congr (Ev.all (by intro; simp [panDrive, add_comm]))

/-- Comparison after flight.

* Shift test to early epoch zero, carrying along the evaluation point by
  the matching time translation. This preserves the billing factor exactly.
* Use corrected comparison there.
* Return: actual mail and stamp each echo up to negligible errors. -/
theorem compare_stamp (hi : Born i) (x : ℋ (X 4))
    (hb : K.Modt (bill i x)) :
    K.Bd (-U-0.06)
      (bill i x • (actual (lowLF h, d) i x - stamp i (linLowLF h) (F i.1) x)) := by
  have H := trial hh hd hi
  let x' : ℋ (X 4) := x - (panTime i.1).offset
  have ex : Ev (x' + X.cons (mark i.1) 0 = x) := Ev.all (sub_add_cancel ..)
  have e : Ev (BID.shift (0, i.2) i.1 = i) := Ev.all (by intro; simp [BID.shift])
  have b : Ev (bill (0, i.2) x' = bill i x) := by
    evt [e, birth_shift H.born i.1] with e he
    unfold bill
    rw [e] at he
    rw [he, ← d_shift _ (x' 0) (mark i.1)]
    have : x' 0 + mark i.1 = x 0 := sub_add_cancel _ _
    rw [this]
  have ht := actual_stamp H.transmission (hb.congr (b.mono Eq.symm))
  have ha := actual_echo H.born H.good (actual_good hh hd) (pan_sync hh.clean) rfl x'
  have hs := (PostKit.each H.born).stamp_echo i.1 H.transmission.paid
    (SharpTest.paid hh.clean _ H.size)
    (pan_lin hh.clean) (by simp only [sub_self]; exact .zero) x'
  refine (ht.sub (hb.smul_negl (ha.sub hs) _)).congr ?_
  evt [ex, e, b]
  simp only [panTime, RefTime.offset, RefTime.seconds, e, ex, b, smul_sub]
  abel

end

end Del.Express

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
