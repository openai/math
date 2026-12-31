module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PressureCalendar.Port
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Realizes
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.WeightDepth
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Binding
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Weather assays

Receipts for varying the air about the unposed home. Instantaneous
bounds for all inputs (used for both eligibility and fees), plus two
types of sharper through-time requests:

* Tickets. The air over the comparison tube agrees, in the model,
  with the harmonic pressure incident, after substituting a velocity
  at low cost to the solver (through primitive). The same proxy
  works for *any* representatives of the high wind.
* Clock. Speed modification is pure reparametrization; here we
  ask even the physical rate identity exactly, for some representatives.
  Base prepared before testing the direction.

Ticket proofs in `Visits`.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade

open Set Analysis.AsymptoticField ReturnCalibration Repinning FrameRegistration Tests Activation
open PhysicalCascade (lastTime)
open scoped FastVector ContDiff FastCol

/-- At a given time. Excludes viscosity components. -/
public structure ProbeEstimates.Cheap [Scale] [p : Params]
    (f : FeedAt 𝓡 FieldsAt) (c : ℝ) : Prop where
  narrow : ‖f.1.1‖ ≤ c
  wide : ‖f.1.2‖ ≤ c
  rate : ‖f.2.1.1‖ ≤ c
  center : ‖f.2.2.1‖ ≤ c
  sing : ‖f.2.2.2.1‖ ≤ c
  len : ‖f.2.2.2.2‖ ≤ c

namespace AmbientField

@[expose] public section

variable [Scale] [p : Params] [Width] [Home] [Repinning.Base] [StageMaps]

/-- Weather variation from a feed. -/
def trend (f : Feed.X) :=
  StageMaps.main.push (toSky Home.address.1) (f,0)

/-! ## Instantaneous prices -/

class Trend [Cuts] : Prop where
  sky (f t) : ‖SmTime.trace (trend f).1.1 t‖ ≤ stepFee 22 * ‖f.1.1 t‖
  vis (f) : (trend f).1.2 = f.2.1.2
  low (f t) : ‖(trend f).2.1.1 t‖ ≤ stepFee 22 * ‖f.1.1 t‖
  low_off (f) {t} : t ∉ Ico 0.18 ti → (trend f).2.1.1 t = 0
  high_off (f) {t} : t ∉ Ico ti Age.last → (trend f).2.1.2 t = 0
  high {f : Feed.X} {t a} : ProbeEstimates.Cheap (lookFeed f t) a →
    ‖(trend f).2.1.2 t‖ ≤ stepFee 510 * a
  post (f) : (trend f).2.2.1 = f.2.1.2.2
  rate (f t) : (trend f).2.2.2 t = if t ∈ Ico 1 Age.last then f.2.1.1 t else 0

/-! ## Tickets -/

variable [Main.Downbeat]

/-- A real-space solver proxy `h`: asymptotically acceptable as a substitute
for the high wind `a` and reproducing the desired field `w` in model space
(over the indicated unit ball, avoiding the inner zone for `t ≥ 1`). -/
structure Visit (a : High.X) (w : 𝓡 × AsymptoticVector3 → AsymptoticVector3)
    (h : RepresentativeSequence R.Movie) : Prop where
  invoice {d} (g) : Represents d a → (Ev i, Draft g i (d i) (h i))
  agree {T t Y y} : Represents T t → (Ev i, T i ∈ R.rest i) →
    VRep Y y → ‖y‖ ≤ 1 →
    (1 ≤ t → ‖HarmonicTransfer.Rc‖ / Real.exp (p.S 1170) <
      ‖HarmonicTransfer.Nscl • (y-HarmonicTransfer.Slot.center t)‖) →
    VRep (fun i => h i (T i) (Y i)) (w (t,y))

/-- Ticket tests on intervals in the indicated windows. -/
class Visits [Cuts] : Prop where
  slim {l r a b} : ti ≤ l → l ≤ r → r ≤ right → AssayBounds.Ticket l r a b →
    ∃ h, Visit (trend (AssayBounds.narrow a)).2.1.2 (PressureCalendar.slimWind b) h
  wide {l r a b} : ti ≤ l → l ≤ r → r ≤ Age.last → AssayBounds.Ticket l r a b →
    ∃ h, Visit (trend (AssayBounds.wide a)).2.1.2 (PressureCalendar.wideWind b) h
  sing {l r a b} : 1 ≤ l → l ≤ r → r ≤ Age.last → AssayBounds.Ticket l r a b →
    ∃ h, Visit (trend (AssayBounds.singular a)).2.1.2 (PressureCalendar.singWind b) h

/-! ## Clock -/

def dt (H : R.Movie) (t : ℝ) (x : R3) : R3 :=
  deriv (fun s => H s x) t

structure Clockbase (i : ℕ) (w : Raw.WEnv i) (H : R.Movie) (B : ℝ) : Prop where
  rate : w.2 = (1,0)
  read : EqOn (R.read w) H (Ico 1 (lastTime i))
  smooth : ContDiff ℝ ∞ (Function.uncurry H)
  per (t) : IsPer (P i) (H t)
  fee : ∀ t ∈ Icc 1 (lastTime i), bcNorm 1 (H t) ≤ B ∧ bcNorm 1 (dt H t) ≤ B

structure Clockrise (i : ℕ) (H : R.Movie) (e : Raw.WEnv i) : Prop where
  low : e.1.1 = 0
  post : e.2.1 = 0
  off {t} : t ∉ Ico 1 (lastTime i) → e.1.2 t = 0 ∧ e.2.2 t = 0
  read : ∀ t ∈ Ico 1 (lastTime i),
    ⇑(e.1.2 t) = e.2.2 t • H t + (∫ s in 1..t, e.2.2 s) • dt H t

variable [Score]

/-- Can pass every clock probe with actual real velocities of the required form
about a single raw lift, smooth in the cavity. See below. -/
structure Clocktest (H : RepresentativeSequence R.Movie) (w : ∀ i, Raw.WEnv i) : Prop where
  base : Represents w (env Home.address.1)
  raw : ∃ B, PolyGrowth B ∧ (Ev i, Clockbase i (w i) (H i) (B i))
  sky {f d} : AssayBounds.Clock f d → (trend f).1 = 0
  rise {f d} : AssayBounds.Clock f d → ∃ e : ∀ i, Raw.WEnv i,
    Represents e (trend f).2 ∧ Represents (fun i => (e i).2.2) d ∧
    (Ev i, Clockrise i (H i) (e i))

class Clockwise : Prop where
  test : ∃ H w, Clocktest H w

end

open Main (Downbeat)
open Basin (high)

/-!
## Weather over the life

The line from ignition through cavity and its instantaneous fees,
for general probe inputs.
-/

section

open Vent (reg pole move)
open Ports (child)

@[expose] public section

wvariable Home Repinning.Base StageMaps Vent Cuts Downbeat

/-- Late tangent, in the cavity. -/
def cavityWind (t : Tm) (f : Feed.X) : high.Vel :=
  let loc := (1, HarmonicTransfer.Slot.center t.col)
  let j := Ports.child Home.address.1.J t.col
  (reg .wide .high (f.1.2 t) + pole loc (f.2.2.2.1 t) +
    move loc j (f.2.2.2.2, f.2.2.1 t)) +
    f.2.1.1 t • (reg .wide .high (Home.address.1.H t.col) + pole loc j)

/-- Explicit high weather on the crossfade ramp and in the cavity.
Shared between the price, clock, and ticket arguments. -/
class WindLine : Prop where
  handoff : ti = Hyper.mk Downbeat.stop
  pure {t : Tm} : ti ≤ t → t ≤ right → mix t.col = 1
  ramp (f) {t} : t ∈ Ico ti 1 →
    (trend f).2.1.2 t =
      mix t.col • reg .narrow .high (f.1.1 t) + (1 - mix t.col) • reg .wide .high (f.1.2 t)
  cavity (f) {t} : t ∈ Ico 1 Age.last → (trend f).2.1.2 t = cavityWind t f

end

section

wvariable Report Home Repinning.Base

private abbrev post (f : Feed.X) :=
  Report.push (toSky Home.address.1) (f, 0)

private lemma high_formula (f) {t} (ht : t ∈ Ico Rig.stop Age.last) :
    (trend f).2.1.2 t =
      Read.dLine t (lookFeed (dispatch Home.address.1) t) (lookFeed f t) := by
  have h := (post f).high t
  rw [Mask.cut, ite_eq_left (mem_Ico.mp ht)] at h
  refine h.trans (add_eq_left.mpr ?_)
  exact MCad.zero_apply t

end

public theorem windLine :
    WStep (Report Dock Slate HomeReady Rig.Ready Cuts.Layer Downbeat.Prepares)
      (: WindLine) := by
  filter_upwards
  intros
  have ht : ti = Hyper.mk Downbeat.stop := by
    rw [Downbeat.Prepares.stop_eq, Cuts.Layer.i]
  have e := Dock.stop.trans ht.symm
  refine ⟨ht, ?_, ?_, ?_⟩
  · intro t a b
    rw [← e] at a
    have z : (0 : Tm) ≤ t := ((show (0 : Tm) ≤ 0.18 by norm_num).trans Rig.Ready.span.1).trans a
    exact MixLaw.narrow (((moderate_right.of_le z b).col_le moderate_right b).trans
      right_early.le)
  · intro f t h
    rw [high_formula f ⟨e.trans_le h.1, h.2.trans Age.good.one_lt_last⟩, Read.dLine, ite_eq_left h.2]
    rfl
  · intro f t h
    have r : right ≤ t := right_one.le.trans h.1
    have s : Rig.stop ≤ t := Rig.Ready.span.2.trans ((by norm_num : (0.30 : Tm) ≤ 1).trans h.1)
    rw [high_formula f ⟨s, h.2⟩, Slate.main HomeReady.ready.pack, Read.dLine, ite_eq_right h.1.not_gt]
    simp only [Read.rate, Read.dLate, Read.late, Read.j, Read.position, diffuse, Mask.feed, Mask.cut,
      ite_eq_left (show right ≤ t ∧ t < Age.last from ⟨r, h.2⟩),
      ite_eq_left (show 1 ≤ t ∧ t < Age.last from h), add_zero, one_smul]
    rfl

section
variable [Scale] [p : Params] {t : Tm}

private lemma stamped [Repinning.Base] [Coupon] [Slate] {x : Pack}
    (hx : Stamp x) (ht : t ∈ Ico 1 Age.last) :
    ‖x.H t.col‖ ≤ tier 299 ∧ ‖Ports.child x.J t.col‖ ≤ tier 299 := by
  constructor
  · change ‖regular x t.col‖ ≤ _
    rw [← (Slate.h hx).value ⟨zero_le_one.trans ht.1, ht.2⟩]
    exact (MCad.norm_apply_le ..).trans (Slate.h hx).norm
  · rw [Ports.child, ite_eq_left (one_le_col ht), ← during_child ⟨zero_le_one.trans ht.1, ht.2⟩]
    change ‖shadow x (Age.up t).col‖ ≤ _
    rw [← (Slate.j hx).value ((Age.good.up_lifespan t).mpr ht)]
    exact (MCad.norm_apply_le ..).trans (Slate.j hx).norm

variable [Vent] [Vent.Law] [Separated p]

private lemma reg_bill (r b) {z a} (hz : ‖z‖ ≤ a) :
    ‖reg r b z‖ ≤ stepFee 22 * a :=
  (reg r b).le_of_opNorm_le_of_le ((Vent.Law.reg_norm ..).trans (by trop [])) hz

private lemma pole_bill (loc) {z a} (hz : ‖z‖ ≤ a) :
    ‖pole loc z‖ ≤ stepFee 22 * a :=
  (pole loc).le_of_opNorm_le_of_le ((Vent.Law.pole_norm ..).trans (by trop [])) hz

omit [Scale] [Vent] [Vent.Law] in
private lemma loosen {a : ℝ} (ha : 0 ≤ a) : stepFee 22 * a ≤ stepFee 510 * a := by
  trop [ha]

omit [Scale] [Vent] [Vent.Law] in
private lemma cover_bill : stepFee 22 * tier 299 ≤ stepFee 510 := by trop []

private lemma move_bill (loc) {j z a} (hj : ‖j‖ ≤ tier 299) (hz : ‖z‖ ≤ a) :
    ‖move loc j z‖ ≤ stepFee 510 * a :=
  (move loc j).le_of_opNorm_le_of_le ((Vent.Law.move_norm ..).trans (by trop [hj])) hz

end

public theorem instant :
    WStep (Report Dock WindLine Vent.Law Slate HomeReady) (: Trend) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  have e := Dock.stop.trans WindLine.handoff.symm
  have off (f) {t} (h : t ∉ Ico ti Age.last) : (trend f).2.1.2 t = 0 := by
    refine ((post f).high t).trans ?_
    rw [Mask.cut, e]
    exact ite_eq_right h
  refine
    { sky := fun f t => Report.sky_fee _ (f, 0) t rfl
      vis := fun f => (post f).viscosities
      low := ?_
      low_off := ?_
      high_off := off
      high := ?_
      post := fun f => (post f).viscosity
      rate := fun f t => (post f).rate t }
  · intro f t
    unfold trend
    rw [(post f).low, Mask.cut]
    split
    · change ‖reg .narrow .low (f.1.1 t) + (0 : Low.X) t‖ ≤ _
      rw [MCad.zero_apply, add_zero]
      exact reg_bill _ _ le_rfl
    · rw [norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · intro f t h
    refine ((post f).low t).trans ?_
    rw [Mask.cut, e]
    exact ite_eq_right h
  · intro f t a hi
    have nn := (norm_nonneg _).trans hi.narrow
    by_cases ht : t ∈ Ico ti Age.last
    · rcases lt_or_ge t 1 with h | h
      · rw [WindLine.ramp f ⟨ht.1, h⟩]
        refine le_trans ?_ (loosen nn)
        have m := MixLaw.norm t.col
        exact um_add (um_smul_left m (reg_bill _ _ hi.narrow))
          (um_smul_left (by trop [m]) (reg_bill _ _ hi.wide))
      · have c : t ∈ Ico 1 Age.last := ⟨h, ht.2⟩
        rw [WindLine.cavity f c]
        unfold cavityWind
        obtain ⟨base, child⟩ := stamped HomeReady.ready.pack c
        refine um_add (um_add ?_ (move_bill _ child (max_le hi.len hi.center))) ?_
        · exact (um_add (reg_bill _ _ hi.wide) (pole_bill _ hi.sing)).trans (loosen nn)
        · rw [mul_comm (stepFee 510)]
          exact norm_smul_le_of_le hi.rate
            ((um_add (reg_bill _ _ base) (pole_bill _ child)).trans cover_bill)
    · rw [off f ht, norm_zero]; exact mul_nonneg (Real.exp_pos _).le nn

end

/-!
## Cavity reparametrization test

A pure clock channel defaults to zero off the cavity, and
changes the *physical* time in the cavity. We
pay with a literal lift of the resulting variation. At velocity
level there are two terms: use
`rate • velocity + phase • velocity'` (`phase` integrates `rate`).
Matching the modeled response requires including the singular child's own
rate (read on the parent clock) **and** the motion of the extension center.
Outside the cavity, both terms are simply cut out.
-/

open TrajectoryColumnBounds

/-! ### Model cavity -/

private lemma narrow_off [Scale] [Params] [Score] {f d}
    (h : AssayBounds.Clock f d) {t} (ht : t ∉ Ico 1 Age.last) : f.1.1 t = 0 := by
  rw [h.narrow, (h.off t ht).1, map_zero]

section
wvariable Report Rig.Ready Home Repinning.Base Score

private lemma early {f d} (h : AssayBounds.Clock f d) :
    (trend f).1 = 0 ∧ (trend f).2.1.1 = 0 := by
  have cut (a b t) (hb : b ≤ (1 : Tm)) :
      Mask.cut a b t (Read.dBlue (f,0) t) = 0 := by
    unfold Mask.cut
    split
    · rename_i hm
      change Vent.reg .narrow .low (f.1.1 t) + (0 : Low.X) t = 0
      rw [narrow_off h (fun m => (hm.2.trans_le hb).not_ge m.1),
        map_zero, MCad.zero_apply, add_zero]
    · rfl
  refine ⟨Prod.ext (SmTime.trace_ext fun t => ?_) ((post f).viscosities.trans h.visc),
    MCad.ext fun t => ((post f).low t).trans ?_⟩
  · refine ((post f).sky.trace t).trans ?_
    rw [cut _ _ _ (by norm_num), Prod.fst_zero, map_zero, map_zero, MCad.zero_apply]
  · rw [MCad.zero_apply]; exact cut _ _ _ (Rig.Ready.span.2.trans (by norm_num))
end

section
wvariable Trend Score

private lemma late_off {f d} (h : AssayBounds.Clock f d) {t}
    (ht : t ∉ Ico 1 Age.last) : (trend f).2.1.2 t = 0 := by
  obtain ⟨r, speed, c, j⟩ := h.off _ ht
  apply norm_le_zero_iff.mp
  have cheap : ProbeEstimates.Cheap (lookFeed f t) 0 :=
    ⟨norm_le_zero_iff.mpr (narrow_off h ht), norm_le_zero_iff.mpr r,
      norm_le_zero_iff.mpr (show f.2.1.1 t = 0 by rw [h.rate, speed]),
      norm_le_zero_iff.mpr c, norm_le_zero_iff.mpr j, norm_le_zero_iff.mpr h.length⟩
  exact (Trend.high cheap).trans (mul_zero _).le
end

section
wvariable WindLine ReturnCalibration.Script

private lemma late {f d} (h : AssayBounds.Clock f d) {t} (ht : t ∈ Ico 1 Age.last) :
    (trend f).2.1.2 t = d t • dialValue Home.address.1 t.col +
      AssayBounds.shift d t • dialRate Home.address.1 t.col := by
  have life : t ∈ Age.life := ⟨zero_le_one.trans ht.1, ht.2⟩
  have hr := (Script.reads life).2.2.1
  have hj := (Script.reads ((Age.good.up_lifespan _).mpr ht)).2.2.2
  have move : (f.2.2.2.2, f.2.2.1 t) = AssayBounds.shift d t •
    ((0 : 𝓡), -HarmonicTransfer.Slot.boost) := by
    rw [h.length, h.center t ht, Prod.smul_mk, smul_zero, neg_smul, smul_neg]
  rw [WindLine.cavity _ ht, add_comm (d t • _)]
  simp only [cavityWind, Ports.child, ite_eq_left (one_le_col ht), h.rate, move, h.regular _ ht,
    h.singular _ ht, hr, hj, ← during_child life, dialRate, dialValue, mul_smul, map_smul, smul_add]
  rfl
end

/-! ### The actual stroke -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def Stroke (b : ℝ) (v : ℝ → E) (d : Cad ℝ) (k : Cad E) : Prop :=
  ∀ t, k t = if t ∈ Ico 1 b then d t • v t + (∫ s in 1..t, d s) • deriv v t else 0

private lemma stroke {b : ℝ} (hb : 1 ≤ b) {v : ℝ → E} (hv : ContDiff ℝ 1 v) (d : Cad ℝ) :
    ∃ k, Stroke b v d k := by
  let M : ℝ × ℝ → E := fun (t,z) => z • v t + (∫ s in 1..t, d s) • deriv v t
  have cont : Continuous M :=
    (continuous_snd.smul (hv.continuous.comp continuous_fst)).add
      (((intervalIntegral.continuous_primitive d.intervalIntegrable 1).smul
        (hv.continuous_deriv le_rfl)).comp continuous_fst)
  have proj := (IsCad.projIcc _ _ hb).map continuous_subtype_val
  refine ⟨Cad.segment 1 b (Cad.mk _ ((proj.prod d.isCad).map cont)), fun t => ?_⟩
  rw [Cad.segment_apply]
  split
  · rename_i ht
    rw [Cad.mk_apply, projIcc_of_mem _ (Ico_subset_Icc_self ht)]
  · rfl
end

private lemma cave [Scale] (T : RepresentativeSequence ℝ) :
    (Ev i, T i ∈ Ico 1 (lastTime i)) ↔ Hyper.mk T ∈ Ico 1 Age.last := by
  rw [Age.last_eq, mem_Ico]
  transfer i
  rfl

section
wvariable WindLine ReturnCalibration.Script Trend TrajectoryColumnBounds

private lemma represents_high {f d} (h : AssayBounds.Clock f d)
    {v} (s : Swing Home.address.1 v)
    {D} (hd : Represents D d) {K : ∀ i, Raw.High i}
    (hk : Ev i, Stroke (lastTime i) (v i) (D i) (K i)) :
    Represents K (trend f).2.1.2 := by
  refine MCad.represents_iff.mpr fun T => ?_
  by_cases ht : Hyper.mk T ∈ Ico 1 Age.last
  · have l : Hyper.mk T ∈ Age.life := ⟨zero_le_one.trans ht.1, ht.2⟩
    have c : (Hyper.mk T).col ∈ Icc 1 HarmonicTransfer.Slot.last := ⟨one_le_col ht, (during_slot l).2⟩
    have t := Hyper.projectsTo_mk.mp (during l)
    have a : Represents (fun _ => 1) (1 : 𝓡) := Hyper.projectsTo_mk.mp Age.projectsTo_one
    rw [late h ht]
    refine (((Rep.atCad hd rfl).smul (s.val t c)).add
      ((MCad.represents_ii a t hd).smul (s.rate t c))).congr ?_
    filter_upwards [hk, (cave T).mpr ht] with i hi ht
    rw [hi _, ite_eq_left ht]
  · rw [late_off h ht]
    refine Represents.zero.congr ?_
    filter_upwards [hk, holds_not.mpr (mt (cave T).mp ht)] with i hi ht
    rw [hi _, ite_eq_right ht]
end

private lemma stroke_rise [Scale] [Params] {i} {v : ℝ → high.Raw i}
    (hv : ContDiff ℝ 1 v) {H : R.Movie} (read : ∀ t, ⇑(v t) = H t)
    {d k} (hk : Stroke (lastTime i) v d k) (off : ∀ t ∉ Ico 1 (lastTime i), d t = 0) :
    Clockrise i H ((0,k),0,d) := by
  obtain rfl := funext read
  refine ⟨rfl, rfl, fun ht => ⟨(hk _).trans (ite_eq_right ht), off _ ht⟩, fun t ht => ?_⟩
  have h : dt (fun u => ⇑(v u)) t = ⇑(deriv v t) := funext fun x =>
    ((SolX.eval x).hasFDerivAt.comp_hasDerivAt _
      (hv.differentiable one_ne_zero t).hasDerivAt).deriv
  rw [h]
  exact congrArg (fun a : high.Raw i => ⇑a) ((hk t).trans (ite_eq_left ht))

section
wvariable Trend Score

private lemma clock_rate {f d} (h : AssayBounds.Clock f d) :
    (trend f).2.2.2 = d ∧ ∃ D, Represents D d ∧ ∀ i, ∀ t ∉ Ico 1 (lastTime i), D i t = 0 := by
  have stay (t) : (if t ∈ Ico 1 Age.last then d t else (0 : 𝓡)) = d t :=
    ite_eq_left_iff.mpr fun ht => (h.off _ ht).2.1.symm
  constructor
  · exact MCad.ext fun t => by rw [Trend.rate, h.rate, stay]
  obtain ⟨_, hd⟩ := exists_represents d
  have s := Rep.segment hd (show Represents (fun _ => 1) (1 : Tm) from rfl) Age.last_eq.symm
  have fixed : MCad.segment 1 Age.last d = d :=
    MCad.ext fun _ => by rw [MCad.segment_apply, stay]
  rw [fixed] at s
  exact ⟨_, s, fun i t ht => (Cad.segment_apply ..).trans (ite_eq_right ht)⟩
end

section
wvariable Trend Report Rig.Ready WindLine ReturnCalibration.Script TrajectoryColumnBounds

private lemma rise {v} (s : Swing Home.address.1 v) {f d} (h : AssayBounds.Clock f d) :
    ∃ e : ∀ i, Raw.WEnv i,
      Represents e (trend f).2 ∧ Represents (fun i => (e i).2.2) d ∧
      (Ev i, Clockrise i ((trial Home.address.1).per i) (e i)) := by
  obtain ⟨rate, D, hd, off⟩ := clock_rate h
  have make : Ev i, ∃ k, Stroke (lastTime i) (v i) (D i) k :=
    s.smooth.mono fun i hv => stroke (Age.R.good i).one_lt_last.le hv _
  obtain ⟨K, hk⟩ := holds_exists_dep.mp make
  refine ⟨fun i => ((0,K i),0,D i), ?_, hd, ?_⟩
  · have post : (trend f).2.2.1 = 0 := by rw [Trend.post, h.visc]; rfl
    have shape : (trend f).2 = ((0,(trend f).2.1.2),0,d) :=
      Prod.ext (Prod.ext (early h).2 rfl) (Prod.ext post rate)
    rw [shape]
    exact (Represents.zero.prod (represents_high h s hd hk)).prod (Represents.zero.prod hd)
  · filter_upwards [s.smooth, s.pages, hk] with i hv read k
    exact stroke_rise hv read k (off i)
end

/-! ### Base lift to the chamber -/

open Function (uncurry) in
private lemma fees {H : R.Movie} {t B : ℝ}
    (h : ∀ x, JetBoundAt 2 1 1 (uncurry H) (t,x) B) :
    bcNorm 1 (H t) ≤ 2 * B ∧ bcNorm 1 (dt H t) ≤ 2 * B := by
  have e : dt H t = fun x => fderiv ℝ (uncurry H) (t,x) (1,0) :=
    funext fun x => fderiv_left_eq ((h x).smooth.differentiableAt (by simp)) _
  rw [e]
  refine ⟨JetBoundOn.sup_le (fun x _ => ?_) univ_nonempty,
    JetBoundOn.sup_le (fun x _ => ?_) univ_nonempty⟩
  · exact (((h x).order (by decide)).slice_right).weaken
      (by rw [two_mul]; exact le_add_of_nonneg_right (h x).nonneg)
  · exact (((h x).dir (k := 1) one_pos (1,0)).slice_right).weaken
      (by simp [Prod.norm_def, one_add_one_eq_two])

public theorem clockwise :
    WStep (Report Rig.Ready Trend WindLine HomeReady ReturnCalibration.Script
        Prices Binding Ticking Downbeat.Ready)
      (: Clockwise) := by
  filter_upwards
  intros
  have hx := HomeReady.ready.pack
  have bill := Prices.arm hx
  obtain ⟨_, s⟩ := Ticking.runs hx
  obtain ⟨w, hw, heard⟩ := (Binding.book hx).view
  refine ⟨(trial Home.address.1).per, w, hw, ?_, fun h => (early h).1, rise s⟩
  obtain ⟨a, mixed⟩ := bill.mixed 2
  refine ⟨_, (PolyGrowth.const (2 : ℝ)).mul (polyGrowth_scalePower a), ?_⟩
  filter_upwards [Downbeat.Ready.times, bill.roll, mixed, heard] with i times roll mh view
  refine ⟨view.1, ?_, roll.smooth, roll.per, fun t ht =>
    fees (mh t ⟨le_trans (by norm_num) ht.1, ht.2⟩)⟩
  intro t ht
  have late := times.2.trans (le_trans (by norm_num) ht.1)
  rw [R.read, ite_eq_right late.not_gt]
  exact view.2.2 t ⟨late, ht.2⟩

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
