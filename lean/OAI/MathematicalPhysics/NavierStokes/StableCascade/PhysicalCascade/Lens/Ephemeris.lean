module

public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.SmoothRep
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Forecast
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Feeds
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Shell
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Course
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Ship
import OAI.Analysis.AsymptoticField.MovingDomain.SharpArcs
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Bands
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.Purse
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Exterior comparison

We must see the slot field — through first derivative, with very
small errors — at eligible points. Specify a criterion using
only nominal data (`Oriented`); this is what the display can test.
We show that passing the test indeed suffices: `ephemerisStep`,
packaging the predicate and its soundness for the exterior users.

For the proof:
* an observation represents (locally) a sharp field agreeing
  with our comparison field up to a tiny discrepancy;
* the aperture coefficients used in observations have a choice of
  representatives; we calibrate them to match the nominal data;
* we're clear of the pole (or it's switched off, first year);
* stamp clearance suffices to observe chamber sources and to
  access the cargo formula for the slot wind.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PhysicalCascade.Lens

open Analysis.AsymptoticField Set Filter
open scoped FastVector FastCol Topology

/-! ## Exterior test -/

@[expose] public section

open Calendar Cage ChamberPackets FrameRegistration.Score

variable [Scale] [Params] [Calendar] [Almanac] [Castle] [ReelClock]

abbrev parent (i a j) := time i (a + 1) j

def ray (i : ℕ) (t : ℝ) (k : Aperture) :=
  (nominal i t).vel (regular i k + yRef i t)

/-- Nominal prediction. -/
def chart (i a j : ℕ) (k w : Aperture) :=
  ray i (parent i a j) k + yRef i (time i a j) +
    arriving i a (nominal i (time i a j)) w

/-- No occlusion by the `D` chamber. -/
def Clear (i : ℕ) (t : ℝ) (x : R3) :=
  0.13 ≤ t → D i t x ≤ 0.77

structure Vista (i a j : ℕ) (x : R3) : Prop where
  zone : x ∈ zone i a j
  clear : Clear i (time i a j) x

variable [FrameRegistration.Score]

/-- These candidate coefficients are close to nominal. Only need
an arriving coefficient when looking into a later year. -/
structure Calibrated (i a j : ℕ) (k w : Aperture) : Prop where
  ray : ‖rawH i (parent i a j) - k‖ ≤ (big 298 i)⁻¹
  pole : 0 < a → ‖rawJ i (Age.R.up i (time i a j)) - w‖ ≤ (big 298 i)⁻¹

/-- Weather's local test. A field aligns with the nominal
prediction here (for any of the allowed aperture coefficients). -/
structure Oriented (i a j : ℕ) (x : R3) (u : R3 → R3) : Prop where
  vista : Vista i a j x
  close {k w} : Calibrated i a j k w →
    JetBoundAt 1 1 1 (u - chart i a j k w) x (big 291 i)⁻¹

class Ephemeris [Propellant] : Prop where
  sight {i a j x u} : Oriented i a j x u → MatchesWind i a j x u

end

section
variable [Scale] [p : Params] [Calendar] [Almanac] [Separated p]
variable {i a j : ℕ} [Funded i] [Stamped i]

/-- Looking through the aperture gives clearance automatically.
The chamber counter and the neck cannot be close simultaneously. -/
public theorem clear_aperture {x : R3} (hx : x ∈ inside i a j) {f : Frame}
    (hp : Position i (parent i a j) f) :
    Clear i (parent i a j) (f.space x) := by
  have h := through hp hx
  intro _
  apply le_of_not_ge
  intro hD
  have := Stamped.separate (time_pockets (Nat.succ_ne_zero a))
    (le_trans (by norm_num) hD)
  exact this.not_ge (le_trans (by norm_num) h)

end

open StableCascade Guard

/-! ## Observations -/

section
variable [Scale]

abbrev Spatial (u : RepresentativeSequence (R3 → R3))
    (v : AsymptoticVector3 → AsymptoticVector3) (S : Set AsymptoticVector3) :=
  SMRepOn u (fun x : CEu 3 => CEu.ofVc (v x.toVc)) (CEu.toVc ⁻¹' S)

variable {s : 𝓡} {y : AsymptoticVector3} {g u : RepresentativeSequence (R3 → R3)} {v w : Guard.Wind}
theorem spatial_reg {v : AsymptoticVector3 → AsymptoticVector3} {S : Set AsymptoticVector3}
    (h : Spatial u v S) (hy : S ∈ 𝓝 y) : RegularAt v y :=
  (CEu.toVc_smooth.comp_univ (h.comp
    (CEu.ofVc_smooth.mono (subset_univ S)) (fun _ p => p))).regOn.regAt hy

variable [p : Params]

/-- Locally an exact representative up to a tiny change of
value and derivative in the sharp field. -/
def Observes (s : 𝓡) (y : AsymptoticVector3)
    (u : RepresentativeSequence (R3 → R3)) (w : Guard.Wind) :=
  RegularAt (w s) y ∧ ∃ v : Guard.Wind, ∃ S : Set AsymptoticVector3, S ∈ 𝓝 y ∧
    Spatial u (v s) S ∧ VGap v w (Guard.micro 294) s y

theorem Observes.exact {S} (h : Spatial u (w s) S) (hy : S ∈ 𝓝 y) :
    Observes s y u w :=
  ⟨spatial_reg h hy, w, S, hy, h, .refl (Real.exp_pos _).le⟩

theorem Observes.add (h₁ : Observes s y g v) (h₂ : Observes s y u w) :
    Observes s y (fun i => g i + u i) (v + w) := by
  obtain ⟨d, a, S, hs, ha, ga⟩ := h₁
  obtain ⟨e, b, T, ht, hb, gb⟩ := h₂
  exact ⟨d.add e, a + b, S ∩ T, inter_mem hs ht,
    (ha.mono inter_subset_left).add (hb.mono inter_subset_right),
    ga.add gb (spatial_reg ha hs) d (spatial_reg hb ht) e⟩

theorem Observes.zero (h : Ev i, u i = 0) (hw : w s = 0) :
    Observes s y u w := by
  refine Observes.exact (S := univ) ?_ univ_mem
  rw [hw]
  exact SMRepOn.zero.congr_represents fun _ _ _ _ => h.mono fun _ hi => hi.eventuallyEq

open Slot

omit [Params] in
theorem ratio_represents : Represents ratio Nscl := represents_cpowN _
omit [Params] in
theorem inverse_represents : Represents (fun i => (ratio i)⁻¹) Nscl⁻¹ :=
  ratio_represents.inv Slot.Nscl_pos.ne'

/-- Apply the inbound motion to an observation of the field
in the preceding stage of the pull. Space chart given by the
nominal exterior frame. -/
theorem Observes.across {t : RepresentativeSequence ℝ} (ht : Represents t (Slot.phi s))
    (h : Observes (Slot.phi s) (Guard.outside (Slot.phi s) y) u w) :
    Observes s y (fun i => (nominal i (t i)).vel (u i)) (Guard.inbound w) := by
  obtain ⟨d, v, S, hs, hv, g⟩ := h
  let f := Guard.outside (Slot.phi s)
  have map : RegularAt f y :=
    (RegularAt.const _).add ((RegularAt.const _).smul RegularAt.id)
  refine ⟨(RegularAt.const _).smul ((d.comp map).add (RegularAt.const _)), Guard.inbound v, f ⁻¹' S,
    map.diff.continuousAt hs, ?_, ?_⟩
  · have hp : Represents (fun i => pole i (t i)) (CEu.ofVc _) := Home.pole ht
    have hb : Represents PhysicalCascade.boost (CEu.ofVc _) := Home.boost
    have act : Spatial (fun i => (nominal i (t i)).space) f (f ⁻¹' S) :=
      (SMRepOn.const hp).add ((SMRepOn.const inverse_represents).smul SMRepOn.id)
    have eq (i : ℕ) (t : ℝ) (f : R3 → R3) :
        (nominal i t).vel f =
          fun x => (ratio i)⁻¹ • (f ((nominal i t).space x) + PhysicalCascade.boost i) := by
      funext x
      simp [Frame.vel, Frame.space, nominal]
    simp_rw [eq]
    exact (SMRepOn.const inverse_represents).smul
      ((hv.comp act (fun _ p => p)).add (SMRepOn.const hb))
  · constructor
    · rw [Guard.inbound, Guard.inbound, ← smul_sub, add_sub_add_right_eq_sub]
      trop [g.1]
    · intro k
      simp only [dirDerivWithin, fderivWithin_univ, Guard.fderiv_inbound, smul_apply,
        ← smul_sub]
      have hg := g.2 k
      simp only [dirDerivWithin, fderivWithin_univ] at hg
      trop [hg]

public theorem regular_represents [HarmEvalTheory]
    {k : RepresentativeSequence Aperture} {j : Col Aperture}
    (hk : Represents k j) :
    SMRep (fun i => regular i (k i)) (fun y : CEu 3 => CEu.ofVc (Slot.regField j y.toVc)) := by
  have hr := (represents_cpowN _).inv (cpowN_pos Ex.Rc).ne'
  exact ((HarmEvalTheory.rep_eval _).comp_univ
    ((SMRepOn.const hk).prodMk ((SMRepOn.const hr).smul SMRepOn.id))).congr
    (fun _ _ => rfl) -- separate sharp side for defeq cost

/-! Tiny raw errors pay for changes of the observations at the
very end (as do exterior price gaps). -/

theorem tiny {a b : RepresentativeSequence R3} {z z' : AsymptoticVector3} (hr : VRep b z)
    (h : a - b ≼ scalePower (-p.B 291)) (hd : ‖z - z'‖ ≤ Guard.micro 291) :
    ∃ y, VRep a y ∧ ‖y - z'‖ ≤ Guard.micro 291 := by
  obtain ⟨d, r⟩ := VRep.of_poly ⟨_, h⟩
  refine ⟨d + z, by simpa using r.add hr, ?_⟩
  rw [add_sub_assoc]
  trop [r.norm_le_exp_iff.mpr h, hd]

variable [FarApart] [Guard.Keel] {x h : RepresentativeSequence R3} {k : AsymptoticVector3}

theorem Observes.finish (o : Observes s y g w)
    (hx : VRep x y) (hh : VRep h k) (hk : ‖k‖ ≤ 1)
    (gap : VGap Keel.v w (Guard.micro 999) s y)
    (e : Ev i, JetBoundAt 1 1 1 (u i - g i) (x i) (big 291 i)⁻¹) :
    NearWind u x h s y k := by
  obtain ⟨-, v, S, hs, hv, d⟩ := o
  have pa : VGap v Keel.v (Guard.micro 291) s y :=
    (d.trans (gap.symm.weaken (by trop))).weaken (by trop)
  have nx : (CEu.toVc ⁻¹' S) ∈ 𝓝 (CEu.ofVc y) := hs
  constructor
  · refine tiny (hv.repOn (mem_of_mem_nhds nx) hx) (Growth.of_le_scalePower ?_) pa.1
    simp_rw [scalePower_neg]
    exact e.mono fun i hi => hi.norm_le
  · have jet := hv.fderiv_apply (mem_of_mem_nhds nx) hx
      (uniqueDiffWithinAt_of_mem_nhds nx) (show Represents h (CEu.ofVc k) from hh)
    rw [fderivWithin_of_mem_nhds nx] at jet
    have vrep : VRep (fun i => fderiv ℝ (g i) (x i) (h i)) (fderiv 𝓡 (v s) y k) := jet
    refine tiny vrep ?_ ?_
    · have small : h ≼ scalePower 0 := hh.norm_le_exp_iff.mp (by simpa using hk)
      rw [← add_zero (-p.B 291)]
      refine Growth.mul_bound_scalePower (.refl _) small ?_
      filter_upwards [e, (hv.tameOn (mem_of_mem_nhds nx) hx).contDiffAt 1] with i j dg
      have diff := dg.differentiableAt (by decide)
      have du : DifferentiableAt ℝ (u i) (x i) := by
        simpa using (j.smooth.differentiableAt (by decide)).add diff
      have cost := j.fderiv_le one_pos le_rfl
      rw [fderiv_sub du diff, div_one] at cost
      rw [Real.norm_of_nonneg (scalePower_pos _ _).le, scalePower_neg]
      exact (fderiv ℝ (u i) (x i) - _).le_of_opNorm_le cost _
    · simpa only [dirDerivWithin, fderivWithin_univ] using
        (pa.2 k).trans (mul_le_of_le_one_right (Real.exp_pos _).le hk)

end

/-! ## Calibration

There are two coefficient changes to charge: the ideal booking
change already present in the bill and then that allowed in the
final home stamp.
-/

open Transfer

section
open Ports Repinning ReturnCalibration

theorem bill [Scale] [Params] {d : Dial} {k : Line} {A}
    (hc : MovingDomain.PathExtensionBound d.clock k A) (he : hours.indicator k = k)
    (s : 𝓡) : ‖k s‖ ≤ A := by
  by_cases hs : s ∈ hours
  · exact hc.val.bound hs
  · rw [← he, Set.indicator_of_notMem hs, norm_zero]
    exact hc.val.nonneg

theorem combine [Scale] [p : Params] [FarApart] (y) {x : FrameRegistration.FieldsAt}
    (e : ‖y‖ ≤ legit) (f : ‖x - y‖ ≤ error 971) : ‖x‖ ≤ Real.exp (-p.B 301) := by
  rw [← sub_add_cancel x y]
  trop [e, f]

/-- Keep the sharp precision on reading representatives,
using aperture calibration headroom. -/
theorem ticket [Scale] [p : Params] [FarApart]
    {t : RepresentativeSequence ℝ} {s : 𝓡} (ht : Represents t s)
    (K : FrameRegistration.Fields) (W : 𝓡 → FrameRegistration.FieldsAt)
    (h : ‖K (Hyper.mk t) - W (Hyper.mk t).col‖ ≤ Guard.micro 301) :
    Ev i, ‖reprSeq K i (t i) - reprSeq (W s) i‖ ≤ (big 298 i)⁻¹ := by
  rw [(Hyper.projectsTo_mk.mpr ht).col] at h
  have hr := (Rep.atMk (represents_reprSeq K) t).sub (represents_reprSeq (W s))
  change Ev i, _ ≤ (scalePower (p.B 298))⁻¹ i
  rw [← scalePower_neg]
  exact (hr.eventually_lt (h.trans_lt (by trop))).mono fun _ e => e.le

wvariable FarApart Script Voucher HomeReady Repinning.Receipt

theorem calibration {t} (ht : t ∈ Age.life) :
    ‖FrameRegistration.Score.H t - payload t.col‖ ≤ Guard.micro 301 ∧
    ‖FrameRegistration.Score.J t - outgoing (Slot.warp t.col)‖ ≤ Guard.micro 301 := by
  have h := Voucher.resident.cheap.bill
  have h' := HomeReady.ready.pack
  unfold ReturnCalibration.Stamp at h'
  constructor
  · rw [(Script.reads ht).1, Pack.H, Receipt.regular, Pi.add_apply, add_sub_cancel_left]
    exact combine (Coupon.ideal.h t.col)
      (bill h.h (congrArg Prod.fst h.trim) t.col)
      (bill h'.price.h h'.price.trimH t.col)
  · rw [(Script.reads ht).2.1, ReturnCalibration.shadow,
      Function.comp_apply, Pack.J, Receipt.outgoing,
      Pi.add_apply, add_sub_cancel_left]
    exact combine (Coupon.ideal.j (Slot.warp t.col))
      (bill h.j (congrArg (fun b => b.2.1) h.trim) _)
      (bill h'.price.j h'.price.trimJ _)

end

/-! ## Refraction

The stamp gives clearance through the entire waking span,
including boundary times (both raw and sharp). Before it
we're automatically lit, and both the raw reference wind
and sharp source vanish.
-/

-- The intermediate claims on observations in each stage are all in
-- the same scenario; keep uniform contexts (some hypotheses unused).

section
variable [Scale]
variable [Params]

omit [Params] in
theorem season_bound {t : RepresentativeSequence ℝ} {s : 𝓡}
    (ht : Represents t s) (he : Ev i, t i ∈ season i) :
    s ∈ Icc 0 Slot.last :=
  ⟨Represents.zero.le ht (he.mono fun _ h => h.1),
    ht.le Slot.represents_physLast (he.mono fun _ h => h.2)⟩

omit [Params] in
theorem season_life {t : RepresentativeSequence ℝ} {s : 𝓡}
    (ht : Represents t s) (he : Ev i, t i ∈ season i) :
    s ∈ Guard.life :=
  Icc_subset_Icc_left (by norm_num) (season_bound ht he)

end

section
open Cage ChamberPackets

wvariable FarApart PhysicalCascade.Echo Guard.Shoal

variable {t : RepresentativeSequence ℝ} {s : 𝓡}
  {x : RepresentativeSequence R3} {y : AsymptoticVector3}
variable (ht : Represents t s) (hx : VRep x y) (he : Ev i, t i ∈ season i)
variable (hc : Ev i, Clear i (t i) (x i))

include ht hx he hc

omit [FarApart] [Keel] [BufferedCylinder.Day] [Patch] [Shoal] in
theorem d_clear (hw : Ev i, 0.13 ≤ t i) : Rooms.d s y ≤ 0.77 :=
  (Echo.d ht hx ((he.and hw).mono fun _ h => ⟨h.2, h.1.2⟩)).le
    (Represents.ofScientific ..)
    ((hc.and hw).mono fun _ h => h.1 h.2)

theorem lit : Guard.Lit s y := by
  rcases holds_em (fun i => 0.13 ≤ t i) with hw | hw
  · rcases le_total BufferedCylinder.Day.park s with h | h
    · exact .inr (.inl h)
    have b := d_clear ht hx he hc hw
    rw [Shoal.parked ⟨Guard.dStart_represents.le ht hw, h⟩] at b
    have n := Guard.round_inner (cpowN_pos _) (b.trans_lt (by norm_num))
    exact .inr (.inr (lt_of_lt_of_le (by trop) n))
  · exact .inl (ht.le Guard.dStart_represents (hw.mono fun _ h => le_of_not_ge h))

wvariable Guard.Shell Slots ReelClock.Fixed ReelClock.OK Outlook Fortified

omit [FarApart] [Patch] [Shoal] in
theorem refract :
    Observes s y (fun i => yRef i (t i)) Transfer.source := by
  have nh := (season_bound ht he).1
  rcases holds_em (fun i => 0.13 ≤ t i ∧ ReelClock.a i ≤ t i) with hw | hw
  · have hp : Ev i, t i ∈ play i := (he.and hw).mono fun i h =>
      ⟨h.2.2, by rw [ReelClock.Fixed.finish]; exact h.1.2⟩
    have sp : s ∈ ReelClock.span :=
      ⟨ReelClock.OK.represents_a.le ht (hp.mono fun _ h => h.1),
        ht.le ReelClock.OK.represents_b (hp.mono fun _ h => h.2)⟩
    have clear := d_clear ht hx he hc (hw.mono fun _ h => h.1)
    have gap := Outlook.gap sp (clear.trans (by norm_num))
    refine ⟨(Shell.source_regular (season_life ht he)).regAt univ_mem,
      Basin.wind, univ, univ_mem, ?_, gap⟩
    have wind := CEu.ofVc_smooth.comp_univ ((Fortified.wind ht hp).comp_univ CEu.toVc_smooth)
    refine wind.congr_represents ?_
    intro _ _ _ _
    filter_upwards [hw] with i hi
    rw [yRef, ite_eq_left hi]
  · have h₀ : s ≤ ReelClock.ent := by
      rcases holds_em (fun i => 0.13 ≤ t i) with h | h
      · exact ht.le ReelClock.OK.represents_a
          ((h.and hw).mono fun _ a => le_of_not_ge fun e => a.2 ⟨a.1, e⟩)
      · exact (ht.le Guard.dStart_represents (h.mono fun _ a => le_of_not_ge a)).trans Slots.start.le
    exact Observes.zero (hw.mono fun _ h => ite_eq_right h) (Outlook.early ⟨nh, h₀⟩)

end

/-! ## Pole

Away from the pole use the outer formula on an open set. Raw
evaluation there is outside even the filling of the pole. The
angles here are nominal.
-/

open Calendar ChamberPackets.Slot

section
variable [Scale] [p : Params]

def kernel (i : ℕ) (t : ℝ) (w : Aperture) (x : R3) :=
  ratio i • w.outer ((ratio i / rc i) • (x - pole i t))

theorem back (i : ℕ) (t : ℝ) (x : R3) :
    (nominal i t).symm.space x = ratio i • (x - pole i t) := by
  simp [Frame.space, nominal, smul_sub]
  abel

theorem germ [HarmFrame] {i a : ℕ} {t : ℝ} (w : Aperture) {x : R3}
    (ha : 0 < a) (hx : acr 1170 i < ‖(nominal i t).symm.space x‖) :
    arriving i a (nominal i t) w =ᶠ[𝓝 x] kernel i t w := by
  have hc : ContinuousAt (fun y => ‖(nominal i t).symm.space y‖) x := by
    simp_rw [back]
    fun_prop
  rw [arriving, ite_eq_right ha.ne']
  filter_upwards [hc.eventually (lt_mem_nhds hx)] with z hz
  rw [Frame.pull, singular_outer _ hz.le, back, ← mul_smul]
  simp [kernel, nominal, div_eq_mul_inv, mul_comm]

variable [HarmFrame] [HarmEvalTheory]

/-- Away from the pole even on the small filling scale. -/
def clears (s : 𝓡) : Set AsymptoticVector3 :=
  {z | Real.exp (Ex.Rc - p.S 1170 - Ex.N) < ‖z - Slot.center s‖}

theorem singular_place {a : RepresentativeSequence ℕ} (ha : Ev i, 0 < a i)
    {t : RepresentativeSequence ℝ} {s : 𝓡} (ht : Represents t s)
    {w : RepresentativeSequence Aperture} {j : Col Aperture} (hw : Represents w j) :
    Spatial (fun i => arriving i (a i) (nominal i (t i)) (w i)) (Slot.singFieldR s j) (clears s) := by
  have hr := ratio_represents.div (represents_cpowN _) Slot.Rc_pos.ne'
  have hp : Represents (fun i => pole i (t i)) (CEu.ofVc _) := Home.pole ht
  have h : Spatial (fun i => kernel i (t i) (w i)) (Slot.singFieldR s j) (clears s) := by
    refine (SMRepOn.const ratio_represents).smul ((HarmEvalTheory.rep_outer _).comp
      ((SMRepOn.const hw).prodMk
        ((SMRepOn.const hr).smul (SMRepOn.id.sub (SMRepOn.const hp)))) ?_)
    intro y hy
    change Real.exp _ < ‖y.toVc - Slot.center s‖ at hy
    change (Nscl / Rc) • (y.toVc - Slot.center s) ≠ 0
    exact smul_ne_zero (div_ne_zero Slot.Nscl_pos.ne' Slot.Rc_pos.ne')
      (norm_pos_iff.mp ((Real.exp_pos _).trans hy))
  refine h.congr_represents ?_
  intro x y hy hx
  change Real.exp _ < ‖y.toVc - Slot.center s‖ at hy
  have d : Ev i, scalePower (Ex.Rc - p.S 1170 - Ex.N) i < ‖x i - pole i (t i)‖ := by
    by_contra! hd
    have vr : VRep x y.toVc := hx
    exact hy.not_ge ((vr.sub (Home.pole ht)).norm_le_exp_iff.mpr (Growth.of_le_scalePower hd))
  filter_upwards [d, ha] with i hd hi
  rw [scalePower_sub] at hd
  apply germ _ hi
  rw [back, norm_smul, Real.norm_of_nonneg (scalePower_pos _ _).le]
  exact (div_lt_iff₀' (scalePower_pos _ _)).mp hd

end

/-! ## Gaze

At one sharp query with raw vantage points, nominate both
apertures from the high-degree ports.
-/

section
variable [Scale] [p : Params] [Calendar] [Almanac]

/-- An observation, with its sharp coordinates. -/
structure Gaze where
  a : RepresentativeSequence ℕ
  j : RepresentativeSequence ℕ
  x : RepresentativeSequence R3
  s : 𝓡
  y : AsymptoticVector3
  clock : Represents (fun i => time i (a i) (j i)) s
  site : VRep x y
  valid : Ev i, Vista i (a i) (j i) (x i)

namespace Gaze

variable (q : Gaze)

abbrev t (i) := time i (q.a i) (q.j i)
abbrev up (i) := Age.R.up i (q.t i)
abbrev dn (i) := parent i (q.a i) (q.j i)

/-- We are observing with an arriving aperture (year after the first). -/
def Open := Ev i, 0 < q.a i

theorem safe : Ev i, q.t i ∈ season i := .of_forall fun _ => time_season ..

theorem clear : Ev i, Clear i (q.t i) (q.x i) := q.valid.mono fun _ h => h.clear

theorem life : q.s ∈ Guard.life := season_life q.clock q.safe

theorem upClock : Represents q.up (Slot.psi q.s) :=
  (q.clock.sub Represents.one).mul ((represents_cpowN _).pow 2)

theorem dnClock : Represents q.dn (Slot.phi q.s) :=
  (Represents.one.add (q.clock.div ((represents_cpowN _).pow 2)
    (pow_ne_zero _ Slot.Nscl_pos.ne'))).congr
    (.of_forall fun _ => (time_succ ..).symm)

theorem dnAge : Hyper.mk q.dn ∈ Age.life :=
  (Age.mem_life _).mpr (.of_forall fun _ => time_life ..)

theorem upAge (ho : q.Open) : Hyper.mk q.up ∈ Age.life :=
  (Age.mem_life _).mpr (ho.mono fun i hi =>
    ((Age.R.good i).up_lifespan _).mpr ⟨one_le_time hi _ _, time_lt_last ..⟩)

theorem first (ho : ¬q.Open) : Ev i, q.a i = 0 :=
  (holds_not.mpr ho).mono fun _ h => Nat.eq_zero_of_not_pos h

theorem firstClock (ho : ¬q.Open) : q.s ≤ 1 :=
  q.clock.le Represents.one ((q.first ho).mono fun i h => by rw [h]; exact epoch_le_one ..)

theorem on_stage [Guard.Rooms] [PhysicalCascade.Echo]
    [Guard.Keel] [Guard.Patch] [BufferedCylinder.Day]
    [Guard.Shoal] : q.y ∈ Guard.arena :=
  Shoal.contained q.life
    (lt_of_lt_of_le (by norm_num : (0 : 𝓡) < 0.01)
      ((Represents.ofScientific ..).le (Echo.q q.clock q.site q.safe)
        (q.valid.mono fun _ h => h.zone.1)))

theorem offset :
    VRep (fun i => q.x i - pole i (q.t i)) (q.y - Slot.center q.s) :=
  q.site.sub (Home.pole q.clock)

variable [FarApart]

-- Sharp neighborhood of the pole cleared on the strength
-- of a slightly larger raw one. Thus we can use both the
-- observation and cargo formulas when this isn't the first year.
theorem apart (ho : q.Open) : q.y ∈ clears q.s := by
  change Real.exp _ < _
  by_contra! h
  have c : ‖q.y - Slot.center q.s‖ < Real.exp (Ex.Rc - p.S 1177 - Ex.N) :=
    lt_of_le_of_lt h (by trop)
  obtain ⟨i, ⟨v, a⟩, n⟩ := ((q.valid.and ho).and (q.offset.eventually_lt c)).exists
  have d := v.zone.2 a
  rw [dist_eq_norm] at d
  rw [scalePower_sub] at n
  exact n.not_ge d

theorem clear_pole : Guard.Unoccluded q.s q.y := by
  by_cases h : q.Open
  · refine .inr (lt_trans ?_ (q.apart h))
    trop
  · exact .inl (q.firstClock h)

variable [Classic]

theorem parent_clear :
    Ev i, Clear i (q.dn i) ((nominal i (q.dn i)).space (q.x i)) := by
  filter_upwards [q.valid, Classic.good, eventually_funded] with i v _ _
  exact clear_aperture v.zone.1 (Eyelet.nominal_position ..)

/-! ### Nominations; assembly of the observations -/

wvariable Transfer.Lift

/-- Apertures nominated for this observation only. -/
def key : RepresentativeSequence Aperture := reprSeq (payload (Slot.phi q.s))

def wave : RepresentativeSequence Aperture := reprSeq (outgoing (Slot.warp (Slot.psi q.s)))

variable [HarmCol] [HarmEvalTheory] [HarmFrame]
wvariable Transfer.Echo

omit [FarApart] [Classic] [HarmEvalTheory] [HarmFrame] in
theorem blind (ho : ¬q.Open) : Guard.highSingular q.s = 0 := by
  have hp : Slot.psi q.s ≤ 0 := Slot.psi_le.mpr ((q.firstClock ho).trans_eq Slot.phi_zero.symm)
  rw [Guard.highSingular, Lift.singular _ (.inl q.life.2), Echo.negative _ hp]
  funext x; simp [Slot.singField]

omit [Classic] in
theorem incident :
    Observes q.s q.y (fun i => arriving i (q.a i)
      (nominal i (q.t i)) (q.wave i)) Guard.highSingular := by
  by_cases ho : q.Open
  · have op : IsOpen (clears q.s) := isOpen_lt continuous_const (by fun_prop)
    exact Observes.exact (singular_place ho q.clock (represents_reprSeq _))
      (op.mem_nhds (q.apart ho))
  · exact Observes.zero ((q.first ho).mono fun _ h => ite_eq_left h) (q.blind ho)

open Cage ChamberPackets
wvariable PhysicalCascade.Echo Guard.Shoal Guard.Shell
  Slots ReelClock.Fixed ReelClock.OK Outlook Fortified

omit [Commission] [Lift] [HarmCol] [HarmFrame] [Transfer.Echo] [Patch] [Shoal] in
theorem incoming :
    Observes q.s q.y (fun i => ray i (q.dn i) (q.key i))
      (Guard.inbound (Transfer.source + Guard.highRegular)) := by
  have vx : VRep (fun i => (nominal i (q.dn i)).space (q.x i))
      (Guard.outside (Slot.phi q.s) q.y) :=
    (Home.pole q.dnClock).add (q.site.smul inverse_represents)
  have g := refract q.dnClock vx (.of_forall fun _ => time_season ..) q.parent_clear
  rw [add_comm]
  refine Observes.across q.dnClock ((Observes.exact (S := univ) ?_ univ_mem).add g)
  exact regular_represents (represents_reprSeq (payload (Slot.phi q.s)))

omit [Patch] [Shoal] in
theorem observe :
    Observes q.s q.y (fun i => chart i (q.a i) (q.j i) (q.key i) (q.wave i)) Guard.cargo :=
  (q.incoming.add (refract q.clock q.site q.safe q.clear)).add q.incident

open ReturnCalibration Ports Repinning FrameRegistration.Score
wvariable Script Voucher HomeReady Repinning.Receipt Guard.Cargo

theorem result {u : RepresentativeSequence (R3 → R3)} {h : RepresentativeSequence R3}
    {k : AsymptoticVector3} (hh : VRep h k) (hk : ‖k‖ ≤ 1)
    (a : Ev i, Oriented i (q.a i) (q.j i) (q.x i) (u i)) :
    NearWind u q.x h q.s q.y k := by
  have d := Cargo.gap q.life q.on_stage (lit q.clock q.site q.safe q.clear) q.clear_pole
  refine q.observe.finish q.site hh hk d ?_
  have key := ticket q.dnClock FrameRegistration.Score.H payload (calibration q.dnAge).1
  have wave : Ev i, 0 < q.a i → ‖rawJ i (q.up i) - q.wave i‖ ≤ (big 298 i)⁻¹ :=
    holds_imp.mpr fun ho =>
      ticket q.upClock FrameRegistration.Score.J (outgoing ∘ Slot.warp) (calibration (q.upAge ho)).2
  filter_upwards [a, key, wave] with i ia key wave
  exact ia.close ⟨key, wave⟩

end Gaze

end

open Cage ChamberPackets ReturnCalibration Ports Repinning

public theorem ephemerisStep [HarmCol] [HarmFrame] [HarmEvalTheory] :
    WStep (FarApart Calendar Transfer.Lift Script Voucher HomeReady Repinning.Receipt
      Transfer.Echo Classic PhysicalCascade.Echo Guard.Shoal
        Guard.Shell Slots ReelClock.Fixed ReelClock.OK
      Outlook Fortified Guard.Cargo)
      (Propellant Ephemeris : Atmosphere) := by
  filter_upwards with p
  intros
  let fuel : Propellant := ⟨Oriented⟩
  refine ⟨fuel, ⟨fun a => a⟩, ⟨?_⟩⟩
  intro a j x h s y k u ht hx hh hk good
  exact Gaze.result ⟨a, j, x, s, y, ht, hx, good.mono fun _ b => b.vista⟩ hh hk good

end StableCascade.PhysicalCascade.Lens

end

end OAI.MathematicalPhysics.NavierStokes
