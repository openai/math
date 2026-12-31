module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Models
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Coverage
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Cube
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Through

/-!
# One calibrated call

Given a trial, its installed wake and a corresponding column.
Read exposure and the ledger on one choice of films.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Activation.Cohort

open Analysis.AsymptoticField Set Filter
open PhysicalCascade ReturnCalibration Main LayerGeneration StableCascade ChamberPackets Spacetime
open Cage
open scoped FastCol FastVector ContDiff

set_option autoImplicit false

open Coupon ProbeEstimates VX Guard

@[expose] public section
wvariable Downbeat Poster Cloud LayerGeneration.Premiere Scenery Guard.Rooms

abbrev ticks := Ico (0.18 : Tick) Age.last

abbrev Ride := RepresentativeSequence R.Movie

/-- Observe a physical film. -/
abbrev Depicts (w : Ride) (y : CapsuleExposure.Fax.X) := Negative w (SmTime.trace y)

def Close (f : Grade) (w : CapsuleExposure.Fax.X) (t : Tick)
    (u : RankOneShear.Field3) (x : AsymptoticVector3) : Prop :=
  ‖screen w t x - u t.col x‖ ≤ f.fee

/-- Through handoff. -/
def Early (f : Grade) (c : Code) (y v : CapsuleExposure.Fax.X) : Prop :=
  ∀ t ∈ ticks, (Ev i, t.seq i ∈ R.page i) → ∀ x, Airspace.Clear t.col x →
    Close f y t forecast x ∧ Close f v t (estimate c) x

abbrev submitted (f : Grade) (u : Ride) (r : RepresentativeSequence Report) :=
  Ev i, Filed (bills i) (daylight i) (f.reserve i) (u i) (r i)

/-- After the handoff. -/
structure Paid (f : Grade) (c : Code) (w u : Ride) : Prop where
  primal : Ev i, Shine f i (w i)
  tangent : ∃ r, submitted f u r ∧
    Agreement Cloud.sky r (Function.uncurry (ink c)) f.speck

wvariable Coins Repinning.Base Script AmbientField.TrajectoryColumnBounds AmbientField.StageMaps Engine

/-- One call. -/
class Admission : Prop where
  ok {x M} : Ready x → Awake x.2 M → Engine.run.Ok (M, env x.1)
  expose {f x M m c} : Road f x → Awake x.2 M → Dose (Coins.bid c) m →
    let y := Engine.run.out (M, env x.1)
    let v := Engine.run.push (M, env x.1) (m, envDot x.1 c)
    Early f c y v ∧ ∃ w u z,
      Paid f c w u ∧ Depicts w y ∧ Depicts u v ∧
      Screen w z.ω ∧ Screen u z.η ∧
      Sky x c z ∧ Rolls z.ω

end

open AmbientField.TrajectoryColumnBounds

/-! ## Admission criteria -/

section
wvariable HarmonicTransfer.FarApart Binding Coins Screens Script

lemma Road.pass {f x M} (h : Road f x) (m : Awake x.2 M) :
    Pass f x.2 (M, env x.1) := by
  cases f with
  | ideal =>
    obtain rfl := h.2 rfl
    refine ⟨?_, m, Binding.clear⟩
    rw [show origin.2 = Coins.ideal from rfl, sub_self, norm_zero]
    exact (Real.exp_pos _).le
  | trial => exact ⟨h.1.z.trans (by tfast), m, Binding.climate h.1.pack⟩

wvariable SmallCoins Exposure

lemma tickles {x m c} (h : Stamp x) (hm : Dose (Coins.bid c) m) :
    Tickles (Coins.bid c) (m, envDot x c) ∧ Light (envDot x c).1.1 := by
  obtain ⟨d, hd, r⟩ := (Binding.turn c h).view
  have zero : (envDot x c).2 = 0 := by
    have j : Represents (fun i => (d i).2) (show 𝓡 × MCad 𝓡 from (envDot x c).2) := hd.snd
    exact (j.congr (r.mono fun _ hi => hi.1)).eq Represents.zero
  have high := le_trans (norm_snd_le (envDot x c).1)
    ((norm_fst_le (envDot x c)).trans (Binding.cost c h))
  have low := Binding.low c h
  refine ⟨⟨(SmallCoins.bid c).le, hm, ?_, ?_, high.trans (by tfast), ?_, ?_⟩, ?_⟩
  · rw [low]
    exact Tickles.zero.early
  · rw [low]
    exact Tickles.zero.graph
  · rw [zero]
    exact Tickles.zero.viscosity
  · rw [zero]
    exact Tickles.zero.rate
  · rw [low]
    intro t _
    rw [MCad.zero_apply, norm_zero]
    exact (Real.exp_pos _).le

end

section
wvariable Downbeat Screens

lemma shows {w : AmbientField.Print} {a b} (x : Wake.X) (h : AmbientField.Holds w a b) :
    ∃ X, Represents X (x, a) ∧ Shows X w b := by
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨e, he, view⟩ := h.view
  exact ⟨_, hx.prod he, view.mono fun _ i => ⟨i.1, i.2.2⟩⟩

end

/-! ## Screen -/

public section
open Airspace

section
variable [Scale] [p : Params]

lemma Depicts.signal {w y} (h : Depicts w y) {t} (ht : t ∈ ticks) {X x} (hx : VRep X x) :
    VRep (fun i => peek i (w i (t.seq i)) (X i)) (screen y t x) := by
  have q := h.projects (t := t.seq) (by rw [Hyper.mk_seq]; exact ht) hx
  rw [Hyper.mk_seq] at q
  exact q

wvariable HarmonicTransfer.FarApart Guard.Rooms

lemma near {t x} (h : Clear t x) : ‖x‖ ≤ reach :=
  h.center.1.le.trans (by tfast)

lemma glimpse [NearlyInternal.ColKernelTheory] [KernelTheory]
    {t w W} (ht : t ∈ Guard.dSpan) (s : Slice w W)
    (off : ∀ z, Rooms.d t z = 0 → W z = 0) {x} (h : Clear t x)
    {X} (hx : VRep X x) :
    VRep (fun i => peek i (w i) (X i)) (NearlyInternal.cBs W x) :=
  Slicing.peek s hx (near h) fun z hz =>
    off z ((h.mobile (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.trans (by tfast))).2 ht)

end

lemma tick_represents [Scale] {t} (ht : t ∈ ticks) :
    Represents t.seq t.col ∧ Ev i, t.seq i ∈ R.window i := by
  have h : t ∈ Age.life := ⟨le_trans (by norm_num) ht.1, ht.2⟩
  exact ⟨(Age.slow_of_life h).moderate.represents, active_mem.mp (by rw [Hyper.mk_seq]; exact ht)⟩

end

/-!
## Calibration through layer handoff

Measurements up to the sharp launch time and later are part
of one call. Up through raw launch, bound the emissions
directly. Then (through handoff) compare with the deep Euler
emissions. Both comparisons use moments. On the launch ramp,
charge this deep Euler emission itself (also via moments).
-/

section
wvariable HarmonicTransfer.FarApart

/-- Quoting a reserved raw price. -/
lemma quote {Y : RepresentativeSequence R3} {y} (hy : VRep Y y) {f : Grade}
    (h : Ev i, ‖Y i‖ ≤ (f.reserve i)⁻¹) :
    ‖y‖ ≤ f.fee := by
  have g : ‖y‖ ≤ error f.voucher :=
    hy.norm_le_exp_iff.mpr (Growth.of_le_scalePower (by rw [mul_neg, scalePower_neg]; exact h))
  exact g.trans (by cases f <;> tfast)

lemma ramp_cost {f : Grade} {u v : AsymptoticVector3} {χ r : 𝓡}
    (one : ‖χ‖ ≤ 1) (onset : χ = 1 ∨ (error 940)⁻¹ ≤ ‖r‖)
    (near : ‖u - v‖ ≤ f.fee)
    (depth : ‖r • v‖ ≤ tier 360) :
    ‖u - χ • v‖ ≤ f.fee := by
  rcases onset with rfl | hr
  · simpa using near
  rw [norm_smul] at depth
  have cheap : ‖v‖ ≤ f.fee :=
    le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans
        (((mul_comm _ _).trans_le depth).trans (by cases f <;> tfast)))
      (inv_pos.mpr (Real.exp_pos _))
  refine um_trans near (um_sub cheap ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) one).trans cheap

end

section
wvariable HarmonicTransfer.FarApart Dates Hours Security Timed View.Booked
variable [KernelTheory] [NearlyInternal.ColKernelTheory]

open LayerGeneration.Premiere (program)
open LayerGeneration.View (S)

/-- Shared wake comparison. Cold branch raw through actual launch;
warm branch with quotient-time ramp on. -/
lemma close {f : Grade} {w e : Ride} {y} (hy : Depicts w y)
    (cap : Ev i, Capture i f (w i) (e i))
    {u v : RankOneShear.Field3} (g : Indication u v)
      (mimic : Entry.Mimics program u e)
    {t} (ht : t ∈ ticks) (page : Ev i, t.seq i ∈ R.page i)
    {x} (hx : Airspace.Clear t.col x) :
    Close f y t v x := by
  obtain ⟨X, hX⟩ := VRep.exists_rep x
  have hY := hy.signal ht hX
  have r := (tick_represents ht).1
  have plans := View.Booked.seats.clear
  rw [Close]
  have depth : Ev i, (program i).g ≤ t.seq i →
    1 ≤ (program i).R (t.seq i) := by
    filter_upwards [page, plans] with i t p l
    exact p.ok.depth.one _ ⟨l, t.2.trans (Timed.finish i).ge⟩
  have cheap : Ev i, (program i).g ≤ t.seq i →
      (f.reserve i)⁻¹ * ((program i).R (t.seq i)) ^
        (-1.3 : ℝ) ≤ (f.reserve i)⁻¹ :=
    depth.mono fun _ h l => mul_le_of_le_one_right (inv_nonneg.mpr (scalePower_pos ..).le)
      (Real.rpow_le_one_of_one_le_of_nonpos (h l) (by norm_num))
  by_cases early : Ev i, t.seq i ≤ (program i).s
  · rw [g.cold (r.le View.Booked.seats.s early), Pi.zero_apply, sub_zero]
    apply quote hY
    filter_upwards [page, early, cap, prep_le, cheap] with i p e h l k
    rcases le_total (t.seq i) (program i).g with m | m
    · exact ((h.early _ ⟨p.1, m⟩).bound _).trans (l _)
    exact ((h.graph _ ⟨m, e⟩).bound _).trans (k m)

  have deep : Ev i, t.seq i ∈ (program i).deep := by
    filter_upwards [holds_not.mpr early, page] with i h t
    exact ⟨(lt_of_not_ge h).le, t.2.trans (Timed.finish i).ge⟩
  have later : Ev i, (program i).g ≤ t.seq i :=
    (plans.and deep).mono fun _ h => h.1.ok.timeline.2.1.trans h.2.1
  have time : t.col ∈ View.S.I :=
    ⟨View.Booked.seats.s.le r (deep.mono fun _ => And.left),
    r.le View.Booked.seats.f (deep.mono fun _ => And.right)⟩
  have park := time.2.trans ((Dates.handoff ▸ Dates.early).trans Hours.launch_park).le
  have d : t.col ∈ Guard.dSpan :=
    ⟨le_trans (by unfold Guard.dStart; norm_num : dStart ≤ 0.18)
        ((Hyper.projectsTo_ofScientific ..).le r ht.1),
      park.trans Hours.park_last.le⟩

  -- Mimic the deep Euler emissions at t. Support, hence agreement on probes.
  have slice : Slice (fun i => e i (t.seq i)) (u t.col) := by
    refine ⟨(cap.and deep).mono (fun _ h => h.1.cont _ h.2), ?_, ?_⟩
    · intro Y y hy loc
      refine mimic ⟨r, deep⟩ hy ?_
      filter_upwards [loc, Timed.length] with i l hi
      rw [hi]
      apply LayerGeneration.mem_cube_of_norm
      rw [sub_zero, div_eq_inv_mul]
      exact l.trans (mul_le_mul_of_nonneg_right (by norm_num) (scalePower_pos ..).le)
    · intro y h
      exact (le_of_not_gt fun l => h (g.support time l)).trans (by tfast)
  have off z (hz : Rooms.d t.col z = 0) : u t.col z = 0 := by
    refine g.support time (lt_of_not_ge fun h => ?_)
    have j : (0.9999 : 𝓡) ≤ 0 :=
      (Secure.inside (.inl ⟨park, h⟩) d).2.trans hz.le
    norm_num at j
  have hZ := glimpse d slice off hx hX
  -- Charge ramp on top of the replay comparison.
  obtain ⟨χ, one, onset, eq⟩ := g.warm time
  rw [eq, Pi.smul_apply]
  refine ramp_cost one onset ?_ ?_
  · apply quote (hY.sub hZ)
    filter_upwards [cap, cheap, deep, later] with i h k d l
    exact ((h.deep _ d).bound _).trans (k l)
  · refine (hZ.smul (View.Booked.seats.depth ⟨r, deep⟩)).norm_le_exp_iff.mpr
      (Growth.of_le_scalePower ?_)
    filter_upwards [cap, deep, later, depth] with i h d l r
    have pos := zero_lt_one.trans_le (r l)
    rw [norm_smul, Real.norm_of_nonneg pos.le]
    refine (mul_le_mul_of_nonneg_left ((h.replay _ d).bound _) pos.le).trans ?_
    rw [mul_left_comm, mul_comm
      ((program i).R _), ← Real.rpow_add_one pos.ne']
    exact mul_le_of_le_one_right (scalePower_pos ..).le
      (Real.rpow_le_one_of_one_le_of_nonpos (r l) (by norm_num))

end

/-! ## After handoff

The `panel` variation qualifies: it has even the required
raw precision (vs actual column atmosphere).
-/

section
variable [Scale] [p : Params]
wvariable HarmonicTransfer.FarApart Prices Downbeat.Ready Screens

open Downbeat (stop)

lemma draft {d c} (h : Shows d (turn c) 0) (f : Grade) :
    Ev i, Draft f i (d i).2.1.2 ((panel c).per i) := by
  have length := Slot.represents_physLast.eventually_lt
    (show ‖Slot.last‖ < Real.exp (p.B 23) by
    rw [Slot.norm_last]
    tfast)
  filter_upwards [h, (Prices.sleeve c).roll, (Prices.saving c).roll,
    Downbeat.Ready.times, length] with i h hr save time len
  have span : R.rest i ⊆ wakes i :=
    Icc_subset_Icc ((by norm_num : (0.13 : ℝ) ≤ _).trans time.1) le_rfl
  refine ⟨CxPer.cxRPer ⟨cxOn_of_contDiff hr.smooth, fun t _ => hr.per t⟩
    (scalePower_pos ..) isCompact_Icc, fun t ht x =>
    ((hr.price 0 (span ht)).everywhere x).norm_le.trans (scalePower_mono (by tfast) _), ?_⟩
  intro t ht
  let δ := (turn c - panel c).per i
  have eq (x) : (∫ s in stop i..t, (d i).2.1.2 s x - (panel c).per i s x) =
      ∫ s in stop i..t, δ s x := by
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [uIoo_of_le ht.1]
    intro s hs
    exact congrArg (· - _) (congrFun (h.2 s ⟨hs.1.le, hs.2.trans_le ht.2⟩) x)
  rw [funext eq]
  have n : 1 ≤ big 23 i := one_le_scalePower (by tfast) _
  apply JetBoundOn.sup_le _ univ_nonempty
  intro x _
  have j : JetBoundAt 1 2 (big 23 i)⁻¹ (fun y => ∫ s in stop i..t, δ s y) x
      (|t - stop i| * scalePower (-p.B 1002) i) := by
    refine jetAt_interval (fun _ _ => save.smooth.contDiffAt.of_le (nat_le_infty _)) ?_
    rw [uIcc_of_le ht.1]
    exact fun s hs => (save.price _ (span ⟨hs.1, hs.2.trans ht.2⟩)).everywhere _
  have j := j.scale n
  rw [mul_inv_cancel₀ (zero_lt_one.trans_le n).ne', pow_one] at j
  refine ⟨j.smooth, ?_⟩
  have s := j.le
  rw [jetNorm_one] at s ⊢
  have l : |t - stop i| ≤ big 23 i := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (sub_le_self _ (le_trans (by norm_num) time.1)).trans
      (ht.2.trans ((le_abs_self _).trans len.le))
  refine s.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right l (scalePower_pos ..).le) (scalePower_pos ..).le).trans ?_)
  have q : scalePower (p.B 23 + (p.B 23 + -p.B 1002)) i ≤
      scalePower (-(Expo.visc * p.S f.voucher * (1000 : ℕ))) i :=
    scalePower_mono (by cases f <;> tfast) i
  rw [scalePower_add, scalePower_add, scalePower_neg (Expo.visc * _ * _), scalePower_mul_natCast] at q
  exact q

end

/-! ## The call -/

public theorem admissionStep [KernelTheory] [NearlyInternal.ColKernelTheory] :
    WStep (Exposure Chronicle Passport HarmonicTransfer.FarApart Downbeat.Ready Reserved
      Prices Binding FinalInsertion.Gallery.Flame SmallCoins Timed
      Backstage ScreenLaw Aim Dates Cache.Pins
        View.Booked Security Hours)
      (: Admission) := by
  filter_upwards
  intros
  constructor
  · intro x M h awake
    have r : Road .trial x := ⟨h, by rintro ⟨_⟩⟩
    exact (r.pass awake).ok
  intro f x M m c h awake dose
  obtain ⟨X, hx, a⟩ := shows M (Binding.book h.1.pack)
  obtain ⟨D, hd, b⟩ := shows m (Binding.turn c h.1.pack)
  obtain ⟨t, l⟩ := tickles h.1.pack dose
  obtain ⟨w, u, e, fw, fu, _, _, _, book⟩ :=
    official (h.pass awake) t hx hd (eqOn_refl _ _) (eqOn_refl _ _)

  obtain ⟨k, ticket⟩ := Reserved.ticket c
  constructor
  · -- Preparation layer: compare on probes right away.
    obtain ⟨E, lamp, v⟩ := e.warm
    have both : Ev i, Capture i f (w i) (E i).ω ∧ Capture i f (u i) (E i).tangent := by
      filter_upwards [capture, Timed.length, lamp, fw.smooth, fu.smooth] with i c len h hw hu
      exact c len h hw hu
    obtain ⟨v₁, v₂⟩ := holds_and.mp both
    intro t ht page x hx
    refine ⟨close fw v₁ Aim.start ?_ ht page hx, close fu v₂ (Aim.dawn c) ?_ ht page hx⟩
    · exact FinalInsertion.Gallery.Flame.same ▸ v.primal
    unfold dotted ink
    simpa only [Pi.one_apply, one_smul] using
      (v.flash _ l ticket.column.lights ticket.column.engraved).curl

  -- Later: sharp vorticities. And bookings for the real comparison.
  obtain ⟨«ω», η, sw, su, rolls, evol⟩ :=
    ScreenLaw.view book (Prices.arm h.1.pack) (Prices.tangent c) a b
  refine ⟨_, _, ⟨_, «ω», _, η⟩, ⟨e.late, ?_⟩, fw, fu, sw, su, ⟨rfl, rfl, evol⟩, rolls⟩
  obtain ⟨r, mass, filed, found, agree⟩ :=
    e.scan (.known k _) ⟨l, _, ticket.column⟩ ticket.column.valid (draft b f) (by
      intro T t Y ht x hx y hy
      have g := Backstage.hide t (Backstage.within ht).2 x hx
      have j := (Prices.sleeve c).follows ht.1 hy (g.norm.trans_lt (by tfast))
      exact ⟨fun _ => j, fun _ => j⟩)
  have eq : mass = Cargo.mass _ _ _ _ := found.price
  subst mass
  refine ⟨r, filed, ?_⟩
  intro T t Y y hT ht hy
  have eq := ticket.through (Backstage.mem hT (ht.mono fun i h => (Timed.day i).symm ▸ h)) y
  simpa only [Function.uncurry, ink, eq] using agree hT ht hy

end StableCascade.Activation.Cohort

end

end OAI.MathematicalPhysics.NavierStokes
