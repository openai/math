module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Weft
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Credentials
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Studio
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Cohort.Admission
import OAI.Analysis.PotentialTheory.BiotSavart.Ball
import OAI.Analysis.PotentialTheory.BiotSavart.RepresentativeComparison
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Diff
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac

/-!
# Calibrating averred outputs

Supply a dose; audit primal and column through matched slits.
Even on suffix, absolute viewing error and Lipschitz still qualify.
In particular we can read in the veil (GT).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Activation.Cohort

open Analysis.AsymptoticField Set Filter
open PhysicalCascade ReturnCalibration Main LayerGeneration StableCascade ChamberPackets Spacetime Cage
open scoped FastCol FastVector ContDiff

set_option autoImplicit false

open ProbeEstimates Coupon RankOneShear

/-!
## Handoff comparisons, from compact momentum

Compare actual vorticity with a compact model. This also compares velocities.
In the response, the raw model itself need not be close to the sharp model;
conclude velocity agreement by Leray matching on momentum instead.
-/

section
open NearlyInternal.Conv Metric Function

section

/-- Compare to a compact model. -/
structure Test (L : ℝ) (w m : R3 → R3) (ε : ℝ) : Prop where
  continuous : Continuous m
  support : support m ⊆ closedBall 0 (L / 10)
  close (x) : ‖periodize L m x - w x‖ ≤ ε

variable {L ε : ℝ} {w m g : R3 → R3}

lemma Test.cropped (h : Test L w m ε) (l : 0 < L) (k : Crop L w g) (x) :
    ‖m x - g x‖ ≤ ε := by
  have h0 := support_subset_closedBall_zero_iff.mp h.support
  have e := h.close x
  rcases le_or_gt ‖x‖ (L / 5) with hx | hx
  · rw [periodize_of_norm l h.support (by linarith only [hx, l])] at e
    rcases le_or_gt ‖x‖ (L / 10) with hh | hh
    · rwa [k.center x hh]
    · rw [h0 hh, zero_sub, norm_neg] at e ⊢
      exact (k.norm _).trans e
  · rw [h0 (by linarith only [hx, l]), support_subset_closedBall_zero_iff.mp k.support hx,
      sub_self, norm_zero]
    exact (norm_nonneg _).trans e

lemma Test.free [KernelTheory] (h : Test L w m ε) (l : 0 < L)
    (k : Crop L w g) (cg : Continuous g) (x) :
    ‖biotSavart 0 m x - biotSavart 0 g x‖ ≤ kernelCost newtonC * L * ε := by
  have cm := h.continuous
  rw [← Pi.sub_apply, ← biotSavart_sub cm cg (.inr
    ⟨.of_support_subset_isCompact (isCompact_closedBall ..) h.support,
     .of_support_subset_isCompact (isCompact_closedBall ..) k.support⟩), biotSavart_eq_conv]
  refine bsKernel_bound.ball_norm (cm.sub cg) ?_ l (h.cropped l k) x
  exact (support_sub ..).trans (union_subset
    (h.support.trans (closedBall_subset_closedBall (by linarith)))
    (k.support.trans (closedBall_subset_closedBall (by linarith))))

end

variable [Scale]

lemma perturb {X Y : RepresentativeSequence R3} {y : AsymptoticVector3} {r : ℝ} (hy : VRep Y y)
    (h : X - Y ≼ scalePower r) : ∃ x, VRep X x ∧ ‖x - y‖ ≤ Real.exp r := by
  have d : PolyGrowth (X - Y) := ⟨_, h⟩
  obtain ⟨x, hx⟩ := VRep.of_poly (sub_add_cancel X Y ▸ d.add hy.poly : PolyGrowth X)
  exact ⟨x, hx, (hx.sub hy).norm_le_exp_iff.mpr h⟩

lemma over {m : RepresentativeSequence (R3 → R3)} {M N : AsymptoticVector3 → AsymptoticVector3} {A}
    (h : Approx m M A) (k : Approx m N A) (x) : ‖M x - N x‖ ≤ A := by
  obtain ⟨X, hx⟩ := VRep.exists_rep x
  obtain ⟨a, ha, ea⟩ := h hx
  obtain ⟨b, hb, eb⟩ := k hx
  rw [ha.eq hb] at ea
  exact um_trans ((norm_sub_rev ..).le.trans ea) eb

lemma exact_approx {m : RepresentativeSequence (R3 → R3)} {M : AsymptoticVector3 → AsymptoticVector3} {A}
    (h : SpatialRepVec m M) (ha : 0 ≤ A) : Approx m M A :=
  fun hy => ⟨_, h trivial hy, by simpa⟩

lemma large_of_approx {m : RepresentativeSequence (R3 → R3)} {M : AsymptoticVector3 → AsymptoticVector3} {A}
    (h : Approx m M A) (s : PolySupport m) (c : Ev i, Continuous (m i)) :
    ∃ a, Ev i, ∀ y, ‖m i y‖ ≤ scalePower a i := by
  refine s.large c fun Y hY => ?_
  obtain ⟨_, hy⟩ := VRep.of_poly hY
  obtain ⟨_, k, _⟩ := h hy
  exact VRep.poly k

variable [p : Params]

lemma poly_clip {m : RepresentativeSequence (R3 → R3)}
    (h : Ev i, support (m i) ⊆ closedBall 0 (PhysicalCascade.cash 218 i / 10)) : PolySupport m :=
  ⟨p.S 218, h.mono fun _ k =>
    k.trans (closedBall_subset_closedBall (div_le_self (scalePower_pos ..).le (by norm_num)))⟩

abbrev feeTest (f : Grade) (w m : RepresentativeSequence (R3 → R3)) : Prop :=
  Ev i, Test (PhysicalCascade.cash 218 i) (w i) (m i) (f.reserve i)⁻¹

/-- After cropping, the difference is small even globally. Thus both the
compact source and free BS velocity approximate the sharp counterparts. -/
lemma against [HarmonicTransfer.FarApart] [KernelTheory] [NearlyInternal.ColKernelTheory]
    {f w W m} (h : Slice w W) (a : feeTest f w m) :
    Approx m W f.budget ∧ Approx (fun i => biotSavart 0 (m i)) (NearlyInternal.cBs W) f.budget := by
  obtain ⟨g, cg, crop, reel, free⟩ := h.compact
  constructor
  · intro Y y hy
    refine perturb (reel trivial hy) ?_
    have b := a.mono fun i e => e.cropped (scalePower_pos ..) (crop i) (Y i)
    cases f <;> growth [b]
  · intro Y y hy
    refine perturb (free trivial hy) ?_
    have b := (a.and cg).mono fun i e => e.1.free (scalePower_pos ..) (crop i) e.2 (Y i)
    cases f <;> growth [b]

open VX

section
wvariable Timed ReelClock.Fixed Portico Fortified HarmonicTransfer.FarApart

lemma primal [KernelTheory] [NearlyInternal.ColKernelTheory]
    {f : Grade} {w : Ride} {W T t} (a : Ev i, Shine f i (w i))
    (ht : Represents T t) (h : Ev i, T i ∈ R.rest i)
    (s : Slice (fun i => w i (T i)) W) :
    (∀ x, ‖W x - Basin.ω t x‖ ≤ f.budget) ∧
    (∀ x, ‖NearlyInternal.cBs W x - Basin.wind t x‖ ≤ f.budget) := by
  have fee : feeTest f (fun i => w i (T i)) (fun i => Castle.ω i (T i)) := by
    have size : Ev i, PhysicalCascade.cash 420 i ≤ PhysicalCascade.cash 218 i / 10 := by growth
    filter_upwards [size, a, h, Timed.length, Portico.good, Fortified.bill]
      with i size a h d g b
    refine ⟨(b.smooth _).continuous,
      (b.support _).trans (closedBall_subset_closedBall size), fun x => ?_⟩
    rw [norm_sub_rev, ← g.vorticity]
    rw [show PhysicalCascade.cash 218 i = _ from d.symm]
    exact a.close _ h x
  obtain ⟨o, v⟩ := against s fee
  have b : 0 ≤ f.budget := (Real.exp_pos _).le
  have play : Ev i, T i ∈ play i := h.mono fun i ht => (Timed.play i).subset ht
  exact ⟨over o (exact_approx (Fortified.vorticity ht play).repOn b),
    over v (exact_approx (Fortified.wind ht play).repOn b)⟩

end

section
wvariable Aim LayerGeneration.Premiere Scenery HarmonicTransfer.FarApart
variable {T : RepresentativeSequence ℝ} {t : 𝓡} {r : RepresentativeSequence Report} {f : Grade} {u : Ride}

/-- Undo the nudge against the cheap momentum model. -/
lemma registered {c : Code} (ht : Represents T t) (l : t ∈ lifetime) (h : Ev i, T i ∈ (daylight i).I)
    (a : submitted f u r) (e : Agreement Cloud.sky r (uncurry (ink c)) f.speck)
    (reg : Regular (ink c t)) :
    Approx (fun i => (r i).u (T i)) (ink c t) f.budget := by
  intro Y y hy
  obtain ⟨X, hx⟩ := holds_exists.mp ((a.and h).mono fun i g => (g.1.bij _ g.2).2 (Y i))
  have d : Ev i, ‖X i - Y i‖ ≤ voucherError (f.reserve i) := by
    filter_upwards [a, h, hx] with i a h hx
    rw [← hx, norm_sub_rev]
    exact a.nudge _ h _
  have z : ∃ x, VRep X x ∧ ‖x - y‖ ≤ error f.voucher :=
    perturb hy (by unfold voucherError at d; cases f <;> growth [d])
  obtain ⟨x, rX, xy⟩ := z
  obtain ⟨b, rb, bill⟩ := e ht h rX
  refine ⟨b, rb.congr (hx.mono fun _ k => by rw [k]), um_trans
    (bill.trans (by cases f <;> tfast)) ?_⟩
  refine (reg.lip_of_cjet isOpen_univ (fun _ _ => trivial)
    (by tfast) (fun z _ => Aim.jet c l z)).trans ?_
  cases f <;> pay [xy]

end

section
wvariable Timed Scenery Cloud HarmonicTransfer.FarApart
variable {T : RepresentativeSequence ℝ} {r : RepresentativeSequence Report} {f : Grade} {u : Ride}

lemma mount (a : submitted f u r) (h : Ev i, T i ∈ (daylight i).I) :
    feeTest f (fun i => u i (T i)) (fun i => curl ((r i).u (T i))) ∧
      PolySupport (fun i => (r i).u (T i)) := by
  have hs : Ev i, support ((r i).u (T i)) ⊆ closedBall 0 (PhysicalCascade.cash 218 i / 10) := by
    filter_upwards [a, h, Timed.length] with i a h d
    refine support_subset_closedBall_zero_iff.mpr fun x hx => a.support _ h _ ?_
    rw [show (daylight i).L = PhysicalCascade.cash 218 i from d]
    have : 0 < PhysicalCascade.cash 218 i := scalePower_pos ..
    linarith only [this, hx]
  refine ⟨?_, poly_clip hs⟩
  have fee : Ev i, voucherError (f.reserve i) ≤ (f.reserve i)⁻¹ := by
    cases f <;> unfold voucherError <;> growth
  filter_upwards [a, h, Timed.length, hs, fee] with i a h d s fee
  refine ⟨(contDiff_curl (a.smooth _ h) (k := 0) (by simp)).continuous,
    curl_op.support_subset isClosed_closedBall s, fun x => ?_⟩
  rw [norm_sub_rev, show PhysicalCascade.cash 218 i = (daylight i).L from d.symm]
  exact (a.error _ h x).trans fee

end

section
wvariable Aim Timed Scenery HarmonicTransfer.FarApart

/-- Compact raw impulses suffice; bound their curl polynomially using
comparison at source level, even though matching there is to a raw (not
necessarily representative) model. -/
lemma response [NearlyInternal.ColKernelTheory] [ImpulseTheory]
    {f c w u T t W}
    (q : Paid f c w u) (ht : Represents T t) (l : t ∈ lifetime) (h : Ev i, T i ∈ R.rest i)
    (s : Slice (fun i => u i (T i)) W) (x) :
    ‖NearlyInternal.cBs W x - RankOneShear.selfVel (dotted c) t x‖ ≤ f.budget := by
  obtain ⟨r, a, e⟩ := q.tangent
  have d : Ev i, T i ∈ (daylight i).I := by
    exact h.mono fun i ht => Timed.day i ▸ ht
  obtain ⟨fee, supp⟩ := mount a d
  obtain ⟨η, v⟩ := against s fee
  have reg : Regular (ink c t) :=
    (Aim.momentum c).comp ((RegularOn.const t).prod .id) (fun _ k => ⟨l, k⟩)
  have compact := (Aim.home c).compact l
  change ‖_ - NearlyInternal.cBs (ccurl univ (ink c t)) x‖ ≤ _
  rw [NearlyInternal.cBs_ccurl reg compact]
  refine over v (cLeray_match reg compact (registered ht l d a e reg) supp
    ((a.and d).mono fun _ i => (i.1.smooth _ i.2).of_le (by simp)) ?_) x
  exact large_of_approx η (poly_clip (fee.mono fun _ m => m.support))
    (fee.mono fun _ m => m.continuous)

end

section
wvariable Portico Fortified Aim Timed ReelClock.Fixed HarmonicTransfer.FarApart Downbeat.Ready

lemma compare [NearlyInternal.ColKernelTheory] [ImpulseTheory]
    {f c w u z} (q : Paid f c w u) (s : Screen w z.ω) (k : Screen u z.η) :
    Compare f c z := by
  have pv {t} (l : t ∈ lifetime) :
      (∀ x, ‖z.ω t x - Basin.ω t x‖ ≤ f.budget) ∧
      (∀ x, ‖RankOneShear.selfVel z.ω t x - Basin.wind t x‖ ≤ f.budget) := by
    obtain ⟨_, a⟩ := frame l
    exact primal q.primal a.rep a.inside (s.slice a.rep a.inside)
  refine ⟨fun _ l => (pv l).1, fun _ l => (pv l).2, fun _ l => ?_⟩
  obtain ⟨_, a⟩ := frame l
  exact response q a.rep l a.inside (k.slice a.rep a.inside)

end

end

/-! ## Calibrating the call -/

open Airspace Guard Slot Ports Marker
open Downbeat (mark)

section
wvariable Downbeat.Ready

abbrev lateTick (t : Tick) := Ev i, t.seq i ∈ R.rest i

lemma mem {t} (ht : t ∈ ticks) (h : lateTick t) :
    t.col ∈ lifetime :=
  Frame.time ⟨(tick_represents ht).1, h⟩

lemma lateTick_of_lt {t} (ht : t ∈ ticks) (h : mark < t.col) :
    lateTick t := by
  filter_upwards [(tick_represents ht).2, Downbeat.Ready.end_represents.lt (tick_represents ht).1 h] with i t l
  exact ⟨l.le, t.2.le⟩

end

section
wvariable Guard.Rooms Downbeat

lemma off {w u} (s : Screen w u) {t} (ht : t ∈ lifetime) {z}
    (hz : Rooms.d t z = 0) : u t z = 0 := by
  by_contra h
  have := (s.guard ht h).trans hz.le
  norm_num at this

wvariable Downbeat.Ready HarmonicTransfer.FarApart Dates
variable [KernelTheory] [NearlyInternal.ColKernelTheory]

lemma read {w u y} (s : Screen w u) (b : Depicts w y)
    {t} (ht : t ∈ ticks) (h : lateTick t) {x} (hx : Airspace.Clear t.col x) :
    screen y t x = RankOneShear.selfVel u t.col x := by
  obtain ⟨X, r⟩ := VRep.exists_rep x
  exact (b.signal ht r).eq (glimpse (Dates.day (mem ht h)) (s.slice (tick_represents ht).1 h)
    (fun _ => off s (mem ht h)) hx r)

wvariable Lane

lemma descent {w u y} (s : Screen w u) (b : Depicts w y) :
    ComesDown level y (RankOneShear.selfVel u) :=
  fun _ ht g _ hx => read s b ht (lateTick_of_lt ht (Dates.edge _ g)) (Lane.watch hx)

end

section
wvariable Hours Dates Lane HarmonicTransfer.FarApart

lemma lip {y u} (down : ComesDown level y (RankOneShear.selfVel u)) (roll : Rolls u) :
    FinalLip level y := by
  have hours₁ : Icc 1 Slot.last ⊆ lifetime :=
    Icc_subset_Icc_left (Dates.early.trans (Hours.launch_park.trans Hours.before)).le
  refine ⟨_, down, ?_⟩
  intro t s x y ht hs hx hy
  exact roll (hours₁ ht) (hours₁ hs) (near (Lane.watch hx)) (near (Lane.watch hy))

end

section
wvariable Marker Coupon Return.Baseline Guard.Rooms

structure Bill (f : Grade) (y : CapsuleExposure.Fax.X) (v : RankOneShear.Field3) : Prop where
  value : ∀ t ∈ ticks, ∀ x, Airspace.Clear t.col x → Close f y t v x
  late : Late dial level y v f.fee

lemma Bill.post [Lane] {f y v} (b : Bill f y v) :
    Post y v f.fee :=
  fun t ht x hx => b.value t ht x (Lane.watch hx)

wvariable Admission Aim Interiors HarmonicTransfer.FarApart
wvariable Hours Dates Downbeat.Ready Lane Portico Fortified Timed ReelClock.Fixed
variable [ImpulseTheory] [NearlyInternal.ColKernelTheory]

lemma audit {f x M m c} (r : Road f x) (a : Awake x.2 M)
    (d : Dose (Coins.bid c) m) :
    let y := Engine.run.out (M, env x.1)
    let v := Engine.run.push (M, env x.1) (m, envDot x.1 c)
    (Bill f y forecast ∧ FinalLip level y) ∧ Bill f v (estimate c) := by
  intro y v
  obtain ⟨early, w, u, z, paid, fw, fu, sw, su, sky, roll⟩ := Admission.expose r a d
  have p := compare paid sw su
  have shield : Shield lifetime z := by
    intro t ht y hy x hx
    have hz := ((Lane.watch hy).mobile (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hx.trans (by tfast))).2 (Dates.day ht)
    exact ⟨off sw ht hz, off su ht hz⟩
  obtain ⟨j, k⟩ := Interiors.illuminate r sky shield p
  have ys := descent sw fw
  have vu := descent su fu
  suffices pay : ∀ t ∈ ticks, ∀ x, Airspace.Clear t.col x →
      Close f y t forecast x ∧ Close f v t (estimate c) x from
    ⟨⟨⟨fun _ h _ hx => (pay _ h _ hx).1, _, ys, j⟩, lip ys roll⟩,
      ⟨fun _ h _ hx => (pay _ h _ hx).2, _, vu, k⟩⟩
  intro t ht x hx
  by_cases h : lateTick t
  · have mt := mem ht h
    have cost : f.budget ≤ f.fee := by cases f <;> tfast
    unfold Close y v
    rw [read sw fw ht h hx, read su fu ht h hx, Aim.value mt, Aim.dot c mt]
    exact ⟨(p.wind mt x).trans cost, (p.response mt x).trans cost⟩
  refine early t ht ?_ x hx
  filter_upwards [(tick_represents ht).2, holds_not.mpr h] with i ht l
  exact ⟨ht.1, le_of_not_ge fun k => l ⟨k, ht.2.le⟩⟩

end

section
open ExchangeMoments Tests
wvariable Downbeat.Ready Dates ProbeEstimates.Timed Lane Cuts.OK HarmonicTransfer.FarApart

open BeaconRegistration TwoRegionControl

lemma clear_veil {t : Tick} (m : t.Moderate) (h : t.col ∈ veil) {y : AsymptoticVector3}
    (hy : ‖y‖ = ‖innerRing‖) :
    t ∈ ticks ∧ t.col ∈ lifetime ∧ Airspace.Clear t.col y := by
  have r := m.represents
  have mk : ti.col = mark := by
    rw [Timed.entrance]
    exact (Hyper.projectsTo_mk.mpr Downbeat.Ready.end_represents).col
  have l : mark < t.col :=
    (mk ▸ moderate_ti.col_le moderate_tb (ti_lt_tv.trans tv_lt_tb).le).trans_lt h.1
  have e : t.col < tReset :=
    h.2.trans (sub_lt_self _ (half_pos (inv_pos.mpr (cpowN_pos _))))
  have k : t.col < Slot.last :=
    e.trans (lt_trans (by unfold tReset; norm_num) Slot.one_lt_last)
  have lastRep : Age.last.ProjectsTo Slot.last := by
    rw [Age.last_eq]
    exact Hyper.projectsTo_mk.mpr represents_physLast
  refine ⟨⟨((Hyper.projectsTo_ofScientific ..).lt r (Dates.low.trans l)).le,
    r.lt lastRep k⟩, ⟨l.le, k.le⟩, Lane.shell ?_ (by rw [hy]; tfast) (by rw [hy]; tfast)⟩
  exact e.le.trans (reset_lt_depart.trans
    (depart_lt_pack.trans (pack_lt_place.trans place_lt_back))).le

end

public theorem cohortStep [ImpulseTheory] [NearlyInternal.ColKernelTheory] :
    WStep (Admission Aim Interiors HarmonicTransfer.FarApart Hours Dates Downbeat.Ready Lane
      Portico Fortified Timed ReelClock.Fixed Taps Tests.Cuts.OK)
      (Cohort : ExchangeMoments.Near) := by
  filter_upwards
  intros
  -- Taps: use some available coupon and dose for the primal requests.
  have audited {f x M} (r : Road f x) (a : Awake x.2 M) :
      let y := Engine.run.out (M, env x.1)
      Bill f y forecast ∧ FinalLip level y :=
    let ⟨_, _, d⟩ := Taps.exists_dose
    (audit r a d).1
  have trip {x} (h : Ready x) : Road .trial x := ⟨h, by rintro ⟨_⟩⟩
  refine ⟨⟨Admission.ok, ?_, ?_, ?_⟩, ⟨?_⟩⟩
  · intro x M h a
    obtain ⟨b, k⟩ := audited (trip h) a
    exact ⟨b.post, k⟩
  · intro M h a
    have b := (audited (f := .ideal) ⟨h, fun _ => rfl⟩ a).1
    exact ⟨b.post, b.late⟩
  · intro x M m c h a d
    have b := (audit (trip h) a d).2
    exact ⟨b.post, b.late⟩
  · intro x M h a t m ht y hy
    obtain ⟨mem, life, clear⟩ := clear_veil m ht hy
    rw [← Aim.value life, norm_sub_rev]
    exact le_trans ((audited (trip h) a).1.value _ mem _ clear) (by tfast)

end StableCascade.Activation.Cohort

end

end OAI.MathematicalPhysics.NavierStokes
