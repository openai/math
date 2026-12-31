module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Coverage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.WeightDepth
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Realizes
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Display
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Manifest
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.VectorCalculus.Volume
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Late quote for a covered call

Pricing the emission forecast accurately through the whole cleared
window. Work on velocity slices: compare first on raw representatives,
then the sharp comparison verifies also that deletion around each
clear site loses nothing from this forecast. Use the given engraving
with climates metered for a selected invitation.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ProbeEstimates

open Set Filter Topology
open scoped FastVector ContDiff

open Analysis.AsymptoticField
open scoped FastCol

/-! ## Emission through a nudged momentum

Setup for a velocity slice. Suppose we can price a smooth compact
momentum: it recovers our vorticity (through periodized curl)
to high accuracy. But in comparing momentum with model momentum we
may only be able to do this **at nudged positions**, without
derivative prices of the precision that comparison requires. So,
use only momentum values when changing variables to make the
comparison under a test.
-/

section

open PhysicalCascade CavityDisplay _root_.MeasureTheory Metric

variable [Scale] [p : Params]

abbrev tiny (i) := (big 930 i)⁻¹
abbrev small (i) := (big 929 i)⁻¹

structure Nudge (i : ℕ) (u Z : VF) : Prop where
  smooth : ContDiff ℝ 1 u
  map : ContDiff ℝ 1 Z
  bij : Function.Bijective Z
  price (y) : ‖u y‖ ≤ big 919 i
  shift (y) : ‖Z y - y‖ ≤ tiny i
  linear (y) : ‖fderiv ℝ Z y - 1‖ ≤ tiny i

variable {i : ℕ} {x : R3} {Z u v : VF} {j : Fin 3} {φ : VF}

theorem Nudge.seen [Separated p] [Funded i] (h : Nudge i u Z) :
    reachBall i x ⊆ Z '' closedBall x (reachL i) := by
  intro y hy
  obtain ⟨w, rfl⟩ := h.bij.2 y
  refine ⟨w, mem_closedBall.mpr ?_, rfl⟩
  refine (dist_triangle w (Z w) x).trans ?_
  rw [dist_comm w, dist_eq_norm]
  have hL : tiny i ≤ reachL i / 2 := by bank
  exact (add_le_add ((h.shift w).trans hL) (mem_closedBall.mp hy)).trans
    (by linarith only [reach_pos i])

def DetCost (i : ℕ) : Prop :=
  ∀ A : R3 →L[ℝ] R3, ‖A - 1‖ ≤ tiny i → abs (|A.det| - 1) ≤ small i

theorem det_cost [HarmonicTransfer.FarApart] : Ev i, DetCost i := by
  obtain ⟨K, h⟩ := contDiff_det.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (1 : R3 →L[ℝ] R3) 1) (isCompact_closedBall ..)
  have price : Ev i, (K : ℝ) * tiny i ≤ small i := by growth
  have low : Ev i, tiny i ≤ 1 := by growth
  internal i
  intro A ha
  have hx : A ∈ closedBall (1 : R3 →L[ℝ] R3) 1 := by
    rw [mem_closedBall, dist_eq_norm]
    exact ha.trans low
  rw [← abs_one, ← mat_det_one (n := 3)]
  refine (abs_abs_sub_abs_le_abs_sub ..).trans <|
    (h.norm_sub_le hx (mem_closedBall_self zero_le_one)).trans ?_
  exact (mul_le_mul_of_nonneg_left ha K.coe_nonneg).trans price

abbrev cost (i) := (big 928 i)⁻¹

section
attribute [local trop_rule] norm_dot_le

variable [Separated p] [Funded i]

theorem Nudge.costed (h : Nudge i u Z) (hd : DetCost i)
    (hm : Minted i x j φ) {y} (hv : ‖u (Z y) - v y‖ ≤ tiny i) :
    ‖|(fderiv ℝ Z y).det| • dot (φ (Z y)) (u (Z y)) - dot (φ y) (v y)‖ ≤ cost i := by
  let b := |(fderiv ℝ Z y).det|
  let a := dot (φ (Z y)) (u (Z y))
  let c := dot (φ y) (u (Z y))
  change ‖b * a - _‖ ≤ _
  rw [show b * a = (b - 1) * a + (a - c) + c from by ring, add_sub_assoc]
  unfold a c
  rw [← dot_sub_left, ← dot_sub_right]
  have hZ := hm.jet.norm_sub_le_unit le_rfl convex_univ (mem_univ (Z y)) (mem_univ y)
  have hb : |b - 1| ≤ small i := hd _ (h.linear y)
  bank [hb, (hm.jet (Z y) trivial).norm_le, (hm.jet y trivial).norm_le,
    h.price (Z y), hv, hZ, h.shift y]

theorem Nudge.test (h : Nudge i u Z) (hd : DetCost i)
    (hm : Minted i x j φ) (hv : ContDiff ℝ 1 v)
    (he : ∀ y ∈ closedBall x (reachL i), ‖u (Z y) - v y‖ ≤ tiny i) :
    |peek i (curl u) x j - peek i (curl v) x j| ≤ cost i * (reachL i ^ 3 * 6) := by
  have sub : reachBall i x ⊆ closedBall x (reachL i) :=
    closedBall_subset_closedBall (by linarith only [reach_pos i])
  have hc := hm.jet.contDiff.continuous
  have dg : Continuous fun y => (fderiv ℝ Z y).det :=
    (contDiff_det (k := 1)).continuous.comp (h.map.continuous_fderiv one_ne_zero)
  rw [hm.on h.smooth h.seen, hm.on hv sub,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
      (fun y _ => (h.map.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
      h.bij.1.injOn, ← integral_sub]
  · exact norm_integral_closedBall_le (reach_pos i).le fun y hy => h.costed hd hm (he y hy)
  · simp_rw [dot_eq_inner]
    exact (dg.abs.smul
      ((hc.inner h.smooth.continuous).comp h.map.continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBall ..)
  · simp_rw [dot_eq_inner]
    exact (hc.inner hv.continuous).continuousOn.integrableOn_compact (isCompact_closedBall ..)

end

lemma nudge_price [KernelTheory] [HarmonicTransfer.FarApart] :
    Ev i, ∀ {u Z}, Nudge i u Z → ∀ {v}, ContDiff ℝ 1 v →
      ∀ {x}, (∀ y ∈ closedBall x (reachL i), ‖u (Z y) - v y‖ ≤ tiny i) →
        ‖peek i (curl u) x - peek i (curl v) x‖ ≤ (big 927 i)⁻¹ := by
  have save : Ev i, 3 * (cost i * (reachL i ^ 3 * 6)) ≤ (big 927 i)⁻¹ := by growth
  filter_upwards [save, minted, det_cost, eventually_funded] with i hs m d _ u Z h v hv x he
  refine le_trans (norm_le_three_mul _ fun j => ?_) hs
  obtain ⟨φ, hm⟩ := m x j
  exact h.test d hm hv he

end

/-! ## Registration

On a single slice a raw momentum can pay for a sharp comparison
if it matches a sharp model through values at nudged positions. -/

section

open PhysicalCascade CavityDisplay Metric

variable [Scale] [p : Params]

structure Fitted (i : ℕ) (w u Z : VF) : Prop extends Nudge i u Z where
  support : ∀ y, reachL i / 50 < ‖y‖ → u y = 0
  continuous : Continuous w
  error (y) : ‖w y - periodize (reachL i) (curl u) y‖ ≤ tiny i

structure Registered (w : RepresentativeSequence VF)
    (m : AsymptoticVector3 → AsymptoticVector3) (u Z : RepresentativeSequence VF) : Prop where
  fit : Ev i, Fitted i (w i) (u i) (Z i)
  reg : Regular m
  support : Function.support m ⊆ closedBall 0 reach
  read {Y y} : VRep Y y → VNear (fun i => u i (Z i (Y i))) (m y) (Real.exp (-p.B 931))

namespace Fitted

variable {i : ℕ} {w u Z : VF}

lemma velocity [KernelTheory] (h : Fitted i w u Z) (hv : Vantage i) {x} (hx : looks i x) :
    ‖peek i w x - peek i (curl u) x‖ ≤ big 355 i * tiny i := by
  have hs := curl_op.support_subset isClosed_closedBall
    (support_subset_closedBall_zero_iff.mpr (fun {y} => h.support y))
  refine (hv.gap (usable i) h.continuous h.smooth ?_).norm_le
  intro y hy
  rw [← periodize_of_norm (reach_pos i) hs
    ((footprint hx hy).trans_lt (by linarith [reach_pos i]))]
  exact h.error y

end Fitted

namespace Registered

variable {w u Z : RepresentativeSequence VF} {m : AsymptoticVector3 → AsymptoticVector3}

lemma compact (h : Registered w m u Z) : BoundedSupport m :=
  ⟨reach, support_subset_closedBall_zero_iff.mp h.support⟩

lemma emitted [NearlyInternal.ColKernelTheory]
    (h : Registered w m u Z) : Regular (NearlyInternal.cLeray m) :=
  NearlyInternal.cLeray_op.reg h.reg h.compact

lemma projected [NearlyInternal.ColKernelTheory] [KernelTheory]
    [HarmonicTransfer.FarApart] (h : Registered w m u Z)
    {v} (hv : SMRep v (fun x : CEu 3 => CEu.ofVc (m x.toVc))) (cv : ∀ i, ContDiff ℝ 1 (v i))
    {X x} (hx : VRep X x) (hl : ‖x‖ ≤ reach) (hc : ∀ y, ‖y - x‖ ≤ hole → m y = 0) :
    VRep (fun i => peek i (curl (v i)) (X i)) (NearlyInternal.cLeray m x) := by
  have supp : Function.support (ccurl univ m) ⊆ tsupport m :=
    (subset_tsupport _).trans (tsupport_ccurl_subset ..)
  have : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist
  have hc' : tsupport m ⊆ (closedBall x hole)ᶜ := by
    refine closure_minimal (fun y hy hxy => hy (hc y ?_))
      (IsUltrametricDist.isOpen_closedBall x (Real.exp_pos _).ne').isClosed_compl
    rwa [← dist_eq_norm]
  rw [← NearlyInternal.cBs_ccurl h.reg h.compact]
  refine Slicing.peek ?_ hx hl ?_
  · constructor
    · exact holds_of_all fun i => (contDiff_curl (cv i) (k := 0) (by simp)).continuous
    · exact fun Y y hy _ =>
        (hv.curl isOpen_univ).repOn (mem_univ (CEu.ofVc y)) hy
    · exact fun _ hy => mem_closedBall_zero_iff.mp
        (closure_minimal h.support isClosed_closedBall (supp hy))
  · intro y hy
    rw [← dist_eq_norm] at hy
    exact not_ne_iff.mp fun bad => hc' (supp bad) hy

variable [HarmonicTransfer.FarApart]

lemma aligned (h : Registered w m u Z) {v} (hv : SMRep v (fun x : CEu 3 => CEu.ofVc (m x.toVc)))
    {X x} (hx : VRep X x) :
    Ev i, ∀ y ∈ closedBall (X i) (reachL i),
      ‖u i (Z i y) - v i y‖ ≤ tiny i := by
  simp only [holds_all, holds_imp]
  intro Y hy
  have hxy : Ev i, ‖Y i‖ ≤ ‖X i‖ + reachL i := by
    internal i
    rw [mem_closedBall, dist_eq_norm] at hy
    exact (norm_le_insert' ..).trans (add_le_add_right hy _)
  obtain ⟨y, cy⟩ := VRep.of_poly (show PolyGrowth Y by growth [hx.poly, hxy])
  have val : VRep (fun i => v i (Y i)) (m y) := hv.repOn (mem_univ (CEu.ofVc y)) cy
  growth [(VNear.exp_iff val).mp (h.read cy)]

lemma accuracy [KernelTheory] [NearlyInternal.ColKernelTheory]
    (h : Registered w m u Z)
    {X x} (hx : VRep X x) (hl : ‖x‖ ≤ reach) (hc : ∀ y, ‖y - x‖ ≤ hole → m y = 0)
    {v} (hv : VRep (fun i => peek i (w i) (X i)) v) :
    ‖v - NearlyInternal.cLeray m x‖ ≤ Real.exp (-p.B 926) := by
  obtain ⟨g, hg, sm⟩ := RegOn.exists_sMRep (CEu.ofVc_smooth.regOn.after
    (h.reg.after CEu.toVc_smooth.regOn))
  have cg i : ContDiff ℝ 1 (g i) := (sm i).of_le (by decide)
  apply (hv.sub (h.projected hg cg hx hl hc)).norm_le_exp_iff.mpr
  have raw : Ev i, ‖peek i (w i) (X i) - peek i (curl (g i)) (X i)‖ ≤
      big 355 i * (big 930 i)⁻¹ + (big 927 i)⁻¹ := by
    filter_upwards [h.fit, vantage, reach_loc hx hl, h.aligned hg hx, nudge_price]
      with i hi van loc near price
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (hi.velocity van loc) (price hi.toNudge (cg i) near))
  growth [raw]

end Registered

end

open Activation PortObservation Tests
open FrameRegistration (stepFee Tm)
open LayerGeneration PressureFeedback ChamberPackets VX Theater

/-! ## Locations -/

section
open Cage

public theorem timed :
    WStep (Cuts.Layer Main.Downbeat.Prepares Venue.Ap) (: Timed) := by
  filter_upwards with p
  intros
  refine ⟨Main.Downbeat.Prepares.stop_eq, ?_, ?_⟩
  · rw [Main.Downbeat.Prepares.stop_eq]
    exact Cuts.Layer.i
  · filter_upwards [Main.Downbeat.Prepares.length, Venue.Ap.length] with i h k
    exact h.trans k

public theorem backstage :
    WStep (ReelClock.OK ReelClock.Fixed Scenery.Timed Timed Slots Inventory.Backs
      Inventory.OK Cargo.Houselit Display Security Cabinet HarmonicTransfer.FarApart)
        (: Backstage) := by
  filter_upwards with p
  intros
  constructor
  · intro t ht x hx
    have hr := Inventory.Backs.span_eq ▸ ht
    have hd := Slots.span_d hr
    have hw := Cargo.Houselit.house.inner hx
    have hi := Inventory.OK.ready.patch.on
      ((Inventory.Backs.marked.work hw).trans (by norm_num))
    have hs : Secure t (placed t x) := by
      change Secure t (scene.actual.Y (t, x, scene.g.phase x + 0))
      rw [(Inventory.Backs.actual_phase hr hw 0).1]
      exact Display.place hr hi
    obtain ⟨hz, hz'⟩ := Security.close hd hs (x := placed t x)
      (by rw [sub_self, norm_zero]; trop [])
    refine ⟨hz, Cabinet.clear hd ((by norm_num : (0 : 𝓡) < 0.9999).trans_le hz'), ?_⟩
    intro z hm
    by_contra! herr
    have hsmall := (Security.close hd hs (x := z)
      (by rw [norm_sub_rev]; trop [herr])).2
    rw [hm.2 hd] at hsmall
    norm_num at hsmall
  · intro i
    rw [Staff.period, Scenery.Timed.a, Scenery.Timed.b, Timed.play]
  · intro T t rep hT
    rw [Inventory.Backs.span_eq]
    exact (Backstage.At.of_interval rep (hT.mono fun i hi => Timed.play i ▸ hi)).mem

open StableCascade Guard

public theorem viewport :
    WStep (Guard.Shoal Cabinet PortObservation.Reads HarmonicTransfer.FarApart) (: Viewport) := by
  filter_upwards with p
  intros
  constructor
  · intro t _ x hx
    change ‖x‖ = ‖rq‖ at hx
    refine ⟨by rw [hx]; trop [], fun ht => le_antisymm ?_ (Shoal.main.range ht x).1⟩
    by_contra! hd
    exact (Shoal.main_small ht hd).not_gt (by rw [hx]; trop [])
  · intro t ht x hx
    change ‖x - pole t‖ ≤ _ at hx
    constructor
    · rw [← sub_add_cancel x (pole t)]
      let : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist
      trop [hx, Reads.pole_le ht]
    · intro hs
      refine le_antisymm ?_ (Shoal.main.range hs x).1
      by_contra! hd
      have hl := Cabinet.clear hs hd (ReturnCalibration.one_le_col ht)
      apply hl.not_ge
      change ‖Nscl • (x - pole t)‖ ≤ _
      trop [hx]

end

/-! ## Fitting; using the engraving on an invitation -/

open CavityDisplay
open Cargo (Invitation emit)

section
variable [Scale] [p : Params]

omit [Scale] in
lemma speck_le [HarmonicTransfer.FarApart] (g : Grade) : g.speck ≤ Real.exp (-p.B 931) := by
  cases g <;> trop []

omit [Scale] in
lemma speck_budget [HarmonicTransfer.FarApart] (g : Grade) : g.speck ∈ Icc 0 changeFee :=
  ⟨sq_nonneg _, (speck_le g).trans (by trop [])⟩

lemma reserve_price [HarmonicTransfer.FarApart] (g : Grade) :
    Ev i, voucherError (g.reserve i) ≤ (PhysicalCascade.big 930 i)⁻¹ := by
  unfold voucherError
  cases g <;> growth

wvariable Timed Scenery Cage.Cloud

lemma afternoon {T} (ht : Hyper.mk T ∈ late) :
    Ev i, T i ∈ (daylight i).I := by
  rw [late, mem_Ico, Timed.entrance, Timed.stop, Age.last_eq] at ht
  revert ht
  transfer i
  intro ht
  exact ⟨ht.1, ht.2.le⟩

lemma fitted {T : RepresentativeSequence ℝ} (ht : Ev i, T i ∈ (daylight i).I)
    {g : Grade} {w : RepresentativeSequence R.Movie} {r : RepresentativeSequence Report}
    (hw : Ev i, Continuous (w i (T i)))
    (hr : Ev i, Filed (bills i) (daylight i) (g.reserve i) (w i) (r i))
    [HarmonicTransfer.FarApart] :
    Ev i, Fitted i (w i (T i)) ((r i).u (T i)) ((r i).Z (T i)) := by
  have len : Ev i, (daylight i).L = reachL i := Timed.length
  have cheap := reserve_price g
  internal i
  exact {
    smooth := (hr.smooth _ ht).of_le (by decide)
    map := (hr.map _ ht).of_le (by decide)
    bij := hr.bij _ ht
    price := hr.price _ ht
    shift y := (hr.nudge _ ht y).trans cheap
    linear y := (hr.deriv _ ht y).trans cheap
    continuous := hw
    support y := by rw [← len]; exact hr.support _ ht y
    error y := by rw [← len]; exact (hr.error _ ht y).trans cheap
  }

end

section
variable [Scale] [p : Params]
wvariable Backstage Timed Cuts.OK Cage.Cloud HarmonicTransfer.FarApart
variable [KernelTheory] [NearlyInternal.ColKernelTheory]

lemma seen {Y w} (neg : Negative w Y) {g : Grade} {r : RepresentativeSequence Report} {q M}
    (hr : Ev i, Filed (bills i) (daylight i) (g.reserve i) (w i) (r i))
    (hf : Cargo.Forecast scene q g.speck M)
    (ha : Agreement Cage.Cloud.sky r M g.speck) :
    ∀ t ∈ late, Seen Y t M := by
  rintro ⟨T⟩ ht
  let t := Hyper.mk T
  let m := fun x => M (t.col, x)
  have time := afternoon ht
  have active := late_activated ht
  have tr : Represents T t.col := Hyper.projectsTo_mk.mp
    (Age.slow_of_life (late_life ht)).moderate.represents
  have span := Backstage.mem tr (time.mono fun i hi => (Timed.day i).symm ▸ hi)
  have hide (y) (hy : m y ≠ 0) : Hides t.col y := by
    obtain ⟨x, hx, rfl⟩ := hf.support _ span y hy
    exact Backstage.hide _ span x hx
  have reg : Registered (fun i => w i (T i)) m
      (fun i => (r i).u (T i)) (fun i => (r i).Z (T i)) := by
    constructor
    · refine fitted time ?_ hr
      filter_upwards [neg.smooth, active_mem.mp active] with i hi hm
      exact (hi.slice _ (Ico_subset_Icc_self hm)).smooth.continuous
    · exact hf.reg.comp ((RegularOn.const t.col).prod RegularOn.id) fun _ _ => ⟨span, trivial⟩
    · intro y hy
      rw [mem_closedBall_zero_iff]
      exact (hide y hy).norm.trans (by trop [])
    · exact fun hy => (ha tr time hy).mono (speck_le g)
  constructor
  · exact reg.emitted
  · intro x hx
    obtain ⟨X, hX⟩ := VRep.exists_rep x
    refine (reg.accuracy hX (hx.1.le.trans ?_) ?_ (neg.projects active hX)).trans ?_
    · trop []
    · intro y hy
      refine not_ne_iff.mp fun bad => ?_
      rw [hole, Real.exp_neg] at hy
      exact ((hide y bad).hidden x hx).not_ge hy
    · trop []

end

section

variable [Scale] [Params]

section
wvariable Backstage

lemma winds {a q h} (visit : AmbientField.Visit a (PressureCalendar.wind q) h)
    (faces : PressureCalendar.Faces scene q) :
    q.Winds scene Scenery.f h := by
  intro T t Y time x hx y hy
  obtain ⟨early, span⟩ := Backstage.within time
  have hide : Hides t y := Backstage.hide t span x hx
  have forecast := visit.agree time.1 early hy hide.norm hide.gap
  exact ⟨fun ht => (faces.front t y ht) ▸ forecast,
    fun ht => (faces.back t y ht) ▸ forecast⟩

end

wvariable LayerGeneration.View Spotlight Theater Relay.Helm FourierSynthesis.Machine

lemma pitch_mono {v l l' q} (p : Pitch v l q) (hl : l → l') : Pitch v l' q := by
  cases q
  · exact p
  all_goals exact ⟨hl p.1, p.2⟩

end

public theorem kiosk [KernelTheory] [NearlyInternal.ColKernelTheory] :
    WStep (Chronicle Activation.Exposure Passport Timed Backstage Cuts.OK HarmonicTransfer.FarApart)
      (: Kiosk) := by
  filter_upwards
  intros
  constructor
  intro Y v lit q deal pitch valid faces
  obtain ⟨_, _, hx, hd, hl, ⟨_, visit⟩, hy⟩ := deal.entry
  obtain ⟨g, _, _, _, rep, engr, _, neg⟩ := developed hx hd (fun _ _ => rfl) hy
  obtain ⟨r, M, filed, hf, ha⟩ :=
    engr.scan q (pitch_mono pitch hl) valid (visit.invoice g rep) (winds visit faces)
  exact ⟨_, speck_budget g, M, hf.price, seen neg filed hf ha⟩

end StableCascade.ProbeEstimates

end

end OAI.MathematicalPhysics.NavierStokes
