module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Tariff
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.HorizonStage
import OAI.Analysis.Harmonic.SolidHarmonic.Algebra
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.ValveRaw
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Stencil

/-!
# Valve and climate billing

The chambers can work with high-grade weather under the same secant experiment as the poses.
The estimate used in the construction is `front_step`.
-/

open OAI.Analysis
open AsymptoticField.SeparatedParameters AsymptoticField.ValuationHistory Calculus.JetBounds
open Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped AsymptoticField AsymptoticField.Hyperfinite AsymptoticField.StandardScale NormEstimates
open scoped VectorCalculus

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon

open VorticityPreparation.Asymptotic Set StableCascade.PhysicalCascade StableCascade.Mesh StableCascade.Calendar
open scoped Analysis.VectorCalculus.FastVector Analysis.NormEstimates.FastNormed

section

variable [AsymptoticField.Scale] [p : Params] [Separated p] [Width] [Calendar] [Almanac] [Markers]
  [SlotSession] [Swept] [Intake] [Command] [PoseLine]
  {i : ℕ} [AsymptoticField.Tropical.Funded i] {c : Challenge i}

omit [PoseLine] [AsymptoticField.Tropical.Funded i] in
lemma late (c : Challenge i) {A B} (h : A ≤ B) (hB : 0 ≤ B) : c.P.Relax A c.P' B := by
  have hi : 1 ≤ high 945 i := AsymptoticField.one_le_scalePower (by separate) _
  exact .into (h.trans (le_mul_of_one_le_left hB hi))
    (h.trans (le_mul_of_one_le_left hB (one_le_pow₀ hi)))

/-! ## Through the valves -/

section Valve
open Slice
variable (s : Stage c)
include s

omit [Separated p] [AsymptoticField.Tropical.Funded i] in
lemma frames {t} (ht : t ∈ FrameRegistration.Raw.main i) :
    c.P.Frames (high 880 i) (high 880 i) (fun b => poseP (c.s b) t) :=
  s.main ⟨le_trans (by norm_num) ht.1, ht.2⟩

variable [Valve] (valve : Valve.Good i)
include valve

lemma charge [FrameRegistration.Score] [Helm.Pinpoint] (pose : PoseLine.Given i) :
    c.P'.Jets (m+2) (m+1) m (tariff i) (tariff i)
      (fun b => Valve.charge (c.s b)) univ := by
  have edit := (c.ctrl 0 (Nat.zero_le _) (assign i)).edits (assist i) ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  have e b : AdmitsEdit i (assist i) (grant (c.s b)) := admits_edit _ _ _
  have supp b x (hx : grant (c.s b) x ≠ 0) : ‖x‖ ≤ 1.41 * dRad i :=
    mem_closedBall_zero_iff.mp ((e b).support hx)
  have eq (z : ℝ) : xFund i ^ z = AsymptoticField.scalePower (p.S 165 * z) i :=
    (Real.rpow_mul (AsymptoticField.Scale.pos i).le _ _).symm
  have cost := (s.snapshot 0).fst.fst.snd.snd.fst.snd.fst
  have st := (frames s (marker_time i)).seat.pull.smul cost
  have factor (u : SlotSession.Session i) : (FrameRegistration.Raw.m (PoseLine.bundle u))⁻¹ ^ 2 =
      (FrameRegistration.Raw.feed (PoseLine.bundle u)).2.1.2.1 := by
    rw [(pose.geared u).viscosity]
  simp_rw [valve.charge_eq, factor]
  refine (edit.act_compact st (by decide) (by bank) supp).relax ?_
    (late c ?_ (Real.exp_pos _).le) <;> simp only [tariff, eq] <;> bank

abbrev damp (i : ℕ) := (high 954.9 i)⁻¹

omit [AsymptoticField.Tropical.Funded i] in
lemma minus_wind (t) :
    c.P.Jets (m+2) (m+1) m (damp i) (damp i) (fun b => Valve.minus (c.s b) t) univ := by
  simp_rw [valve.minus_eq]
  refine (s.gust t).weaken ?_ ?_ <;>
    exact inv_anti₀ (AsymptoticField.scalePower_pos ..) (AsymptoticField.scalePower_mono (by separate) _)

variable [FrameRegistration.Score] [Helm.Pinpoint] (pose : PoseLine.Given i)
include pose

omit [Valve] valve in
lemma rate (t) : c.P.Load 2 (high 880 i) (fun b => speed (c.s b) t) :=
  ⟨fun _ => speed_le pose _ _, s.α t⟩

lemma main_wind (t) :
    c.P'.Jets (m+2) (m+1) m (damp i) (damp i) (fun b => Valve.main (c.s b) t) univ := by
  by_cases ht : t ∈ FrameRegistration.Raw.main i
  · simp_rw [valve.main_eq _ ht]
    have st := (frames s ht).seat.turn.smul (Horizon.rate s pose t)
    exact ((s.gust t).act_compact st (by decide) (by bank)
      (fun b _ => s.gust_support b t)).relax (by bank) (late c (by bank) (by bank))
  · simp_rw [valve.off_main _ ht]
    exact Sec.Jets.zero.weaken (by bank) (by bank)

end Valve

/-!
## The posed core bound for Main

* Pull the reading back to gust curl in slot coordinates.
* That address varies within one fleck of the reading point.
  Through twice this distance, room within the seal pays for gust
  curl pointwise in all grades.
* Spatial interpolation *on the changes and defect as well*
  gets a jet bill on that fleck. Use `Jets.act` locally.
-/

section Core

open Slice Metric
variable {t : ℝ}

/-- Pose slips much less than this. -/
abbrev fleck (i : ℕ) := (big 287 i)⁻¹

omit [PoseLine] in
lemma gust_core [Cabled] [Stamped i] (ht : 0.18 ≤ t) (x) (hx : 0.76 ≤ Almanac.D i t x)
    (g : Grade) :
    ‖g.read c.P (fun b => VectorCalculus.curl (Command.gust (c.s b) t)) x‖ ≤ chilly 0.0025 i := by
  by_cases h : ∃ a ≤ maxAge, ∃ j, Positive i j ∧ t ∈ slice i a j
  · obtain ⟨a, ha, j, hj, ht'⟩ := h
    have mature := (slice_after_assign ht').mp ht
    have level : 0.75 ≤ Almanac.D i (time i a j) x := by
      linear_combination hx + (abs_le.mp (wave ht' (le_trans (by norm_num) ht) x)).1
    simp_rw [Cabled.apply _ ha ht']
    rw [g.read_apply]
    simpa only [Grade.pick_self] using ((c.ctrl _ ha _).core hj mature x level).read_all
      ((admits_vent ..).core mature level) g
  · simp_rw [(Cabled.covered _ t).resolve_right h, VectorCalculus.curl_op.zero]
    rw [show (fun _ : Fork => (0 : Flow)) = 0 from rfl,
      g.read_zero, Pi.zero_apply, norm_zero]
    bank

omit [AsymptoticField.Scale] p [Width] [Calendar] [Almanac] [Markers] [SlotSession] [Swept] [Intake] [Command]
  [PoseLine] in
lemma read_curl (g : Grade) (P : Sec) (f : Fork → Flow) (h : ∀ b, Differentiable ℝ (f b)) :
    g.read P (fun b => VectorCalculus.curl (f b)) = VectorCalculus.curl (g.read P f) :=
  (g.read_on P (Differentiable ℝ) VectorCalculus.curl
    (fun _ _ a b => ⟨a.sub b, funext fun x => VectorCalculus.curl_op.sub_pi (a x) (b x)⟩)
    (fun _ _ a => ⟨a.const_smul _, VectorCalculus.curl_op.const_smul_pi ..⟩) h).2.symm

variable [Valve] (s : Stage c) (valve : Valve.Good i)
include valve

omit [Separated p] [AsymptoticField.Tropical.Funded i] in
lemma gust_diff (b) : Differentiable ℝ (Command.gust (c.s b) t) := by
  rw [← valve.minus_eq]
  exact (Valve.minus _ _).differentiable

variable [Cabled] [Stamped i]
include s

lemma curl_jets (hw : t ∈ wakes i) (ht : 0.18 ≤ t) (x) (hx : 0.77 ≤ Almanac.D i t x) :
    c.P.Jets 2 1 0 (chilly 0.00245 i) (chilly 0.00245 i)
      (fun b => VectorCalculus.curl (Command.gust (c.s b) t)) (closedBall x (fleck i)) := by
  suffices c.P.Jets 2 2 2 _ _ _ _ from this.order le_rfl (by decide) (by decide)
  have fifth := ((s.gust t).order (kb' := 5) (kd' := 5) (k' := 5)
      (by decide) (by decide) (by decide)).weaken (B₀ := 1) (B := 1) (by bank) (by bank)
  refine .of_read (fun g y hy => ?_)
  have low z (hz : z ∈ closedBall y (fleck i)) := gust_core (c := c) ht z (by
    have d : ‖z - x‖ ≤ fleck i + fleck i := by
      rw [← dist_eq_norm]
      exact (dist_triangle ..).trans (add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hy))
    have w := Stamped.d.near hw hw (by rw [sub_self, abs_zero]; bank) (d.trans (by bank))
    linear_combination hx + (abs_le.mp (w.trans Eyelet.pad_le)).1) g

  have hi := fifth.read g
  simp only [Grade.pick_self] at hi ⊢
  have fourth := hi.curl zero_lt_one
  rw [← read_curl g _ _ (gust_diff valve)] at fourth
  have ip := (((fourth.subset (subset_univ _)).shrink (by bank)).interp_half (k := 2)
      (by bank) low).scale (a := big 287 i) (by bank)
  rw [mul_inv_cancel₀ (AsymptoticField.scalePower_pos ..).ne'] at ip
  refine ip.weaken ?_
  norm_num [pdCost, interpCost]
  bank []

variable [FrameRegistration.Score] [Helm.Pinpoint] [FitsMain i]

lemma curl_bill (pose : PoseLine.Given i) (ht : 0.18 ≤ t) (x) (hx : 0.77 ≤ Almanac.D i t x) :
    c.P'.Bill (chilly 0.0024 i) (fun b => VectorCalculus.curl (Valve.main (c.s b) t) x) := by
  by_cases ht' : t ∈ FrameRegistration.Raw.main i
  · have hw : t ∈ wakes i := ⟨ht'.1, ht'.2.le⟩
    have hr := Stamped.d.small hw (le_trans (by norm_num) hx)
    have bill := curl_jets s valve hw ht x hx
    have F := frames s ht'
    have maps : ForksTo (fun b => (poseP (c.s b) t).space) {x} (closedBall x (fleck i)) := by
      refine .convex (convex_closedBall ..) fun b => ?_
      rintro y (rfl : y = x)
      rw [mem_closedBall, dist_eq_norm]
      exact ((FitsMain.there _ ht').move (hr.trans (by bank))).trans (by bank)
    have inv := F.linv_load
    have st := (F.vort.smul (inv.mul inv)).smul (Horizon.rate s pose t)
    simp_rw [valve.main_eq _ ht', Frame.seat_turn, VectorCalculus.curl_op.const_smul_pi,
      Frame.curl_pull _ (gust_diff valve _), sq]
    exact ((bill.act st (by decide) (by simpa using hr) maps).eval (mem_singleton _)).relax
      (late c (by bank) (by bank))
  · simp_rw [valve.off_main _ ht', VectorCalculus.curl_op.zero]
    exact (Sec.Bill.const _).weaken (by bank)

end Core

/-!
## Gevrey weather channels

Working directly in the IV velocity spaces, *before* projection.
There's one nonlinear operator cost here besides products: the
extension from the singular jet sees a moving placement.
-/

open StableCascade.AmbientField StableCascade.PacketTravel StableCascade.Main
open Louver Radio
open StableCascade.FrameRegistration.Mask (cut)

section Channels

variable (s : Horizon.Stage c)
include s

omit [AsymptoticField.Tropical.Funded i] in
lemma feed (t) : c.P'.Load (high 880 i) (high 880 i)
    (fun b => FrameRegistration.Raw.lookFeed (gear (c.s b)) t) :=
  (s.snapshot t).fst.fst.snd.relax le_rfl (late c le_rfl (AsymptoticField.scalePower_pos ..).le)

variable [Louver] (w : (spout i).Good)
include w

omit [PoseLine] s in
lemma poleLoad {u : Fork → Raw.Position}
    (h : c.P'.Bill (high 880 i) u) :
    c.P'.Load (high 881 i) (high 881 i) (fun b => (spout i).pole (u b)) := by
  let f := (spout i).pole
  have d : Differentiable ℝ f := w.motion.smooth.differentiable one_ne_zero
  have bill := h.taylor _ (w.motion.fee (u .base)) (AsymptoticField.scalePower_pos ..).le (g := fun b => f (u b))
    (fun _ => convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => d y) (fun y _ => w.motion.fee y) trivial trivial)
    (fun _ => w.motion.quad _ _)
  exact ⟨fun _ => (w.pole_fee _).trans (by bank), bill.weaken (by bank)⟩

variable [Echoes] [Prelude] [Downbeat] (tune : Tune i)
include tune

lemma channels :
    c.P.Bill (high 883 i) (fun b => Radio.pale (c.s b)) ∧
    c.P'.Bill (high 883 i) (fun b => plain (c.s b)) ∧
    c.P'.Bill (high 883 i) (fun b => gray (c.s b)) ∧
    c.P'.Bill (high 883 i) (fun b => bright (c.s b)) ∧
    c.P'.Bill (high 883 i) (fun b => Radio.rate (c.s b)) := by
  have narrow t (k) : c.P'.Bill (high 881 i) (fun b => wing (c.s b) k t) :=
    (((feed s t).fst.fst.bill.sub_const _).map _).weaken (by bank [w.reg_fee .narrow k])
  have hum t : c.P'.Bill (high 883 i) (fun b => song (c.s b) t) :=
    ((narrow t .low).add (c.wall.fst.time t)).weaken (by bank)
  have pos : 0 ≤ high 883 i := (AsymptoticField.scalePower_pos ..).le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine .cad (fun t => ?_)
  · simp_rw [tune.pale, FrameRegistration.Mask.cut]
    split
    · have r : ‖resize i‖ ≤ 1 := by
        refine (VJet.norm_scale_le ..).trans ?_
        rw [max_eq_left, one_pow]
        unfold Raw.aperture
        bank
      have u := (s.snapshot t).snd.fst.fst.bill.map (resize i)
      exact (((u.sub_const _).map _).add_const _).weaken (by bank [w.reg_fee .minus .fog, r])
    · exact (Sec.Bill.const _).weaken pos
  · simp_rw [tune.plain, FrameRegistration.Mask.cut]
    split
    · exact (hum t).add_const _
    · exact (Sec.Bill.const _).weaken pos
  · simp_rw [tune.gray, FrameRegistration.Mask.cut]
    split
    · exact (hum t).const_add _
    · exact (Sec.Bill.const _).weaken pos
  · simp_rw [tune.bright, FrameRegistration.Mask.cut]
    split
    · suffices h : c.P'.Bill (high 882 i) (fun b => line (c.s b) t) from
        (h.add (c.wall.snd.time t)).weaken (by bank)
      have n := w.reg_fee .wide .high
      have upper : c.P'.Load (high 881 i) (high 881 i) (fun b => upper (c.s b) t) :=
        ((feed s t).fst.snd.linear _ (AsymptoticField.scalePower_pos ..).le
          (ContinuousLinearMap.le_of_opNorm_le _ n)).weaken (by bank) (by bank)
      simp only [line]
      split
      · have h₁ : ‖1 - Radio.cross i t‖ ≤ 1 := by
          unfold Radio.cross AsymptoticField.cramp.raw
          rw [sub_sub_cancel, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _
        have h₂ : ‖Radio.cross i t‖ ≤ 1 := by
          unfold Radio.cross AsymptoticField.cramp.raw
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
          exact sub_le_self _ (Real.smoothTransition.nonneg _)
        exact (((narrow t .high).const_smul _).add
          (upper.bill.const_smul _)).weaken (by bank [h₁, h₂])
      · have u := (feed s t).snd.snd
        have one : c.P'.Load 1 0 (fun _ => (1 : ℝ)) := .const (by simp)
        have op := poleLoad w (u.snd.snd.prod u.fst).bill
        have mul := one.add (feed s t).snd.fst.fst
        exact (mul.smul (upper.add (op.clm_apply u.snd.fst))).bill.weaken (by bank)
    · exact (Sec.Bill.const _).weaken pos
  · simp_rw [Radio.rate, Cad.segment_apply]
    split
    · exact (feed s t).snd.fst.fst.bill.weaken (by bank)
    · exact (Sec.Bill.const _).weaken pos

end Channels

section Writer
omit [Width] [Calendar] [Almanac] [Markers] [SlotSession] [Swept] [Intake] [Command] [PoseLine]

/-- Thin the smooth writer velocity (dry part before valve), even through high orders.
Combining with the periodized valve gives full-grade **jets**. -/
lemma writer {P : Sec} {k : Basin} {a b : ℝ} {w : Fork → Cad (k.Raw i)} {u : Fork → RawBell i}
    (hw : Warm a b (w .base) (u .base)) (bill : P.Bill (high 883 i) w)
    (cost : ‖k.rawSound hotRate i‖ ≤ high 880 i)
    (wet : ∀ t, P.Jets (m+2) (m+1) m (damp i) (damp i) (fun r => u r t) univ)
    (t) : P.Jets (m+2) (m+1) m 1 (high 890 i) (fun r => emit a b (w r) (u r) t) univ := by
  let xs r := k.rawSound hotRate i (w r)
  have dry : P.Jets (m+2) (m+1) m (AsymptoticField.scalePower AsymptoticField.Expo.visc i)⁻¹ (high 884 i)
      (fun r => xs r t) univ := by
    have h : P.Bill (high 884 i) xs := (bill.map _).weaken (by bank [cost])
    refine .of_read (fun g => ?_)
    have bd := SolX.norm_le_iff.mp (SmTime.norm_le_iff.mp (h.read_all hw.hot g) t)
    cases g <;> exact bd.order (by simp only [Grade.pick]; decide)
  have gust : P.Jets (m+2) (m+1) m (damp i) (damp i)
      (fun r => ((u r).clip a b) t) univ := by
    simp_rw [SmTime.clip_apply]
    split
    · exact wet t
    · exact Sec.Jets.zero.weaken (by bank) (by bank)
  exact (dry.add gust).weaken (by bank) (by bank)

omit [AsymptoticField.Tropical.Funded i] [Separated p] in
lemma wrap {P : Sec} {f : Fork → PktStream m (cash 218.1 i)}
    (h : ∀ t, P.Jets (m+2) (m+1) m (damp i) (damp i) (fun b => f b t) univ)
    (size : Fits i) (t) :
    P.Jets (m+2) (m+1) m (damp i) (damp i) (fun b => (f b).wrap (AmbientField.P i) t) univ := by
  simp_rw [(PktStream.wrap_spec size.pos size.cost _).2]
  exact (h t).periodize size.pos size.cost fun b => (f b).support_subset t

lemma spend (k : Basin) : Ev i, ‖k.rawSound hotRate i‖ ≤ high 880 i :=
  ((k.growth_sound hotRate).lt_scalePower (by cases k <;> separate)).mono fun _ h => h.le

end Writer

end

/-! ## Horizon front -/

open StableCascade.PacketTravel StableCascade.Main StableCascade.AmbientField Louver Radio

public theorem front_step :
    WStep (HarmonicTransfer.FarApart Classic PoseLine.Charged Valve.Paid Cabled StageReady
        Oiled Prelude.Notes Downbeat.Ready Installed) (: FrontReady) := by
  filter_upwards
  intros
  obtain ⟨rfl, rfl, temp⟩ := ‹Installed›
  let := cabin
  let := air
  constructor
  filter_upwards [AsymptoticField.Tropical.eventually_funded, Classic.good, PoseLine.Charged.good, Valve.Paid.good,
    StageReady.good, Oiled.good, fits, tune, temp, spend .fog, spend .low]
    with i _ _ pose valve ready w size tuned warm cf cs
  have := placing pose
  intro c
  have s := ready c
  obtain ⟨pale, plain, gray, bright, clock⟩ := channels s w tuned
  have fog := Horizon.writer (u := fun b => Radio.gust (c.s b)) (warm _).1 pale cf
    (wrap (f := fun b => Valve.minus (c.s b)) (minus_wind s valve) size)
  have main := wrap (f := fun b => Valve.main (c.s b)) (main_wind s valve pose) size
  have sky := Horizon.writer (u := fun b => blow (c.s b)) (warm _).2 plain cs main
  have rest := (feed s 0).snd.fst.snd.bill.weaken (show _ ≤ high 890 i by bank)
  refine ⟨fog, sky, rest,
    ((gray.prod bright).weaken (by bank)).prod (rest.snd.prod (clock.weaken (by bank))),
    Horizon.charge s valve pose, main, ?_⟩
  intro t x ht hx level
  refine (curl_bill s valve pose ht _ level).congr fun b => VectorCalculus.curl_op.congr ?_
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (hx.trans_lt (show _ < AmbientField.P i / 2 by bank)))] with y hy
  exact PktStream.wrap_core size.pos size.cost _ t hy

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon
