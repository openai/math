module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Prism.Output
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.KindlingOutput
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay.Output
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Screening.Assembly
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.HorizonStage
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.EchoTheory
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stages
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Stencil


open OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade
open OAI.Analysis.AsymptoticField
open SeparatedParameters Tropical OAI.Analysis.Calculus.RightDerivative
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Prism

open HarmonicTransfer.Asymptotic ReturningProfiles StableCascade.Mesh
  StableCascade.Calendar Set StableCascade.PortObservation
open scoped Analysis.VectorCalculus.FastVector

/-!
## Two boost conventions

Bill both the instantaneous boost (message reading) and the
secant boost (physical playback). For the latter, use right
derivative control of the arm's center, not an endpoint argument
with a potentially prohibitive inverse step.
-/

section

open StableCascade.FrameRegistration.Raw

private theorem slope_load {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Sec} {x v : Fork → ℝ → E} {r s M N : ℝ} (hrs : r ≤ s)
    (hx : ∀ b, HasDerivR (x b) (v b) (Icc r s))
    (hv : ∀ t ∈ Icc r s, P.Load M N (fun b => v b t)) :
    P.Load M N (fun b => (s - r)⁻¹ • (x b s - x b r)) := by
  have bound {x v : ℝ → E} {C} (h : HasDerivR x v (Icc r s)) (hc : ∀ t ∈ Icc r s, ‖v t‖ ≤ C) :
      ‖(s - r)⁻¹ • (x s - x r)‖ ≤ C := by
    rcases hrs.eq_or_lt with rfl | lt
    · rw [sub_self, inv_zero, zero_smul, norm_zero]
      exact (norm_nonneg _).trans (hc r ⟨le_rfl, le_rfl⟩)
    have hp := sub_pos.mpr lt
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_le_iff₀ hp, mul_comm]
    exact h.norm_sub_left (fun t ht => hc t ⟨ht.1, ht.2.le⟩) ⟨hrs, le_rfl⟩
  refine ⟨fun b => bound (hx b) (fun t ht => (hv t ht).bound b),
    .of_read fun g hg => ?_⟩
  rw [g.read_smul, g.read_sub, ← g.read_apply, ← g.read_apply]
  refine bound (g.read_rel P (fun x v => HasDerivR x v (Icc r s)) (fun _ _ _ _ => HasDerivR.sub)
    (fun a _ _ h => h.map (a • ContinuousLinearMap.id ℝ E)) hx) fun t ht => ?_
  rw [g.read_apply]
  exact (hv t ht).bill.read hg

variable [Scale] [p : Params] [Separated p] [Width] [Calendar] [Almanac] [Markers]
  [SlotSession] [Swept] [Intake] [Command] [PoseLine] [Helm.Pinpoint] [FrameRegistration.Score]
variable {i a j : ℕ} [Tropical.Funded i] {c : Challenge i}
variable (h : Horizon.Stage c) (poses : PoseLine.Given i)
include h poses

private theorem boost (ha : 0 < a ∨ j = K i) :
    c.P.Load (high 949 i) (high 949 i) (fun b =>
      (duration (c.s b) a j)⁻¹ •
        ((instant (c.s b) a (j + 1)).c - (instant (c.s b) a j).c)) := by
  let r := time i a j
  let s := time i a (j + 1)
  let A b := α (PoseLine.bundle (c.s b))
  let f b := arm i (PoseLine.bundle (c.s b))
  let D b := (s - r)⁻¹ • ((f b s).c - (f b r).c)
  have safe (b t) : Safe (A b t) :=
    near_one (((poses.snug (c.s b)).rate t).trans (by bank []))
  have cav : Icc r s ⊆ cavity i := fun _ ht =>
    ⟨(PortObservation.Lens.time_cavity ha).1.trans ht.1, ht.2.trans_lt (time_lt_last ..)⟩
  have price : c.P.Load (high 881 i) (high 881 i) D := by
    refine slope_load (x := fun b t => (f b t).c) (v := fun b t => A b t • (f b t).u)
      (show r ≤ s from time_mono i a (Nat.le_succ j))
      (fun b => (poses.geared (c.s b)).armMoves.mono cav) fun t ht => ?_
    have life : t ∈ Age.R.life i := Ico_subset_Ico_left zero_le_one (cav ht)
    have low (b) : ‖A b t‖ ≤ 2 :=
      (Real.norm_of_nonneg (safe b t).pos.le).trans_le (safe b t).2
    exact (Sec.Load.smul ⟨low, h.α t⟩ (h.arm life).u).weaken (by bank []) (by bank [])
  have inv := (h.α r).inv (fun b => (safe b r).pos) (fun b => (safe b r).inv_le)
  simp only [duration, mul_inv_rev, mul_smul]
  exact (inv.smul price).weaken (by bank []) (by bank [])

variable [Camera] [Stamped i]

/-- For the image it remains only to pay for reported vorticity. -/
private theorem image (ha : a ≤ maxAge)
    (hq : c.P.Jets (PhysicalCascade.m + 2) (PhysicalCascade.m + 1) PhysicalCascade.m (high 949 i) (high 949 i)
      (fun b => PhysicalCascade.Camera.source (c.s b) a j) univ) :
    c.P.Image i a j (fun b => snap (c.s b) a j) := by
  have allow : high 880 i ≤ high 949 i := by bank []
  have pos : 0 ≤ high 949 i := (scalePower_pos ..).le
  have now := (h.arm (time_life i a j)).weaken allow allow
  have arms : c.P.Frames (high 949 i) (high 949 i) (fun b => (snap (c.s b) a j).arm) := by
    by_cases used : 0 < a ∨ j = K i
    · simp only [snap_arm _ used]
      exact ⟨now.l, now.linv, now.R, now.c, Prism.boost h poses used⟩
    · let s := c.s .base
      have cash := (PortObservation.Lens.armed (j := j) poses s ha).prices
      simp only [snap_dummy _ used]
      rw [← snap_dummy s used]
      have paidHigh : big 261 i ≤ high 949 i := by bank []
      exact .weaken (.const (cash.len.2.trans (by bank [])) (by bank [cash.len.1])
        (cash.center.trans paidHigh) (cash.boost.trans paidHigh)) le_rfl pos
  refine ⟨arms, ?_, ?_, ?_, ?_, hq⟩
  · simp only [snap_flash]
    split
    · exact now.u.bill
    · exact arms.u.bill
  · refine ((h.α (time i a j)).const_smul (delta i a j)).weaken ?_
    have hd := delta_nonneg i a j
    rw [Real.norm_of_nonneg hd, mul_comm]
    exact mul_le_mul_of_nonneg_right allow hd
  · simp only [snap]
    split
    · exact (h.regular _).weaken allow
    · exact .weaken (.const _) pos
  · simp only [snap]
    split
    · exact (h.portJ _).weaken allow
    · exact .weaken (.const _) pos

end

/-!
## Developing the movie

At a full challenge: develop a movie for each year over the
three trials, staying within the secant budget. This assembles
the bills from individual chambers/trips. In particular:

* pose Main even across the hand-off inside it;
* retain the half-derivative bonus on marker bands through
  posing / superposition;
* use the scene tie to read vorticity at every knot.
-/

open StableCascade.CavityDisplay.Screening

section

variable [Scale] [p : Params] [Width] [Calendar] [Almanac] [Markers]
  [SlotSession] [Swept] [Intake] [Command] [PoseLine]
variable {i : ℕ}

private abbrev JetBill (c : Challenge i) (d : ℚ) (q : Fork → Flow) :=
  c.P.Jets (m + 2) (m + 1) m (high d i) (high d i) q univ

private abbrev Bonus (c : Challenge i) (d : ℚ) (q : Fork → Flow) :=
  c.P.Holders (m + 2) (m + 1) (high d i) (high d i) q

variable [MainFeed]

private structure Lit (c : Challenge i) : Prop where
  both (k : Take) (t) : t ∈ k.main i → JetBill c 948 (fun b => posedMain (c.s b) k t)
  bonus : Bonus c 949 (fun b => posedMain (c.s b) .pre 0.18) (assist i).band

variable [Separated p] [Tropical.Funded i] [Stamped i] [Reserves i] {c : Challenge i}

/-! ### Pose Main across takes -/

private theorem pose [FitsMain i] [MainFeed.Good i] (h : Horizon.Stage c)
    (both : ∀ k : Take, ∀ t ∈ k.main i, JetBill c 947 (fun b => PhysicalCascade.MainFeed.mainQ (c.s b) k t))
    (bonus : Bonus c 947 (fun b => PhysicalCascade.MainFeed.mainQ (c.s b) .pre 0.18)
      (Metric.closedBall 0 (CavityDisplay.cabin i))) :
    Lit c := by
  have m₀ : c.P.Load 2 (high 880 i) (fun b => poseM (c.s b)) := by
    refine ⟨fun b => ?_, h.scale⟩
    rw [Real.norm_eq_abs]
    obtain ⟨lo, hi⟩ := FitsMain.rate (c.s b)
    exact abs_le.mpr ⟨le_trans (by norm_num) lo, hi.trans (by norm_num)⟩
  have m₂ := m₀.mul m₀
  simp only [← sq] at m₂
  have st {t} (ht : t ∈ FrameRegistration.Raw.main i) :=
    (h.main (t := t) ⟨le_trans (by norm_num) ht.1, ht.2⟩).seat.push.pre_smul m₂
  constructor
  · intro k t ht
    have hq := (both k t ht).act_compact (st (is_main ht)) (by decide)
      (show 0 ≤ 0.8 * acr 1067 i by bank [])
      (fun b _ hx => (MainFeed.Good.snapshot (c.trial b) k t ht).support hx)
    exact hq.weaken (by bank []) (by bank [])
  · have sm := (MainFeed.Good.snapshot (c.trial .base) .pre 0.18
      ⟨(marker_time i).1, le_rfl⟩).smooth
    refine (bonus.act sm (st (marker_time i)) (by decide) (fun _ hx => assignment_size hx)
      (.convex (convex_closedBall ..) ?_)).weaken (by bank []) (by bank [])
    intro b x hx
    apply Metric.closedBall_subset_closedBall (show acr 1065 i ≤ CavityDisplay.cabin i by bank [])
    rw [Frame.seat_home]
    exact assignment_space (c.s b) hx

/-! ### Movie -/

variable [MinusFeed] [TripFeed] [Camera] [Helm.Pinpoint] [FrameRegistration.Score]
variable [Covered i] [TripFeed.Good i] [Departure]

private theorem reels (g : PoseLine.Given i) (stage : Horizon.Stage c) (minus : Sparked c)
    (main : Lit c) (trip : ∀ p, Relay.Report c p) (full : c.full = true)
    {a} (ha : a ≤ maxAge) :
    c.P.Movie i a (fun b => movie (c.s b)) := by
  have scene (r : Act) (t) (ht : t ∈ r.span i) :
      JetBill c 949 (fun b => r.scene (c.s b) t) := by
    have ran := And.intro ht.1 ht.2.1
    cases r with
    | dock => exact (trip .dock full t ran).weaken (by bank []) (by bank [])
    | hold k => exact (minus.minus full k t ran).weaken (by bank []) (by bank [])
    | sail => exact (trip .sail full t ran).weaken (by bank []) (by bank [])
    | duet k =>
      obtain ⟨hm, ht⟩ := Act.duet_span ht
      exact ((main.both k t hm).add (trip .issue full t ht)).weaken (by bank []) (by bank [])
    | stay => exact (main.both _ t (Act.stay_span ht)).weaken (by bank []) (by bank [])
  constructor
  · intro j hj
    apply image stage g ha
    have hit := Act.at_right (a := a) hj
    simp only [Covered.read (c.trial _) hit]
    exact scene _ _ hit.time_mem
  · intro _ z hz
    change Bonus c 949 (fun b => (PortObservation.snap (c.s b) 0 (dona i)).q) z.band
    simp only [donation_at (c.trial _)]
    exact (minus.marker full z hz).weaken (by bank []) (by bank [])
  · exact fun _ => main.bonus.congr (fun b => assignment_germ (c.trial b))

end

public theorem develop :
    WStep
      (Classic Moored Screened PoseLine.Charged Contributes MainFeed.Clear TripFeed.Clear
        Horizon.StageReady SparkReady WriteReady Radiance Relay.Reported)
      (: Developed) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  filter_upwards [eventually_funded, Classic.good, Moored.good,
    Screened.good, PoseLine.Charged.good, MainFeed.Clear.good, TripFeed.Clear.good,
    Horizon.StageReady.good, SparkReady.good, WriteReady.good, Radiance.good, Relay.Reported.good]
    with i _ _ _ _ g ⟨_, _⟩ ⟨_, _⟩ stage minus write glow trip
  have := placing g
  intro c full a ha
  refine reels g (stage c) (minus c) (pose (stage c) ?_ ?_) (trip c) full ha
  · rintro (_|_) t ht
    · simp only [Contributes.pre]
      exact ((write c).q t ht).relax (by bank []) (.out (by bank []) (by bank []))
    · simp only [Contributes.post]
      exact ((glow c).q t ⟨ht.1, ht.2.le⟩).relax (by bank []) (.out (by bank []) (by bank []))
  · simp only [Contributes.pre]
    exact (write c).marker.relax (by bank []) (.out (by bank []) (by bank []))

/-!
## From snapshots to messages

Given the movie estimate and both reader bounds (`Echo`), all
that's left for the actual outward jet message is to subtract score.
Inward is similar, subtracting also incoming-warp times slope;
check we have the *instantaneous* boost for that.
-/

open StableCascade.FrameRegistration.Score

private theorem score [p : Params] [Separated p] [Scale] [FrameRegistration.Score] [Valid] :
    Ev i, ‖rawH' i‖ ≤ high 880 i :=
  growth_iff_le_scalePower.mp ((represents_reprSeq H').norm_le_exp_iff.mp Valid.H'_norm) _ (by separate)

public theorem project :
    WStep (Programs Rolled FrameRegistration.Score.Valid Developed Echo.Licensed Horizon.StageReady)
      (: Projected) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  cases Rolled.eq
  let := station
  constructor
  filter_upwards [eventually_funded, score, Developed.good, Echo.Licensed.good,
    Horizon.StageReady.good] with i _ hs mov _ stage
  intro c full
  have expose {a j} (ha : a ≤ maxAge) (hj : Positive i j) :
      Echo.Exposed i a j c.P (fun b => snap (c.s b) a j) := by
    refine ⟨(mov c full ha).node hj.lt.le, fun b => ⟨ha, hj.lt.le, ?_⟩⟩
    exact ⟨movie (c.s b), Programs.paid.mpr ⟨_, c.trial b, rfl⟩, rfl⟩
  refine ⟨mov c full, ?_, ?_, ?_, ?_⟩
  · intro a j ha hj
    let t := time i a j
    have h : c.P.Bill (high 949.1 i) (fun b => inwardSample (c.s b) (a + 1) j) := by
      refine (Echo.Equipped.inward hj (Nat.succ_pos a) (expose ha hj)).congr fun b => ?_
      rw [snap_flash, ite_eq_left ⟨Nat.succ_pos a, hj⟩, snap_arm _ (.inl (Nat.succ_pos a))]
      rfl
    exact ((h.sub_const (rawH i t)).sub ((c.w.time t).smul_const (rawH' i t))).weaken (by
      bank [(ValuationHistory.Cad.norm_apply_le (rawH' i) t).trans hs])
  · intro a j ha hj
    have h := Echo.Equipped.outward hj (expose ha.le hj)
    exact (h.sub_const (rawJ i (time i a j))).weaken (by bank [])
  · intro a j _ _
    exact (((stage c).α (time i a j)).sub_const 1).weaken (by bank [])
  · intro a j _ _
    exact ((stage c).warp (time i a j)).weaken (by bank [])

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Prism
