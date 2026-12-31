module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Feeds
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Display
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.Purse
import OAI.Analysis.Calculus.JetBounds.HolderComposition

/-!
# Snapshot accounting

Two construction steps.

**Recording.** We have feed and pose bills on trial sessions
(so after wall feedback within the slot). Now earn the reported
vorticity at each knot and show:

* full scene coverage and strict-past causality;
* transfer from proxies in apertures — thus ready to use actual
  reports even for the absolute port messages;
* knot and seam charges for the movies on those sessions (paying
  also for exterior agreement). All through the poses.

Each of these below can use the preceding claims locally. No
dependence on actually tying the session to its neighbors.

**Display.** Spot causality, extra storage for preload, relay at issue
and join across edges. In particular the claims on adjacencies target
*absolute* message ties.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Set Calendar Mesh PortObservation Metric Filter
open scoped FastVector ContDiff

/-!
## Shooting each scene

Lookup on the calendar, with jumps not needed to define a valid shot.
At two seams use cargo warranties to allow viewing the same vorticity
from either side. For departure we owe no such agreement: we placed
an instantaneous step for the drop of abandoned vorticity.

So we can construct the raw node vorticity, charge for evaluating it
on session trials, and prove that it is well-defined and uses only
earlier information even as we enter/leave each phase.
-/

section

variable [Scale] [p : Params] {i : ℕ}

private abbrev HalfStored (i : ℕ) (q : Flow) :=
  BodyBounds q (acr 1067 i) (high 948 i / 2) (vpow 0.00001 i / 2)

private theorem HalfStored.stored {q} (h : HalfStored i q) : PhysicalCascade.Stored i q :=
  h.mono le_rfl (half_le_self (scalePower_pos ..).le) (half_le_self (scalePower_pos ..).le)

section
variable [Separated p] [Tropical.Funded i]

private theorem Billed.half {q} (h : Billed i q) : HalfStored i q :=
  h.mono (mul_le_of_le_one_left (scalePower_pos ..).le (by norm_num)) (by bank []) (by bank [])

private theorem Billed.post [Almanac] {t : ℝ} {P : Frame} {q : Flow} {M : ℝ}
    (h : Billed i q) (hp : Handy i t P) (hm : M ∈ Icc 0.99 1.01) :
    HalfStored i (P.seat.push (M ^ 2 • q)) := by
  obtain ⟨lo, hi⟩ := hm
  have hc : ContDiff ℝ ∞ (M ^ 2 • q) := h.smooth.const_smul (M ^ 2)
  refine ⟨P.seat.push_smooth hc, ?_, ?_, ?_, ?_⟩
  · funext x
    have e : coordDivergence (M ^ 2 • q) (P.seat.home x) = 0 :=
      (coordDivergence_op.const_smul _ _ _).trans (by simp [h.sol])
    rw [Pi.zero_apply, P.seat.divg_push (hc.differentiable (by simp) _), e, mul_zero]
  · intro x hx
    have hq : q (P.seat.home x) ≠ 0 := by
      intro he
      apply hx
      change P.seat.coeff (M ^ 2 • q (P.seat.home x)) = 0
      rw [he, smul_zero, map_zero]
    have hs : ‖P.seat.home x‖ ≤ _ := h.support hq
    have hm : ‖x - P.seat.home x‖ ≤ 0.2 * acr 1067 i := by
      have hn := hp.move (hs.trans (by bank []))
      rw [← Frame.seat_place, Ribbon.Seat.place_home] at hn
      exact hn.trans (by bank [])
    exact (norm_le_norm_sub_add x _).trans ((add_le_add hm hs).trans (by
      rw [← add_mul]; norm_num))
  · intro x _
    refine (hp.seat.push_jet zero_le_one
      ((h.jet _ trivial).const_smul (M ^ 2))).weaken ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    bank [hi, lo]
  · intro x
    refine (P.seat.coeff.le_opNorm (M ^ 2 • q (P.seat.home x))).trans ?_
    rw [norm_smul_of_nonneg (sq_nonneg _)]
    bank [hp.seat.coeff, hi, lo, h.cheap (P.seat.home x)]

end

variable [SlotSession] [PoseLine] [MainFeed] [Swept] [Calendar] [Almanac] [MainFeed.Good i]

section
variable [FitsMain i] [Separated p] [Tropical.Funded i] {s : Session i}

private theorem pm (hs : Trial s) {k : Take} {t} (ht : t ∈ k.main i) :
    HalfStored i (posedMain s k t) :=
  (MainFeed.Good.snapshot hs k t ht).post
    (FitsMain.there s (is_main ht)) (FitsMain.rate s)

variable [TripFeed] [TripFeed.Good i] [MinusFeed]

private theorem both [KernelTheory] (hs : Trial s) {k : Take} {t}
    (ht : t ∈ (Act.duet k).span i) :
    biotSavart 0 ((Act.duet k).scene s t) =
      biotSavart 0 (posedMain s k t) + biotSavart 0 (tripQ s .issue t) := by
  have h := pm hs (Act.duet_span ht).1
  have g := (TripFeed.Good.snapshot hs .issue t (Act.duet_span ht).2).half
  exact biotSavart_add h.smooth.continuous g.smooth.continuous (.inr ⟨h.compact, g.compact⟩)

private theorem stock [Markers] [MinusFeed.Good i] (hs : Trial s)
    {r : Act} {t} (ht : t ∈ r.span i) : PhysicalCascade.Stored i (r.scene s t) := by
  cases r with
  | dock => exact (TripFeed.Good.snapshot hs .dock t ⟨ht.1, ht.2.1⟩).half.stored
  | hold k => exact (MinusFeed.Good.snapshot hs k t ⟨ht.1, ht.2.1⟩).half.stored
  | sail => exact (TripFeed.Good.snapshot hs .sail t ⟨ht.1, ht.2.1⟩).half.stored
  | duet k =>
    obtain ⟨hm, hj⟩ := Act.duet_span ht
    simpa only [add_halves] using! (pm hs hm).add (TripFeed.Good.snapshot hs .issue t hj).half
  | stay => exact (pm hs (Act.stay_span ht)).stored

end

-- The causality bill: read in the right act, each contribution
-- agrees separately (post-marker acts are only read after the marker).
private theorem photo [TripFeed] [MinusFeed] [Markers] [Camera]
    [Covered i] [MinusFeed.Good i] [TripFeed.Good i]
    [Width] [Intake] [FrameRegistration.Score] [Helm.Pinpoint]
    (pose : PoseLine.Given i) : Photographed i := by
  constructor
  intro s s' a j hs hs' h
  have posed (k : Take) (ht : time i a j ∈ k.main i)
      (hp : k = .post → Before 0 (assign i) a j) :
      posedMain s k (time i a j) = posedMain s' k (time i a j) := by
    have T : 0.12 ≤ time i a j := le_trans (by norm_num) (is_main ht).1
    have hP : poseP s (time i a j) = poseP s' (time i a j) :=
      (pose.past h).main (mem_Iic.mpr le_rfl)
    have hM : poseM s = poseM s' := (pose.past h).scale T
    unfold posedMain
    rw [MainFeed.Good.same hs hs' h ht hp, hP, hM]
  obtain ⟨r, hr⟩ : ∃ r, Act.At i a j r := ⟨_, Act.at_right h.knot⟩
  rw [Covered.read hs hr, Covered.read hs' hr]
  have ht := hr.time_mem
  cases r with
  | dock =>
    obtain rfl : a = 0 := hr.year
    exact TripFeed.Good.same (k := .dock) hs hs' h ⟨ht.1, ht.2.1⟩ (by nofun)
  | hold k =>
    obtain rfl : a = 0 := hr.year
    exact MinusFeed.Good.same (k := k) hs hs' h ⟨ht.1, ht.2.1⟩ (by rintro rfl; exact hr.first)
  | sail =>
    obtain rfl : a = 0 := hr.year
    exact TripFeed.Good.same (k := .sail) hs hs' h ⟨ht.1, ht.2.1⟩ (fun _ => hr.first)
  | duet k =>
    obtain rfl : a = 0 := hr.year
    obtain ⟨hm, hj⟩ := Act.duet_span ht
    exact congrArg₂ (· + ·)
      (posed k hm (by rintro rfl; exact .inr ⟨rfl, hr.first⟩))
      (TripFeed.Good.same (k := .issue) hs hs' h hj (by nofun))
  | stay =>
    exact posed .post (Act.stay_span ht) (fun _ => .inl hr.year)

end

/-!
## Aperture warranty across scenes

Through both transfer regions at a knot, the total body velocity from the
camera agrees up to chilly tolerance with the proxy velocities read even
at an arbitrary time through the slice (still posing by the placements
at the knot).

In particular the evidence permitting playback doesn't depend on first
having closed any ties between neighboring slots.
-/

section

variable [Scale] [p : Params] {i : ℕ} {t : ℝ}

/-! ### Clearance through Main posing -/

private theorem Handy.radius [Almanac] {P : Frame} (h : Handy i t P) {x : R3}
    (hx : ‖x‖ ≤ big 284 i) :
    ‖P.space x‖ ≤ (vpow 0.09 i)⁻¹ + ‖x‖ :=
  (norm_le_norm_sub_add _ _).trans (add_le_add (h.move hx) le_rfl)

variable [Almanac] {x : R3}

private structure Opening (i : ℕ) (t : ℝ) (x : R3) : Prop where
  time : t ∈ FrameRegistration.Raw.main i
  away : D i t x ≤ 0.001
  near : ‖x‖ ≤ 2 * acr 1170 i

variable [Separated p]

namespace Opening

private theorem back [Tropical.Funded i] [SlotSession] [PoseLine] [FitsMain i] (h : Opening i t x)
    (s : Session i) :
    ‖(poseP s t).symm.space x‖ ≤ 3 * rc i ∧ D i t ((poseP s t).symm.space x) ≤ 0.04 := by
  have g := FitsMain.back s h.time
  refine ⟨(g.radius (h.near.trans (by bank []))).trans (by bank [h.near]), ?_⟩
  linarith only [h.away, (abs_le.mp (g.mask x)).2]

variable [Stamped i]

private theorem ring (ht : t ∈ FrameRegistration.Raw.main i)
    (hx₁ : acr 1170 i ≤ ‖x‖) (hx₂ : ‖x‖ ≤ 2 * acr 1170 i) : Opening i t x := by
  refine ⟨ht, le_of_not_gt (fun hc => ?_), hx₂⟩
  have := Stamped.d.small ⟨ht.1, ht.2.le⟩ hc.le
  exact not_lt_of_ge (hx₁.trans this) (scalePower_lt (by separate) i)

private theorem pocket (ht : t ∈ FrameRegistration.Raw.cavity i)
    (hx : 0.002 ≤ E i t x) : Opening i t x :=
  have h : t ∈ pockets i := ⟨ht.1, ht.2.le⟩
  have e : 0.001 ≤ E i t x := le_trans (by norm_num) hx
  ⟨is_main (Act.stay_era ht), le_of_not_gt (fun d => (Stamped.separate h d.le).not_ge e),
    (Stamped.e.small h e).trans <|
      (scalePower_mono
        (by separate) i).trans (le_mul_of_one_le_left (scalePower_pos ..).le one_le_two)⟩

end Opening

end

section

variable [Scale] [p : Params] [Calendar] [SlotSession] [PoseLine] {i a j : ℕ}

variable [Swept] [Camera] [MinusFeed] [TripFeed] [MainFeed] [Covered i]
variable {s : Session i}

private theorem snap_stay (hs : Trial s) (ha : 0 < a) (hj : j ≤ K i) :
    (snap s a j).q = posedMain s .post (time i a j) :=
  Covered.read hs (show Act.At i a j .stay from ⟨ha, Nat.zero_le j, hj⟩)

end

/-! ### Main proxy -/

private theorem matching (P F : Frame) (m : ℝ) (z : R3)
    (hl : P.l = F.l * m) (hr : P.R = F.R) (hc : P.c = F.space z) (v : R3 → R3) :
    F.symm.pull (fun y => m • v (m⁻¹ • (y - z))) = m ^ 2 • P.symm.pull v := by
  have hm : m ≠ 0 := right_ne_zero_of_mul (hl ▸ P.ne)
  funext x
  obtain ⟨y, rfl⟩ : ∃ y, x = P.space y := ⟨_, (P.space_space_symm x).symm⟩
  have place : P.space y = F.space (z + m • y) := by
    rw [Frame.space_add, map_smul, ← mul_smul, ← hl, ← hr, ← hc]
    rfl
  rw [Pi.smul_apply, Frame.pull_symm_space, place, Frame.pull_symm_space, add_sub_cancel_left,
    inv_smul_smul₀ hm, map_smul, hr, hl, ← mul_smul, ← mul_smul]
  congr 1
  rw [mul_inv]
  field_simp

section

variable [Scale] [p : Params] [Calendar] [SlotSession] [PoseLine]
variable {i a j : ℕ} {s : Session i} {t τ : ℝ}

omit [SlotSession] [PoseLine] in
private theorem Windowed.shift {leg : Set ℝ} {f : RawFax i} (h : Windowed i leg f)
    (ha : a ≤ maxAge) (ht : τ ∈ slice i a j) {x b : R3}
    (base : ‖b - f (time i a j) x‖ ≤ chilly 0.01 i) :
    ‖b - f τ x‖ ≤ chilly 0.01 i + chilly 0.05 i :=
  (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add base
    (by rw [norm_sub_rev]; exact h.osc ha ht x))

variable [Swept] [Almanac] [MainFeed] [Lighthouse] [MainFeed.Peep i]

private theorem before (hs : Trial s) (h : τ < 0.13) :
    proxyMain s t τ = 0 := by
  have := (MainFeed.Peep.proxy hs).off τ (fun ht => h.not_ge ht.1)
  funext x
  simp [proxyMain, Frame.pull, this]

variable [Separated p] [Tropical.Funded i] [FitsMain i] [Camera] [MinusFeed] [TripFeed] [Covered i]
variable [Width] [Intake] [FrameRegistration.Score] [Helm.Pinpoint]

private theorem slot (g : PoseLine.Given i) (hs : Trial s) (ha : a ≤ maxAge)
    (ht : τ ∈ slice i a j) {k : Take} (hk : time i a j ∈ Ico k.mainStart (k.mainStop i))
    {x : R3} (op : Opening i (time i a j) x) :
    ‖biotSavart 0 (posedMain s k (time i a j)) x -
      proxyMain s (time i a j) τ x‖ ≤ chilly 0.006 i := by
  obtain ⟨hm, hl, hr, hc⟩ := (g.geared s).axis op.time
  rw [Covered.posed]
  dsimp only [proxyMain, poseM, poseP]
  rw [hm, matching _ _ _ _ hl hr hc, Pi.smul_apply, Pi.smul_apply, ← smul_sub,
    ← Pi.sub_apply, ← Frame.pull_sub, norm_smul_of_nonneg (sq_nonneg _), Frame.norm_pull,
    Pi.sub_apply]
  obtain ⟨hx, hd⟩ := op.back s
  have hp := (MainFeed.Peep.proxy hs).shift ha ht
    (MainFeed.Peep.view hs hk hx (hd.trans (by norm_num))).norm_le
  have lm := (FitsMain.back s op.time).length
  have rate := FitsMain.rate s
  bank [hp, lm.1, lm.2, rate.1, rate.2]

end

/-! ### Passing between the side proxies -/

section
variable [Scale] [p : Params] [Calendar] [SlotSession] [Swept]
variable [Width] [MinusFeed] [TripFeed] [Arrival] [Departure] [Midpoint] [Post]
variable {i : ℕ} [MinusFeed.Peep i] [TripFeed.Peep i]
variable {s : Session i} {τ : ℝ}

private theorem side_schedule (hs : Trial s) (τ : ℝ) :
    (τ ∈ Ico 0.02 0.055 → sideFax s τ = Departure.proxy s τ) ∧
    (∀ k : Passage, τ ∈ Ico k.start k.stop → sideFax s τ = TripFeed.broadcast s k τ) ∧
    (1 ≤ τ → sideFax s τ = 0) := by
  have split : sideFax s τ = Departure.proxy s τ + TripFeed.broadcast s .dock τ +
      TripFeed.broadcast s .sail τ + TripFeed.broadcast s .issue τ := rfl
  rw [split]
  have wm := MinusFeed.Peep.proxy hs
  have wd := TripFeed.Peep.proxy hs .dock
  have ws := TripFeed.Peep.proxy hs .sail
  have wi := TripFeed.Peep.proxy hs .issue
  have d (h : 0.02 ≤ τ) := wd.off τ (fun hh => h.not_gt hh.2)
  have m (h : 0.055 ≤ τ) := wm.off τ (fun hh => h.not_gt hh.2)
  have e (h : τ < 0.055) := ws.off τ (fun hh => h.not_ge hh.1)
  have f (h : τ < 0.13) := wi.off τ (fun hh => h.not_ge hh.1)
  have g (h : 0.13 ≤ τ) := ws.off τ (fun hh => h.not_gt hh.2)
  have a : (0.02 : ℝ) ≤ 0.055 := by norm_num
  have b : (0.055 : ℝ) ≤ 0.13 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [d h.1, e h.2, f (h.2.trans_le b), add_zero, add_zero, add_zero]
  · rintro (_ | _ | _) ⟨hl, hr⟩
    · rw [wm.off τ (fun hh => hr.not_ge hh.1), e (hr.trans_le a),
        f (hr.trans_le (a.trans b)), zero_add, add_zero, add_zero]
    · rw [m hl, d (a.trans hl), f hr, zero_add, zero_add, add_zero]
    · rw [d ((a.trans b).trans hl), m (b.trans hl), g hl, zero_add, zero_add, zero_add]
  · intro h
    have hl : 0.13 ≤ τ := le_trans (by norm_num) h
    rw [d ((a.trans b).trans hl), m (b.trans hl), g hl, wi.off τ (fun hh => h.not_gt hh.2),
      zero_add, zero_add, zero_add]

/-! ### Combining views -/

variable [KernelTheory] [PoseLine] [Camera] [Almanac] [MainFeed] [Lighthouse]
variable [Separated p] [Tropical.Funded i] [Stamped i] [Covered i] [FitsMain i] [MainFeed.Peep i]
variable [Intake] [Helm.Pinpoint] [FrameRegistration.Score]

private theorem peek (g : PoseLine.Given i) {a j : ℕ} (hs : Trial s)
    (ha : a ≤ maxAge) (hj : Positive i j) {r : Act} (hr : Act.During i a j r) :
    PeekAt s a j := by
  have body : (snap s a j).body = biotSavart 0 (r.scene s (time i a j)) :=
    congrArg (biotSavart 0) (Covered.read hs hr.start)
  refine ⟨?_, ?_, ?_⟩
  · rw [body]
    have h := Covered.stored hs hr.start.time_mem
    exact (contDiff_biotSavart h.smooth (.inr h.compact)).continuous
  · intro τ x ht hx₁ hx₂
    rw [body]
    have now := hr.subset (slice_left hj)
    have there := hr.subset ht
    have hx : ‖x‖ ∈ Icc (acr 1169 i) (2 * rc i) :=
      ⟨le_trans (by bank []) hx₁, hx₂.trans (by bank [])⟩
    obtain ⟨hold, trip, stay⟩ := side_schedule hs τ
    have widen : chilly 0.006 i ≤ chilly 0.004 i := by bank []
    have slip : chilly 0.01 i + chilly 0.05 i ≤ chilly 0.006 i := by bank []
    have peep (k : Passage) (h : time i a j ∈ Ico k.start k.stop)
        (h' : τ ∈ Ico k.start k.stop) :
        ‖biotSavart 0 (tripQ s k (time i a j)) x - sideFax s τ x‖ ≤ chilly 0.006 i := by
      rw [trip k h']
      exact ((TripFeed.Peep.proxy hs k).shift ha ht
        (TripFeed.Peep.view hs k _ h x hx)).trans slip
    cases r with
    | dock =>
      have t : τ < 0.02 := there.2
      rw [before hs (t.trans (by norm_num)), Pi.zero_apply, zero_add]
      exact (peep .dock now there).trans widen
    | sail =>
      rw [before hs there.2, Pi.zero_apply, zero_add]
      exact (peep .sail now there).trans widen
    | hold k =>
      have t := hold_time there
      rw [before hs (t.2.trans (by norm_num)), Pi.zero_apply, zero_add, hold t]
      exact ((MinusFeed.Peep.proxy hs).shift ha ht
        (MinusFeed.Peep.view hs k _ now x hx)).trans (slip.trans widen)
    | duet k =>
      obtain ⟨m, p⟩ := Act.duet_era now
      have p' := (Act.duet_era there).2
      have main := slot g hs ha ht m
        (Opening.ring (is_main (Take.main_time m)) hx₁ hx₂)
      rw [Covered.both hs hr.start.time_mem, Pi.add_apply, add_sub_add_comm]
      exact (norm_add_le_of_le main (peep .issue p p')).trans (by bank [])
    | stay =>
      have m := Act.stay_era now
      have main := slot g hs ha ht (k := .post) m (Opening.ring (is_main m) hx₁ hx₂)
      rw [stay there.1]
      change ‖_ - (_ + (0 : R3))‖ ≤ _
      rw [add_zero]
      exact main.trans widen
  · intro τ y ht hpos hy
    dsimp only [Spot.body]
    rw [snap_stay hs hpos hj.lt.le]
    have t := Lens.time_cavity (i := i) (j := j) (.inl hpos)
    have hp := Eyelet.tap ⟨t.1, t.2.le⟩ (Lens.instant_position g s t)
      (hy.trans (by bank []))
    exact (slot g hs ha ht (k := .post) (Act.stay_era t)
      (Opening.pocket t (le_trans (by norm_num) hp))).trans (by bank [])

end

section

variable [Scale] [p : Params] [Calendar] {i : ℕ}

/-! ## At knots and instantaneous actions -/

section
omit [Calendar]
variable [Almanac] [Reserves i] [Stamped i]

public theorem assignment_size {x} (hx : x ∈ (assist i).band) :
    ‖x‖ ≤ acr 1062 i :=
  have ht := marker_time i
  Stamped.d.small ⟨ht.1, ht.2.le⟩ (le_trans (by norm_num) (Reserves.main hx))

variable [Separated p] [Tropical.Funded i] [SlotSession] [PoseLine] [FitsMain i]

public theorem assignment_space (s : SlotSession.Session i) :
    MapsTo (poseP s 0.18).symm.space (assist i).band (closedBall 0 (acr 1065 i)) := by
  intro x hx
  have xn := assignment_size hx
  have back := FitsMain.back s (marker_time i)
  exact mem_closedBall_zero_iff.mpr
    ((back.radius (xn.trans (by bank []))).trans (by bank [xn]))

end

section
variable [SlotSession] [Swept] [PoseLine] [Camera] [MainFeed] [MinusFeed] [TripFeed] [Covered i]
variable {s : Session i}

private theorem left_end (hs : Trial s) (r : Act) (h : r.Year 0) :
    (snap s 0 (r.first i)).q = r.scene s r.start := by
  rw [← (h.matches i).1]
  exact Covered.read hs ⟨h, le_rfl, (r.order i).le⟩

private theorem right_end (hs : Trial s) (r : Act) (h : r.Year 0) :
    (snap s 0 (r.last i)).q = r.scene s (r.stop i) := by
  rw [← (h.matches i).2]
  exact Covered.read hs ⟨h, (r.order i).le, le_rfl⟩

public theorem donation_at (hs : Trial s) :
    (snap s 0 (dona i)).q = minusQ s .pre 0.027 :=
  right_end hs (.hold .pre) rfl

private theorem assign_at (hs : Trial s) :
    (snap s 0 (assign i)).q = posedMain s .pre 0.18 + tripQ s .issue 0.18 :=
  right_end hs (.duet .pre) rfl

private theorem send_at (hs : Trial s) :
    (snap s 0 (K i)).q = posedMain s .post 1 + tripQ s .issue 1 :=
  right_end hs (.duet .post) rfl

/-! The whole marker band remains inside the regional Hölder bill;
the side cargo has precisely vacated this region. -/

variable [Almanac] [TripFeed.Good i] [Reserves i]

public theorem assignment_germ (hs : Swept.Trial s) :
    ∀ x ∈ (assist i).band, (snap s 0 (assign i)).q =ᶠ[nhds x] posedMain s .pre 0.18 := by
  rw [assign_at hs]
  intro x hx
  have gap := TripFeed.Good.clear hs 0.18 ⟨by norm_num, by norm_num⟩ x
    (le_trans (by norm_num) (Reserves.main hx))
  filter_upwards [gap] with y hy
  rw [Pi.add_apply, hy, Pi.zero_apply, add_zero]

variable [Separated p] [Tropical.Funded i] [FitsMain i] [Stamped i] [MainFeed.Good i]

private theorem signable (hs : Trial s) :
    HolderJetOn m 0.5 1 (snap s 0 (assign i)).q (assist i).band (high 948 i) := by
  let F := (poseP s 0.18).symm
  have ht := marker_time i
  have back : Handy i 0.18 F := FitsMain.back s ht
  have maps := assignment_space s
  have hv : HolderJetOn m 0.5 1 (posedMain s .pre 0.18) (assist i).band (high 948 i) := by
    unfold posedMain Ribbon.Seat.push
    rw [Frame.seat_home]
    have hn : ‖F.l • F.R‖ * 1 ≤ 2 * 1 := mul_le_mul_of_nonneg_right back.seat.lin zero_le_one
    have b := (MainFeed.Good.marker hs).scale (by norm_num) (show (1 : ℝ) ≤ 2 by norm_num)
    have c := b.pull (F.l • F.R) (a := F.c) (by norm_num) (by norm_num) hn maps
    refine ((c.const_smul (poseM s ^ 2)).map (poseP s 0.18).seat.coeff).weaken ?_
    bank [(FitsMain.there s ht).seat.coeff, (FitsMain.rate s).1, (FitsMain.rate s).2]
  exact hv.congr (assignment_germ hs)

end

/-! Hollow pocket (surviving ages); same estimate at issue on
the contribution **excluding** the issuing cargo. -/

section

variable [Separated p] [Tropical.Funded i]
variable [SlotSession] [PoseLine] [Swept] [Almanac] [FitsMain i] [MainFeed] [MainFeed.Good i]
variable {t : ℝ} {x : R3} {s : Session i}

private theorem pocket_tail [Stamped i] (hs : Trial s) (ht : t ∈ FrameRegistration.Raw.cavity i)
    (hx : 0.002 ≤ E i t x) :
    ‖posedMain s .post t x‖ ≤ chilly 0.009 i := by
  have op := Opening.pocket ht hx
  have h := MainFeed.Good.tail hs .post t (Act.stay_era ht) _ (op.back s).2
  have r := FitsMain.rate s
  have l := (FitsMain.back s op.time).length
  rw [posedMain, Frame.seat_push, Frame.norm_vort, Pi.smul_apply,
    norm_smul_of_nonneg (sq_nonneg _)]
  bank [h, r.1, r.2, l.1, l.2]

end

/-! Act through the joins: no need to estimate age recovery
for charging these jumps. -/

section

variable [Separated p] [Tropical.Funded i]
wvariable Programs
variable [Almanac] [FitsMain i] [Stamped i] [Reserves i] [Markers]
variable [MinusFeed] [MainFeed] [TripFeed] [Covered i]
variable [MinusFeed.Good i] [MainFeed.Good i] [TripFeed.Good i]
variable [Width] [MemoryGeometry.Roster] [Intake] [Arrival] [Departure]
  [Midpoint] [Post] [Helm.Pinpoint] [FrameRegistration.Score]
variable [MinusFeed.Sewn i] [MainFeed.Sewn i] [TripFeed.Sewn i]

private theorem account (poses : PoseLine.Given i) : Snapshots i where
  store := by
    intro a j s h
    obtain ⟨r, hr, rfl⟩ := h.play
    have right := Act.at_right (a := a) h.knot
    change PhysicalCascade.Stored i (source r a j)
    rw [Covered.read hr right]
    exact Covered.stored hr right.time_mem
  tail := by
    intro a j s x h ha hx
    obtain ⟨r, hr, rfl⟩ := h.play
    rw [snap_stay hr ha h.knot]
    exact pocket_tail hr (Lens.time_cavity (.inl ha)) hx
  armed := by
    intro a j s hs
    obtain ⟨r, hr, rfl⟩ := hs.play
    exact Lens.armed poses _ hs.age
  march := by
    intro a j f hf
    obtain ⟨r, hr, rfl⟩ := Programs.paid.mp hf.paid
    exact fun ha _ => Lens.march poses _ ha
  seam := by
    intro a f hf
    obtain ⟨r, hr, rfl⟩ := Programs.paid.mp hf
    exact fun _ => Lens.seam _ _
  minus := by
    intro f b hf hb
    obtain ⟨s, hs, rfl⟩ := Programs.paid.mp hf
    dsimp only [movie]
    rw [donation_at hs]
    exact MinusFeed.Good.marker hs b hb
  main := by
    intro f hf
    obtain ⟨s, hs, rfl⟩ := Programs.paid.mp hf
    exact signable hs
  donation := by
    intro f hf x
    obtain ⟨s, hs, rfl⟩ := Programs.paid.mp hf
    have h : (snap s 0 (dona i + 1)).q = minusQ s .post 0.027 :=
      left_end hs (.hold .post) rfl
    dsimp only [movie]
    rw [h, donation_at hs]
    exact MinusFeed.Sewn.donate hs x
  assign_jump := by
    intro f hf
    obtain ⟨s, hs, rfl⟩ := Programs.paid.mp hf
    have h : (snap s 0 (assign i + 1)).q = posedMain s .post 0.18 + tripQ s .issue 0.18 :=
      left_end hs (.duet .post) rfl
    have hm : poseM s ≠ 0 := (lt_of_lt_of_le (by norm_num) (FitsMain.rate s).1).ne'
    dsimp only [movie]
    rw [h, assign_at hs, add_sub_add_right_eq_sub, posedMain, posedMain,
      ← Ribbon.Seat.push_sub, ← smul_sub, MainFeed.Sewn.assignment hs,
      smul_inv_smul₀ (pow_ne_zero 2 hm), Ribbon.Seat.push_pull]
    rfl
  abandon := by
    intro f hf x
    obtain ⟨s, hs, rfl⟩ := Programs.paid.mp hf
    have h : (snap s 0 (leave i)).q = minusQ s .post 0.055 :=
      right_end hs (.hold .post) rfl
    have h' : (snap s 0 (leave i + 1)).q = tripQ s .sail 0.055 :=
      left_end hs .sail rfl
    dsimp only [movie]
    rw [h', h, TripFeed.Sewn.sail hs]
    exact MinusFeed.Sewn.abandon hs x
  unchanged := by
    intro a j f hf ha hj hn
    obtain ⟨s, hs, rfl⟩ := Programs.paid.mp hf.paid
    dsimp only [movie]
    rw [snap_stay hs ha hj, snap_stay hs ha hj.le, time_next hn]
  survive := by
    intro a f x hf _ hx
    obtain ⟨s, hs, rfl⟩ := Programs.paid.mp hf
    dsimp only [movie]
    rw [snap_stay hs (Nat.succ_pos a) (Nat.zero_le _), ← time_seam]
    rcases a.eq_zero_or_pos with rfl | ha
    · rw [time_issue] at hx
      rw [send_at hs, time_issue, Pi.add_apply, TripFeed.Good.drop hs x hx, add_zero]
    · rw [snap_stay hs ha le_rfl]

end

/-! ## Reference agreement on every act

Compare to the castle wind in slot coordinates, rather than the copy
in posed main coordinates.
-/

section

open Cage

variable [Separated p] [Tropical.Funded i]
variable [SlotSession] [Swept] [PoseLine] [Camera]
variable [MinusFeed] [MainFeed] [TripFeed] [Covered i]
variable [Castle] [ChamberPackets.ReelClock] [Almanac] [FitsMain i]
variable [MainFeed.Mild i]

private theorem outlook (bill : Castle.Bill i) {s : Session i} (hs : Trial s)
    {k : Take} {t : ℝ} (hk : t ∈ Ico k.mainStart (k.mainStop i))
    {x : R3} (hx : ‖x‖ ≤ big 284 i) :
    JetBoundAt 1 1 1 (biotSavart 0 (posedMain s k t) - yRef i t) x (big 297.5 i)⁻¹ := by
  have ref : JetBoundOn 2 1 1 (yRef i t) univ (vpow 0.0001 i) :=
    (yRef_jet (bill.jet_wind t)).weaken (by bank [])
  -- First compare the reference with itself viewed through the pose.
  have ht := is_main (Take.main_time hk)
  let F := (poseP s t).symm
  have back : Handy i t F := FitsMain.back s ht
  have len : F.l ≤ big 286 i := back.length.2.trans (by bank [])
  have one : Frame.refl.l ≤ big 286 i := by simp; bank []
  have a := back.aligned
  have inv : Tracking F.still Frame.refl.still (vpow 0.099 i)⁻¹ :=
    ⟨⟨a.scale, a.axes, a.center⟩, by simp; bank []⟩
  have move := Lens.displacement inv (by bank []) len one (by simp; bank [])
    (hx.trans (by bank [])) ref convex_univ (mapsTo_univ ..) (mapsTo_univ ..)
  rw [Frame.vel_still, Frame.vel_still, Frame.pull_refl] at move
  -- Feed comparison at the source, seen through the same pose.
  have chamber := (MainFeed.Mild.cell hs k t hk (F.space x) trivial).scale
    (by norm_num : (1 : ℝ) ≤ 2)
  have view := F.jet_pull (r := 1) (chamber.shrink
    (mul_le_mul_of_nonneg_right (back.length.2.trans (by norm_num)) zero_le_one))
  rw [Frame.pull_sub] at view
  have h := view.add move
  simp only [F, Pi.sub_apply, sub_add_sub_cancel] at h
  -- Finally, multiplier (near 1).
  rw [Covered.posed]
  have split (b r : Flow) (a : ℝ) : a • b - r = a • (b - r) + (a - 1) • r := by
    rw [smul_sub, sub_smul, one_smul, sub_add_sub_cancel]
  rw [split]
  refine ((h.const_smul (poseM s ^ 2)).add
    (((ref x trivial).order (by decide)).const_smul (poseM s ^ 2 - 1))).weaken ?_
  have sq : poseM s ^ 2 - 1 = (poseM s + 1) * (poseM s - 1) := by ring
  rw [sq, norm_mul]
  have r := FitsMain.rate s
  bank [F.pos, back.length.2, r.1, r.2, FitsMain.rate_near s]

wvariable Programs
variable [MinusFeed.Mild i] [TripFeed.Mild i]

private theorem scenery (bill : Castle.Bill i) : Relief i := by
  constructor
  intro a j d x seen hj hx
  obtain ⟨s, hs, rfl⟩ := seen.play
  obtain ⟨r, hr⟩ : ∃ r, Act.During i a j r := ⟨_, Act.during_right hj⟩
  change JetBoundAt _ _ _ (biotSavart 0 (source s a j) - _) _ _
  rw [Covered.read hs hr.start]
  have early (h : time i a j < 0.13) : yRef i (time i a j) = 0 :=
    ite_eq_right (fun c => h.not_ge c.1)
  have ht := hr.subset (slice_left hj)
  have cost : (big 298 i)⁻¹ ≤ (big 297 i)⁻¹ := by bank []
  cases r with
  | dock =>
    have t : time i a j < 0.02 := ht.2
    rw [early (t.trans (by norm_num)), sub_zero]
    exact (TripFeed.Mild.cell hs .dock _ ht x trivial).weaken cost
  | sail =>
    rw [early ht.2, sub_zero]
    exact (TripFeed.Mild.cell hs .sail _ ht x trivial).weaken cost
  | hold k =>
    rw [early ((hold_time ht).2.trans (by norm_num)), sub_zero]
    exact (MinusFeed.Mild.cell hs k _ ht x trivial).weaken cost
  | stay =>
    exact (outlook bill hs (k := .post) (Act.stay_era ht) hx).weaken (by bank [])
  | duet k =>
    obtain ⟨m, q⟩ := Act.duet_era ht
    have b := outlook bill hs m hx
    have c := TripFeed.Mild.cell hs .issue _ q x trivial
    rw [Covered.both hs hr.start.time_mem, add_sub_right_comm]
    exact (b.add c).weaken (by bank [])

end

end

/-! ## Recording -/

public theorem recording [KernelTheory] :
    WStep
      (Classic Moored PoseLine.Charged
        MinusFeed.Clear MainFeed.Clear TripFeed.Clear Cage.Fortified)
      (Camera Cinema Programs Screened Visible Recorded Sighted : PortObservation.Peek) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  -- The camera uses the right scene; our films are those on trials.
  let cam : Camera := ⟨fun {i} s a j => (Act.right i a j).scene s (time i a j)⟩
  let films : Cinema := ⟨fun i f => ∃ s : Session i, Trial s ∧ movie s = f⟩
  have prog : Programs := ⟨.rfl⟩
  suffices h : Ev i, Covered i ∧ Photographed i ∧ Snapshots i ∧ Relief i ∧
      ∀ {s : Session i} {a j}, Trial s → a ≤ maxAge → Positive i j → PeekAt s a j by
    simp only [eventually_and] at h
    obtain ⟨u, v, r, w, t⟩ := h
    exact ⟨cam, films, prog, ⟨u⟩, ⟨v⟩, ⟨r⟩, ⟨w⟩, ⟨t⟩⟩
  filter_upwards [eventually_funded, Classic.good, Moored.good,
    PoseLine.Charged.good, MinusFeed.Clear.good, MainFeed.Clear.good,
    TripFeed.Clear.good, Cage.Fortified.bill] with
    i _ _ _ pose ⟨_, _, _, _⟩ ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ bill
  have := placing pose
  suffices scene : Covered i by
    have vis := photo pose
    exact ⟨scene, vis, account pose, scenery bill,
      fun hs ha hj => peek pose hs ha hj (Act.during_right hj)⟩
  -- Left to justify the choice of scene. In particular both views
  -- at a shared knot have to be valid.
  refine ⟨?_, fun hs ht => stock hs ht, fun hs ht => both hs ht, ?_⟩
  · intro s a j r hs hr
    refine hr.agree (fun r => r.scene s (time i a j)) ?_ ?_
    · rintro rfl rfl
      rw [time_arr]
      exact (MinusFeed.Sewn.open_slot hs).trans (TripFeed.Sewn.dock hs).symm
    · rintro rfl rfl
      rw [time_land]
      unfold Act.scene
      dsimp only
      rw [TripFeed.Sewn.land hs, posedMain, MainFeed.Sewn.open_slot hs]
  · intro s k t
    rw [posedMain, Frame.seat_push, Frame.bs_vort, biotSavart_smul]
    funext x
    simp only [Frame.pull, Pi.smul_apply, map_smul]
    exact smul_comm ..

section

variable [Scale] [p : Params] [Calendar] {i : ℕ}

/-!
## Display on a session trial

Seams and preload (higher storage from blank data; in case of
inheritance at birth, need a *preceding* blank slot).
-/

private theorem cavity_issue (i) : time i 0 (K i) ∈ FrameRegistration.Raw.cavity i :=
  Lens.time_cavity (.inr rfl)

variable [SlotSession] [Swept] [Width] [MemoryGeometry.Roster]
variable [Intake] [Post] [PoseLine] [Arrival] [Departure] [Midpoint]
variable [MinusFeed] [MainFeed] [TripFeed] [Camera] [Covered i] [TripFeed.Sewn i]

private theorem born {s r : Session i} (hs : Trial s) (hr : Trial r) (hp : Posted s r) :
    (snap r 0 0).q = (instant s 0 (K i)).vort (tripQ s .issue 1) := by
  change source r 0 0 = _
  have h : Act.At i 0 0 .dock := ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  rw [Covered.read hr h, time_origin, instant, time_issue]
  exact TripFeed.Sewn.issue hs hr hp

/-- Across an issue the surviving report of the parent plus the newborn
report (converting units) give back exactly the pre-issue report. -/
public theorem relay [Command] {s r : SlotSession.Session i} (hs : Swept.Trial s) (hr : Swept.Trial r) (hp : Posted s r) :
    relayed i (movie s) (movie r) := by
  dsimp only [relayed, movie]
  rw [← Frame.vort_still, snap_still s (.inr rfl), Frame.vort_still,
    born hs hr hp, send_at hs, snap_stay hs (Nat.succ_pos _) (Nat.zero_le _),
    ← time_seam, time_issue, add_sub_cancel_left]

variable [Almanac] [FitsMain i] [Helm.Pinpoint] [FrameRegistration.Score] [Photographed i]
variable [Separated p] [Tropical.Funded i]

private theorem extra_snap (g : PoseLine.Given i)
    (trip : Extra i (tripQ (padRun i) .issue 1))
    (main : ∀ t ∈ FrameRegistration.Raw.cavity i, Extra i (mainQ (padRun i) .post t))
    {s : Session i} (hs : Trial s) {a} (hm : Morning s a) :
    JetBoundOn (m + 10) 1 1 (snap s a 0).q univ (high 948 i) := by
  intro x _
  rcases a.eq_zero_or_pos with rfl | ha
  · rw [Morning, ite_eq_left rfl] at hm
    let F := instant (padRun i) 0 (K i)
    have l : F.l ≤ 1 :=
      (Eyelet.length (Lens.instant_position g (padRun i)
        (cavity_issue i))).2.trans (by bank [])
    have split (v) : F.vort v = F.l • F.pull v := by
      funext y
      rw [Frame.vort, pow_two, mul_smul]
      rfl
    rw [born (Swept.pad i) hs hm, split]
    refine ((F.jet_pull (r := 1) ((trip _ trivial).shrink (by simpa))).const_smul F.l).weaken ?_
    bank [F.pos, l]
  · rw [Morning, ite_eq_right ha.ne'] at hm
    have eq : (snap s a 0).q = (snap (padRun i) a 0).q := Photographed.same hs (Swept.pad i) hm
    rw [eq, snap_stay (Swept.pad i) ha (Nat.zero_le _)]
    have ht := Lens.time_cavity (i := i) (j := 0) (.inl ha)
    have h := FitsMain.there (padRun i) (is_main (Act.stay_era ht))
    unfold posedMain
    refine (h.seat.push_jet zero_le_one
      ((main _ ht _ trivial).const_smul (poseM (padRun i) ^ 2))).weaken ?_
    have r := FitsMain.rate (padRun i)
    bank [r.1, r.2]

end

public theorem display :
    WStep
      (Rolled Classic Screened Visible PoseLine.Charged
        MainFeed.Clear TripFeed.Clear Command)
      (: Mesh.Displays) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  filter_upwards [eventually_funded, Classic.good, Screened.good,
    Visible.good, PoseLine.Charged.good, MainFeed.Clear.good, TripFeed.Clear.good] with
    i _ _ _ _ pose ⟨_, _, _, _, main⟩ ⟨_, _, _, _, trip⟩
  have := placing pose
  exact
    { causal := PortObservation.Lens.causal pose
      adjacent := PortObservation.Lens.edge pose _ _
      issue := relay
      extra hs := extra_snap pose trip main hs }

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
