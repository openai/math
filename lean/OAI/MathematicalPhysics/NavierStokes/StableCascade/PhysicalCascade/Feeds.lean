module

public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Atlas
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Castle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Coverage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.Station
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.Purse

/-!
# Body feeds and through-time assembly

Used to make snapshot and through-slice films. Travel (Trip), minus
chamber (Minus), main chamber (Main). Then we'll pose and add as
needed; first each **in isolation**. Closed times at cuts: may need
values from both sides. No need to pay at the slot horizon (even when
using clocks or nominal seals through the horizon); velocity receipts
on half-open intervals.

Bills per feed:

* Good: regularity for snapshots, strict-prefix dependence at knots.
  Even if one needs the whole trajectory to formulate the source!
* Sewn: stitch through corners (joins and issue, jump sizes). Main in
  chamber units; elsewhere slot units. No carryover of old pose
  derivatives on seams.
* Peep: through-aperture comparison to wire proxy on half-open legs;
  proxy zero outside support, with oscillation control on slices.
* Mild: velocity/smallness comparison (main chamber:
  compare to yRef; other legs: absolute smallness).
* Also high jets for preload from a dedicated session (`padRun`):
  trip at terminal issue; main at positive-year launch times.

Then:

* Assembly (scene): add and pose vorticities according to the act.
* Film coverage: record playback on trial sessions.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Set
variable [Scale] [p : Params]

open Mesh Calendar
open scoped FastVector

section

/-! ## Source data -/

/-- High regularity at special corners. -/
def Extra (i : ℕ) (q : Flow) : Prop :=
  JetBoundOn (m + 10) 1 1 q univ (high 947.9 i)

/-- Common source fee for all feeds. -/
abbrev Billed (i : ℕ) (q : Flow) :=
  BodyBounds q (0.8 * acr 1067 i) (high 947.9 i) (vpow 0.000001 i)

variable [SlotSession]

/-- Minus-chamber report; slot coordinates as is. -/
class MinusFeed where
  minusQ : ∀ {i}, Session i → Take → ℝ → Flow

/-- Main intrinsic chamber report; reported before the pose factor
(`poseM` squared, not `PhysicalCascade.m` squared). -/
class MainFeed where
  mainQ : ∀ {i}, Session i → Take → ℝ → Flow

/-- Trip contribution in raw coordinates, includes cell poses and
normalizations; on Sail includes both parties. -/
class TripFeed where
  tripQ : ∀ {i}, Session i → Passage → ℝ → Flow

export MinusFeed (minusQ)
export MainFeed (mainQ)
export TripFeed (tripQ)

/-!
## Main posing budget through chamber eligibility

A single stamp budget for pose clearance. Even for hardware velocity filters
applied without matching chamber stage. Times here are not just knots.
-/

section
omit [SlotSession] p

theorem marker_time (i) : 0.18 ∈ FrameRegistration.Raw.main i :=
  ⟨by norm_num, lt_trans (by norm_num) (Age.R.good i).one_lt_last⟩

theorem is_main {i} {k : Take} {t} (ht : t ∈ k.main i) : t ∈ FrameRegistration.Raw.main i := by
  cases k
  · exact ⟨ht.1, ht.2.trans_lt (marker_time i).2⟩
  · exact ⟨le_trans (by norm_num) ht.1, ht.2⟩

end

section
variable [PoseLine]

abbrev poseM {i} (s : Session i) := FrameRegistration.Raw.m (PoseLine.bundle s)
abbrev poseP {i} (s : Session i) := FrameRegistration.Raw.P (PoseLine.bundle s)

variable [Almanac]

structure Handy (i : ℕ) (t : ℝ) (P : Frame) : Prop where
  seat : P.seat.Bounds 2
  length : P.l ∈ Icc 0.99 1.01
  aligned : Aligned P .refl (vpow 0.099 i)⁻¹
  move {x} : ‖x‖ ≤ big 284 i → ‖P.space x - x‖ ≤ (vpow 0.09 i)⁻¹
  mask (x) : |D i t (P.space x) - D i t x| ≤ 0.001

class FitsMain (i : ℕ) : Prop where
  rate (s : Session i) : poseM s ∈ Icc 0.99 1.01
  rate_near (s : Session i) : |poseM s - 1| ≤ (vpow 0.1 i)⁻¹
  there (s : Session i) {t} : t ∈ FrameRegistration.Raw.main i → Handy i t (poseP s t)
  back (s : Session i) {t} : t ∈ FrameRegistration.Raw.main i → Handy i t (poseP s t).symm

end

section
variable {i : ℕ} [Separated p] [Tropical.Funded i] {t : ℝ}

omit [SlotSession] in
private theorem rate {r : ℝ} (hr : |r - 1| ≤ (vpow 0.099 i)⁻¹) : r ∈ Icc 0.99 1.01 := by
  have := abs_le.mp (show |r - 1| ≤ 0.01 from hr.trans (by bank []))
  constructor <;> linarith only [this]

variable [Almanac] [Stamped i]

omit [SlotSession] in
private theorem handy {F : Frame} (ht : t ∈ FrameRegistration.Raw.main i)
    (h : Aligned F .refl (vpow 0.099 i)⁻¹) : Handy i t F := by
  have hc : ‖F.c‖ ≤ (vpow 0.099 i)⁻¹ := by simpa using h.center
  have hl := rate h.scale
  have move {x} (hx : ‖x‖ ≤ big 284 i) : ‖F.space x - x‖ ≤ (vpow 0.09 i)⁻¹ := by
    have hs := h.space x
    rw [Frame.space_refl, Frame.l_refl] at hs
    exact hs.trans (by bank [hx])
  refine ⟨F.seat_bounds (hl.2.trans (by norm_num))
    ((inv_anti₀ (by norm_num) hl.1).trans (by norm_num))
    (hc.trans (by bank [])), hl, h, move, fun x => ?_⟩
  have hw : t ∈ wakes i := ⟨ht.1, ht.2.le⟩
  by_cases hx : ‖x‖ ≤ big 284 i
  · exact (Stamped.d.near hw hw (by rw [sub_self, abs_zero]; bank [])
      ((move hx).trans (by bank []))).trans (Eyelet.pad_le.trans (by norm_num))
  -- Far: both seals low.
  rw [abs_sub_le_iff]
  constructor <;> refine (sub_le_self _ (Stamped.d.range hw).1).trans
      (le_of_not_ge (fun e => hx ?_))
  · rw [← F.space_symm_space x, Eyelet.inverse_gap, dist_eq_norm]
    bank [Stamped.d.small hw e, hc, F.pos, hl.1]
  · exact (Stamped.d.small hw e).trans (by bank [])

variable [Width] [Intake] [PoseLine] [Calendar] [Helm.Pinpoint] [FrameRegistration.Score]

theorem placing (pose : PoseLine.Given i) : FitsMain i := by
  have small := PortObservation.Lens.thin (i := i)
  have mnear (s : Session i) : |poseM s - 1| ≤ (vpow 0.1 i)⁻¹ :=
    (pose.snug s).scale.trans small
  have near (s : Session i) {t} (ht : t ∈ FrameRegistration.Raw.main i) :
      Aligned (poseP s t) .refl (vpow 0.1 i)⁻¹ := by
    have h := (pose.snug s).main ⟨le_trans (by norm_num) ht.1, ht.2⟩
    exact h.mono small
  have tol : (vpow 0.1 i)⁻¹ ≤ (vpow 0.099 i)⁻¹ := by bank []
  refine ⟨fun s => rate ((mnear s).trans tol), mnear,
    fun s _ ht => handy ht ((near s ht).mono tol), ?_⟩
  intro s t ht
  let F := poseP s t
  have h : Aligned F .refl (vpow 0.1 i)⁻¹ := near s ht
  have hl := rate (h.scale.trans tol)
  have inv := Lens.inverse (i := i) h (by bank [F.pos, hl.1]) (by simp; bank []) (by simp; bank [])
  rw [show Frame.refl.symm = .refl from
    Frame.refl.symm.comp_refl.symm.trans Frame.refl.symm_comp_self] at inv
  exact handy ht (inv.mono (by bank []))

end

/-! ## Reference velocity and proxies -/

open Cage ChamberPackets

section
variable [Castle] [ReelClock]

/-- Reference velocity for exterior comparison: castle wind in the
clocked regime; zero before. -/
def yRef (i : ℕ) (t : ℝ) : Flow :=
  if 0.13 ≤ t ∧ ReelClock.a i ≤ t then Castle.wind i t else 0

omit [SlotSession] in
theorem yRef_jet {i t} (h : JetBoundOn 700 1 1 (Castle.wind i t) univ (big 881 i)) :
    JetBoundOn 2 1 1 (yRef i t) univ (big 881 i) := by
  unfold yRef
  split
  · exact h.order (by decide)
  · exact fun _ _ => JetBoundAt.zero.weaken (scalePower_pos ..).le

end

variable [Calendar]

/-- Peep at the proxy. Zero off support; on an arbitrary slice
need oscillation through observation points. -/
structure Windowed (i : ℕ) (leg : Set ℝ) (f : RawFax i) : Prop where
  off : ∀ t ∉ leg, f t = 0
  osc {a j t} : a ≤ maxAge → t ∈ slice i a j →
    ∀ x, ‖f t x - f (time i a j) x‖ ≤ chilly 0.05 i

/-- Peeping the proxy in the aperture annulus. -/
def OuterPeeps {i : ℕ} (f : RawFax i) (q : ℝ → Flow) (leg : Set ℝ) : Prop :=
  ∀ t ∈ leg, ∀ x, ‖x‖ ∈ Icc (acr 1169 i) (2 * rc i) →
    ‖biotSavart 0 (q t) x - f t x‖ ≤ chilly 0.01 i

/-! ## Bills -/

open Helm.Cargo MemoryGeometry
variable [Swept] [Width] [Roster]

namespace MinusFeed
variable [MinusFeed] [Markers] [Arrival] [Departure] [Command]

class Good (i : ℕ) : Prop where
  snapshot {s : Session i} : Trial s →
    ∀ k : Take, ∀ t ∈ k.minus, Billed i (minusQ s k t)
  marker {s : Session i} : Trial s → ∀ b ∈ donors i,
    HolderJetOn m 0.5 1 (minusQ s .pre 0.027) b.band (high 948 i)
  same {s s' : Session i} {j} {k : Take} :
    Trial s → Trial s' → Past s s' 0 j →
    time i 0 j ∈ k.minus → (k = Take.post → dona i < j) →
    minusQ s k (time i 0 j) = minusQ s' k (time i 0 j)

class Sewn (i : ℕ) : Prop where
  open_slot {s : Session i} : Trial s →
    minusQ s .pre 0.02 = accepted i (Arrival.cargo s)
  donate {s : Session i} : Trial s → ∀ x,
    ‖minusQ s .post 0.027 x - minusQ s .pre 0.027 x -
      ∑ b ∈ donors i, donate s b x‖ ≤ receiptErr i
  abandon {s : Session i} : Trial s → ∀ x,
    ‖sent i (Departure.side s) (Departure.direct s) x -
      minusQ s .post 0.055 x‖ ≤ receiptErr i

class Peep (i : ℕ) : Prop where
  proxy {s : Session i} : Trial s →
    Windowed i (Ico 0.02 0.055) (Departure.proxy s)
  view {s : Session i} : Trial s → ∀ k : Take,
    OuterPeeps (Departure.proxy s) (minusQ s k) (Ico k.minusStart k.minusStop)

class Mild (i : ℕ) : Prop where
  cell {s : Session i} : Trial s →
    ∀ k : Take, ∀ t ∈ Ico k.minusStart k.minusStop,
    JetBoundOn 1 1 1 (biotSavart 0 (minusQ s k t)) univ (big 298 i)⁻¹

class Clear : Prop where
  good : Ev i, Good i ∧ Sewn i ∧ Peep i ∧ Mild i

end MinusFeed

namespace MainFeed
variable [MainFeed] [Almanac] [PoseLine] [Lighthouse] [Midpoint] [Command]
variable [Castle] [ReelClock]

class Good (i : ℕ) : Prop where
  snapshot {s : Session i} : Trial s →
    ∀ k : Take, ∀ t ∈ k.main i, Billed i (mainQ s k t)
  tail {s : Session i} : Trial s →
    ∀ k : Take, ∀ t ∈ k.main i, ∀ x, D i t x ≤ 0.04 →
    ‖mainQ s k t x‖ ≤ chilly 0.01 i
  marker {s : Session i} : Trial s →
    HolderJetOn m 0.5 1 (mainQ s .pre 0.18)
      (Metric.closedBall 0 (acr 1065 i)) (high 947.9 i)
  same {s s' : Session i} {a j} {k : Take} :
    Trial s → Trial s' → Past s s' a j →
    time i a j ∈ k.main i → (k = .post → Before 0 (assign i) a j) →
    mainQ s k (time i a j) = mainQ s' k (time i a j)

class Sewn (i : ℕ) : Prop where
  open_slot {s : Session i} : Trial s →
    mainQ s .pre 0.13 = landed i (Midpoint.cargo s)
  assignment {s : Session i} : Trial s →
    mainQ s .post 0.18 - mainQ s .pre 0.18 =
      (poseM s ^ 2)⁻¹ • (poseP s 0.18).seat.pull (grant s)

class Peep (i : ℕ) : Prop where
  proxy {s : Session i} : Trial s →
    Windowed i (Ico 0.13 (lastTime i)) (Lighthouse.proxy s)
  -- Through a wider buffer; need gradient here for posing in a trip.
  view {s : Session i} : Trial s →
    ∀ {k : Take} {t x}, t ∈ Ico k.mainStart (k.mainStop i) →
    ‖x‖ ≤ 3 * rc i → D i t x ≤ 0.08 →
      JetBoundAt 1 1 1 (biotSavart 0 (mainQ s k t) - ⇑(Lighthouse.proxy s t)) x (chilly 0.01 i)

class Mild (i : ℕ) : Prop where
  cell {s : Session i} : Trial s →
    ∀ k : Take, ∀ t ∈ Ico k.mainStart (k.mainStop i),
    JetBoundOn 1 1 1 (biotSavart 0 (mainQ s k t) - yRef i t) univ (big 298 i)⁻¹

class Clear : Prop where
  good : Ev i, Good i ∧ Sewn i ∧ Peep i ∧ Mild i ∧
    ∀ t ∈ Ico 1 (lastTime i), Extra i (mainQ (padRun i) .post t)

end MainFeed

namespace TripFeed
variable [TripFeed] [Almanac] [PoseLine] [Intake] [Arrival] [Departure] [Midpoint] [Post]

class Good (i : ℕ) : Prop where
  snapshot {s : Session i} : Trial s →
    ∀ k : Passage, ∀ t ∈ k.leg, Billed i (tripQ s k t)
  clear {s : Session i} : Trial s → ∀ t ∈ Icc 0.13 1, ∀ x, 0.10 ≤ D i t x →
    tripQ s .issue t =ᶠ[nhds x] 0
  drop {s : Session i} : Trial s → ∀ x, E i 1 x ≤ 0.95 → tripQ s .issue 1 x = 0
  same {s s' : Session i} {j} {k : Passage} :
    Trial s → Trial s' → Past s s' 0 j →
    time i 0 j ∈ k.leg → (k = .sail → leave i < j) →
    tripQ s k (time i 0 j) = tripQ s' k (time i 0 j)

class Sewn (i : ℕ) : Prop where
  dock {s : Session i} : Trial s →
    tripQ s .dock 0.02 = accepted i (Arrival.cargo s)
  sail {s : Session i} : Trial s →
    tripQ s .sail 0.055 = sent i (Departure.side s) (Departure.direct s)
  land {s : Session i} : Trial s →
    tripQ s .sail 0.13 =
      (poseP s 0.13).seat.push (poseM s ^ 2 • landed i (Midpoint.cargo s)) +
        tripQ s .issue 0.13
  issue {s t : Session i} : Trial s → Trial t → Posted s t →
    tripQ t .dock 0 = (FrameRegistration.Raw.arm i (PoseLine.bundle s) 1).vort (tripQ s .issue 1)

def broadcast {i} (s : Session i) : Passage → RawFax i
  | .dock => Arrival.proxy s
  | .sail => Midpoint.proxy s
  | .issue => Post.proxy s

class Peep (i : ℕ) : Prop where
  proxy {s : Session i} : Trial s → ∀ k : Passage,
    Windowed i (Ico k.start k.stop) (broadcast s k)
  view {s : Session i} : Trial s → ∀ k : Passage,
    OuterPeeps (broadcast s k) (tripQ s k) (Ico k.start k.stop)

class Mild (i : ℕ) : Prop where
  cell {s : Session i} : Trial s →
    ∀ k : Passage, ∀ t ∈ Ico k.start k.stop,
    JetBoundOn 1 1 1 (biotSavart 0 (tripQ s k t)) univ (big 298 i)⁻¹

class Clear : Prop where
  good : Ev i, Good i ∧ Sewn i ∧ Peep i ∧ Mild i ∧
    Extra i (tripQ (padRun i) .issue 1)

end TripFeed

/-! ## Reference comparison for the assembled body

At sampled knots, for incoming velocity before hardware.
-/

variable [Castle] [ReelClock] [Cinema]

class Relief (i : ℕ) : Prop where
  body {a j s x} : Seen i a j s → Positive i j →
    ‖x‖ ≤ big 284 i →
    JetBoundAt 1 1 1 (s.body - yRef i (time i a j)) x (big 297 i)⁻¹

class Sighted : Prop where
  good : Ev i, Relief i

end

/-!
## Accounting for scenes

Through each act, even if not uniquely determined at the endpoint.
Receipt laws requested separately on minus/main/Trip fees.
Here we bill source lookup, through-time assembly and posing of the main
Biot–Savart contribution; all on single-slot trials.
-/

section
variable [SlotSession] [PoseLine] [MainFeed]

/-- Main contribution in slot coordinates: transport the
two-form, with an extra (`poseM`)² factor inside. -/
def posedMain {i} (s : Session i) (k : Take) (t : ℝ) : Flow :=
  (poseP s t).seat.push (poseM s ^ 2 • mainQ s k t)

variable [TripFeed] [MinusFeed]

def Act.scene {i} (r : Act) (s : Session i) (t : ℝ) : Flow :=
  match r with
  | .dock => tripQ s .dock t
  | .hold k => minusQ s k t
  | .sail => tripQ s .sail t
  | .duet k => posedMain s k t + tripQ s .issue t
  | .stay => posedMain s .post t

variable [Camera] [Calendar] [Swept]

/-- Scene coverage on trials. In particular there's no ambiguity
at shared knots even though a knot is taken in either scene; the
in-year marker edits happen instead at a zero step (two distinct knots). -/
class Covered (i : ℕ) : Prop where
  read {s : Session i} {a j r} : Trial s → Act.At i a j r →
    source s a j = r.scene s (time i a j)
  stored {s : Session i} {r : Act} {t} : Trial s → t ∈ r.span i →
    PhysicalCascade.Stored i (r.scene s t)
  both {s : Session i} {k} {t} : Trial s → t ∈ (Act.duet k).span i →
    biotSavart 0 ((Act.duet k).scene s t) = biotSavart 0
      (posedMain s k t) + biotSavart 0 (tripQ s .issue t)
  posed (s : Session i) (k t) :
    biotSavart 0 (posedMain s k t) =
      poseM s ^ 2 • (poseP s t).symm.pull (biotSavart 0 (mainQ s k t))

class Screened : Prop where
  good : Ev i, Covered i

end

/-!
## Now playing on physical sessions

Record the coverage of these experimental films, for use with
laws on knot fields and with charges on each session.
-/

variable [Calendar] [SlotSession] [PoseLine] [Camera] [Command]

/-- The film we'll use for this session. -/
def movie {i} (s : Session i) : Film :=
  ⟨PortObservation.snap s, ctrl s⟩

variable [Swept] [Cinema]

class Programs : Prop where
  paid {i f} : paid i f ↔ ∃ s : Session i, Trial s ∧ movie s = f

theorem Seen.play [Programs] {i a j s} (h : Seen i a j s) :
    ∃ r : Session i, Trial r ∧ PortObservation.snap r a j = s := by
  obtain ⟨f, hf, rfl⟩ := h.ticket
  obtain ⟨r, hr, rfl⟩ := Programs.paid.mp hf
  exact ⟨r, hr, rfl⟩

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
