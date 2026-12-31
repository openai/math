module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Convoy
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Snapshot
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Atlas
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Line
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketJourneySegments
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calendar
import OAI.Analysis.Calculus.RightDerivative.Calculus
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deck

/-!
# One voyage

A deterministic function of the actual slot ingredients for a leg:

* pose bundle,
* proxy velocity broadcast of Main (for issue),
* held water inputs (near at each cell, remote from opposite leg),
* actual cargo by crew,
* hardware gust (a velocity).

Compute its climate. Insert the gust as a correction to the near velocity.
Use adjusted air for travel of every crew, yielding landing packets and
wet emissions from *all* crews. Vorticity
is the exact sum of the corresponding moving pieces.

Although the raw shot uses the whole leg
as input, through qualifications allow causal use.
-/

open OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade
open OAI.Analysis.AsymptoticField.Tropical

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Helm

open Analysis.AsymptoticField MemoryGeometry PacketTravel CascadeTransport CapsuleExposure Ribbon
open Set
open CascadeTransport.Raw (cutPrice)
open scoped FastVector

/-! ## Accounting intervals

`spin`: half-open, for motion and emissions. `span`: closed, for through-fees.
The calendar hits the endpoints exactly.
-/

export Leg (span spin)

lemma time02 : (0.020 : ℝ) = 0.02 := by norm_num
lemma time13 : (0.130 : ℝ) = 0.13 := by norm_num

lemma span_year (l) : span l ⊆ Icc 0 1 :=
  Icc_subset_Icc l.start_nonneg l.stop_le_one

lemma spin_year (l : Leg) : spin l ⊆ Ico 0 1 :=
  Ico_subset_Ico l.start_nonneg l.stop_le_one

lemma span_life [Scale] (l i) : span l ⊆ Age.R.life i := fun _ ht =>
  ⟨(span_year l ht).1, (span_year l ht).2.trans_lt (Age.R.good i).one_lt_last⟩

section

open Calendar

variable [Scale] [Params] [Calendar] {i : ℕ}

private lemma legs_hit (i) (l : Leg) :
    (∃ j, time i 0 j = l.start) ∧ (∃ j, time i 0 j = l.stop) := by
  cases l
  · exact ⟨⟨_, time_origin i⟩, ⟨_, (time_arr i).trans time02.symm⟩⟩
  · exact ⟨⟨_, time_leave i⟩, ⟨_, (time_land i).trans time13.symm⟩⟩
  · exact ⟨⟨_, time_leave i⟩, ⟨_, (time_land i).trans time13.symm⟩⟩
  · exact ⟨⟨_, (time_land i).trans time13.symm⟩, ⟨_, time_issue i⟩⟩

lemma spin_iff (l : Leg) {t a j} (ht : t ∈ slice i a j) :
    t ∈ spin l ↔ time i a j ∈ spin l := by
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := legs_hit i l
  have same (b) : time i 0 b ≤ t ↔ time i 0 b ≤ time i a j :=
    (slice_after ht).trans (slice_after (slice_left (slice_positive ht))).symm
  simp only [spin, mem_Ico, ← hk, ← hm, ← not_le, same]

/-- Through the voyage by the finite sample order on calendar
slices. At a sample point in spin, assume the bound on the
*strict* prefix; repay it on that slice. -/
private lemma spin_induction (i : ℕ) (l : Leg) (P : ℝ → Prop)
    (step : ∀ n t, t ∈ Calendar.slice i 0 n → t ∈ Leg.spin l → time i 0 n ∈ Leg.spin l →
      (∀ s ∈ Ico l.start (time i 0 n), P s) → P t) :
    ∀ t ∈ Leg.spin l, P t := by
  have through (n) : ∀ t ∈ Leg.spin l, t < time i 0 n → P t := by
    induction n with
    | zero =>
      intro t ht
      rw [time_origin]
      exact fun hn => ((spin_year _ ht).1.not_gt hn).elim
    | succ n ih =>
      intro t ht lt
      rcases lt_or_ge t (time i 0 n) with earlier|ge
      · exact ih t ht earlier
      have sl : t ∈ Calendar.slice i 0 n := ⟨ge, lt⟩
      have hn := (spin_iff l sl).mp ht
      exact step n t sl ht hn fun s hs => ih s ⟨hs.1, hs.2.trans hn.2⟩ hs.2
  exact fun t ht => through (K i) t ht ((spin_year _ ht).2.trans_eq (time_issue i).symm)

end

/-! ## Ride, shoot, report

From bookings: fixed `pod` per cell (say, center and placement matrix).
From pose: a moving group pose `swing`, even at leg endpoints.
Composing: the actual moving cradle `ride`. These cradles owe
the gust correction. In spin they also know the exact speed and scale
of pose.

Entry cargo ↔ label packet `packet` per cell.
Whole-path operator: `path` (using adjusted air).
Landing cargo: `lands`, charging gain on the closed-leg packet.
Outputs: `q` vorticity field and `spray` wet emissions,
using visibility weights.

All formulas defined even on unqualified input, with assumptions
`Ready` and (below) `Posed` for qualified use.
-/

section

variable [Scale] [Params] [Width]

abbrev Group (l : Leg) := {k : Crew // rides l k}

abbrev Port (l : Leg) := Cell (route l)
abbrev In (l : Leg) := Boarding (route l) (embarks l)
abbrev Out (l : Leg) := Boarding (route l) (lands l)

/-- Voyage inputs. -/
structure Voyage (l : Leg) (i : ℕ) where
  pose : FrameRegistration.Raw.Bundle
  proxy : Mesh.RawFax i
  water : Mesh.RawWater (route l) i
  cargo : (In l).raw i
  gust : ℝ → Wind

namespace Voyage

variable {l : Leg} {i : ℕ} (v : Voyage l i)

def motionOf (b : FrameRegistration.Raw.Bundle) : Leg → ℝ → Ride
  | .arrive | .sail => fun _ => .refl
  | .toMain => FrameRegistration.Raw.toMain b
  | .issue => FrameRegistration.Raw.side b

abbrev swing := motionOf v.pose l

def forecast (b : FrameRegistration.Raw.Bundle) (p : Mesh.RawFax i) : (l : Leg) → (Climate l).raw i
  | .arrive => b.2.1.2
  | .toMain | .sail => b.2.2.1
  | .issue => (b.2.2.2, p)

def climate : (Climate l).raw i := forecast v.pose v.proxy l

abbrev prep := Raw.prepare 1 l v.climate
abbrev steam := v.prep.1
abbrev gain := v.prep.2.2.1
abbrev vapor := Raw.vapor v.steam

def packet (j : Port l i) : capsule (embarks l) i :=
  (Boarding.ship _ _ _).symm v.cargo j

def parcel (k : Group l) := Boarding.rawCrew k.1 k.2 v.cargo

lemma packet_crew (k : Group l) (j) : v.packet (port k.2 j) = v.parcel k j :=
  Boarding.ship_symm_port ..

variable [Roster] [PacketTravel.Direct] [Reservation]

abbrev pod := (Atlas.late l).pod i

def ride (j : Port l i) (t : ℝ) := ((pod j).ride t).trans (v.swing t)
abbrev seat (t : ℝ) (j) := (v.ride j t).toSeat

/-- The near correction; clip to leg to get a Breeze. -/
def uplift (j : Port l i) (t : ℝ) :=
  ‖(v.swing t).lin‖ ^ 2 • (v.seat t j).turn (v.gust t)

def Airborne (n : (Near (route l)).raw i) : Prop :=
  ∀ t j, ⇑(n j t) = (spin l).indicator (v.uplift j) t

def addend : (Near (route l)).raw i := Classical.epsilon v.Airborne

/-- Air for the actual ride. -/
def air : (Air l).raw i := (v.climate, v.water.1 + v.addend, v.water.2)
abbrev pond (j) := Raw.pond v.air j
abbrev dial (j) := Raw.dial (v.pond j)

variable [Gimbal]

def wire (j) := Raw.drive l i j v.air
def path (j) := Raw.shoot l i (v.wire j) (v.packet j)

def tracks (k : Group l) : (Track l k.1).raw i :=
  fun j => v.path (port k.2 j)

lemma tracks_eq (k : Group l) :
    v.tracks k = Raw.track k.2 i (v.air, v.parcel k) := by
  funext j
  rw [tracks, path, packet_crew]
  rfl

/-- Landing payload. -/
def lands : (Out l).raw i :=
  Boarding.ship _ _ _ (fun j => v.gain • (v.path j).pkt l.stop)

lemma lands_port (j) :
    (Boarding.ship _ _ _).symm v.lands j = v.gain • (v.path j).pkt l.stop := by
  simp only [lands, LinearIsometryEquiv.symm_apply_apply]

lemma lands_crew (k : Group l) :
    Boarding.rawCrew k.1 k.2 v.lands = Raw.ride k.2 i (v.air, v.parcel k) := by
  rw [lands, Boarding.rawCrew_ship]
  funext j
  rw [path, packet_crew]
  rfl

abbrev vis (i : ℕ) := Cargo.weight (Root.system i)
def ratio (j : Port l i) :=
  vis i ((Width.table i).portCrew j) * (Root.system i).flux

/-- Slot-space vorticity. -/
def q (t : ℝ) : Wind :=
  ∑ j, ratio j • (v.seat t j).push (v.path j t)

/-- Qualified voyage, besides geometric (pose) qualifications. -/
structure Ready : Prop where
  airborne : v.Airborne v.addend
  ticket (j) : Raw.Ticket l (pod j) (v.pond j) (v.wire j)
  fare (j) : ‖v.packet j‖ ≤ PhysicalCascade.high 929.35 i

end Voyage

/-- Wet outputs at raw level. -/
@[implicit_reducible] def RawPlume (l : Leg) (i) :=
  (Port l i → Breeze 1000000) × Raw.Take i

instance (l i) : NormedAddCommGroup (RawPlume l i) := Prod.normedAddCommGroup
instance (l i) : NormedSpace ℝ (RawPlume l i) := Prod.normedSpace

/-- Snapshot of a raw plume. -/
@[implicit_reducible] def Dew (l : Leg) (i) :=
  (Cell (route l) i → Sm 1000000) × Raw.Snip i

instance (l i) : NormedAddCommGroup (Dew l i) := Prod.normedAddCommGroup
instance (l i) : NormedSpace ℝ (Dew l i) := Prod.normedSpace

/-- Evaluation to a snapshot. -/
def drip {l i} (t : ℝ) : RawPlume l i →ₗ[ℝ] Dew l i where
  toFun v := (fun j => v.1 j t, Raw.harvestAt v.2 t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Voyage

variable {l : Leg} {i : ℕ} (v : Voyage l i)
variable [Roster] [PacketTravel.Direct] [Reservation] [Gimbal] [Wet]

/-- Wet outputs by crew. -/
def plume (k : Group l) : RawPlume l i :=
  (Wet.rawLab _ _ _ (v.tracks k),
    Wet.rawCast _ _ _ v.steam (v.tracks k))

/-- Actual wet outputs of one voyage, using all crews. -/
def spray : RawPlume l i :=
  ∑ k : Group l, vis i k.1 • v.plume k

abbrev dew (t : ℝ) := drip t v.spray
abbrev near := v.spray.1
abbrev fax := v.spray.2.1
abbrev wall := v.spray.2.2

end Voyage

omit [Width] in
lemma dark_eq (i) :
    Cargo.dark (Root.system i) = Real.exp (-(scalePower ((inferInstance : Params).S 265) i)) := by
  unfold Cargo.dark
  rw [Real.exp_neg]; norm_num

end

section

variable [Scale] [Params] [Width]

variable [Roster] [PacketTravel.Direct] [Reservation] [Gimbal]

/-! ## Through fees and support in time

Read the trip ticket at the actual entry packet.
For emissions we can measure the packets in low norm:
the evolution itself pays time Lipschitzness.
Also emissions respect the half-open support.
-/

namespace Voyage

variable {l : Leg} {i : ℕ}

/-- The chosen time derivative of the trim. -/
def dot (v : Voyage l i) (j) :=
  Classical.epsilon (Raw.Evolution l i (v.wire j) (v.path j))

namespace Ready
variable {v : Voyage l i} (h : v.Ready)
include h

lemma evolution (j) : Raw.Evolution l i (v.wire j) (v.path j) (v.dot j) :=
  Classical.epsilon_spec ((h.ticket j).trimmed _ (h.fare j)).2

lemma path_bound (j t) : ‖v.path j t‖ ≤ cutPrice i :=
  ((v.path j).norm_apply_le t).trans ((h.ticket j).trimmed _ (h.fare j)).1

lemma start (j) : v.path j l.start = (v.packet j).toSm :=
  (h.ticket j).cleared.start _

private lemma lip (j) {t s} (ht : t ∈ span l) (hs : s ∈ span l) (u) :
    ‖v.path j t u - v.path j s u‖ ≤ cutPrice i * |t - s| := by
  obtain ⟨ev, bd⟩ := h.evolution j
  exact (ev u).norm_sub (fun r hr => (bd r hr u).1) ht hs

lemma tracks_bound (k t) :
    ‖Raw.tracksAt 1000000 (v.tracks k) t‖ ≤ cutPrice i :=
  (pi_norm_le_iff_of_nonempty _).mpr fun _ => h.path_bound _ _

lemma tracks_lip (k) {t s} (ht : t ∈ spin l) (hs : s ∈ spin l) :
    dist (Raw.tracksAt 0 (v.tracks k) t) (Raw.tracksAt 0 (v.tracks k) s) ≤
      cutPrice i * |t - s| := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonempty _).mpr fun j => (Sm.norm_le_iff _).mpr fun u _ =>
    ⟨(Sm.jet _ _).smooth, ?_⟩
  simp [jetNorm, jetWeight]
  exact h.lip (port k.2 j) (Ico_subset_Icc_self ht) (Ico_subset_Icc_self hs) u

/-- Strict replay in terms of the paths and their drivers. -/
lemma replay {w : Voyage l i} (g : w.Ready) {t} (ht : t ∈ span l)
    (cargo : v.cargo = w.cargo)
    (same : ∀ j, EqOn (v.dial j) (w.dial j) (Ico l.start t)) (j) :
    v.path j t = w.path j t := by
  have ep : v.packet j = w.packet j := by rw [packet, packet, cargo]
  rw [path, path, ep]
  have c := (h.ticket j).cleared
  have d := (g.ticket j).cleared
  rw [c.at_time, d.at_time]
  refine congrArg _ (c.ok.replay (Raw.packet _) d.ok ht ht.2 ?_)
  intro s hs
  have ht' : s ∈ spin l := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have e : Raw.dial (v.pond j) s = Raw.dial (w.pond j) s := same j hs
  constructor
  · ext u : 1
    rw [(h.ticket j).drift ht', (g.ticket j).drift ht', e]
  · rw [(h.ticket j).diffusion ht', (g.ticket j).diffusion ht', e]

end Ready
end Voyage

variable [Wet]

/-- Snapshot law at a raw index. -/
abbrev Snap (i : ℕ) := ∀ l k, Raw.Snapshot l k i (Wet.rawLab l k i) (Wet.rawCast l k i)

namespace Voyage

variable {l : Leg} {i : ℕ} (v : Voyage l i)

lemma dew_sum (t) :
    v.dew t = ∑ k : Group l, vis i k.1 • drip t (v.plume k) := by
  simp only [dew, spray, map_sum, map_smul]

lemma drip_off (h : Snap i) (k : Group l) {t} (ht : t ∉ spin l) :
    drip t (v.plume k) = 0 :=
  Prod.ext (funext ((h _ _).lab_off _ ht)) ((h _ _).cast_off _ _ ht)

lemma dew_off (h : Snap i) {t} (ht : t ∉ spin l) : v.dew t = 0 := by
  simp only [dew_sum, fun k => v.drip_off h k ht, smul_zero, Finset.sum_const_zero]

end Voyage

end

/-! ## Weights

Through a voyage, even the total visibility is small.
-/

section

open ParabolicEvolution
open PhysicalCascade (high)

variable [Scale] [P : Params] [Width] {l : Leg} {i : ℕ}

class Widths (i : ℕ) : Prop where
  card (l : Leg) : Fintype.card (Port l i) ≤ (Root.system i).V ^ 3

lemma widths [Count] : Ev i, Widths i :=
  Count.port.mono fun _ h => ⟨fun l => h (route l)⟩

namespace Voyage

section
variable [Separated P] [Funded i]

omit [Width] in
lemma vis_le (k) : ‖vis i k‖ ≤ (high 936 i)⁻¹ := by
  rw [vis, Cargo.weight]
  split
  · exact (Real.norm_of_nonneg (inv_pos.mpr (scalePower_pos ..)).le).le
  · rw [dark_eq]
    bank

lemma ratio_le (j : Port l i) : ‖ratio j‖ ≤ (high 935.9 i)⁻¹ := by
  rw [ratio]
  bank [vis_le (i := i) ((Width.table i).portCrew j)]
end

variable [Roster] [PacketTravel.Direct] [Reservation] [Wet]

/-- The near emission collected directly from all the tracks as
a linear operator. -/
def collector (wet : Snap i) (j : Port l i) (t : ℝ) :
    (Port l i → Raw.Stream l i) →ₗ[ℝ] Sheet :=
  ∑ k : Group l,
    let restrict : (Port l i → Raw.Stream l i) →ₗ[ℝ] (Track l k.1).raw i :=
      ⟨⟨fun x a => x (port k.2 a), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let read : (Near (route l)).raw i →ₗ[ℝ] Sheet :=
      ⟨⟨fun x => x j t, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    vis i k.1 • (read ∘ₗ ((wet l k.1).lab_lin.mk' _) ∘ₗ restrict)

lemma near_eq [Gimbal] (v : Voyage l i) (wet : Snap i) (j t) :
    v.near j t = collector wet j t v.path := by
  let f : Dew l i →ₗ[ℝ] Sheet := ⟨⟨fun d => d.1 j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change f (v.dew t) = _
  simp only [dew_sum, map_sum, map_smul, collector, LinearMap.sum_apply]
  rfl

variable [Separated P] [Funded i]

lemma collect (wet : Snap i) {x : Port l i → Raw.Stream l i} {t}
    {m} (hm : m ≤ 1000011) {A} (h : ∀ j, mass m (x j t) ≤ A) (j : Port l i) :
    mass m (collector wet j t x) ≤ (high 935.8 i)⁻¹ * A := by
  have ha := (mass_nonneg ..).trans (h j)
  rw [collector, LinearMap.sum_apply]
  refine (mass_sum ..).trans <| (Finset.sum_le_sum (g := fun _ => (high 935.9 i)⁻¹ * A) ?_).trans ?_
  · intro k _
    let z a := x (port k.2 a)
    have hx : ‖Raw.tracksAt m z t‖ ≤ A := (pi_norm_le_iff_of_nonempty _).mpr fun _ => h _
    change mass m (vis i k.1 • (Wet.rawLab l k.1 i z j t)) ≤ _
    have cost : mass m (Wet.rawLab l k.1 i z j t) ≤ Raw.wetFee i * A :=
      (norm_le_pi_norm _ j).trans (((wet l k.1).lab_fee z t _ hm).trans
        (mul_le_mul_of_nonneg_left hx (scalePower_pos ..).le))
    rw [mass_smul, ← Real.norm_eq_abs]
    bank [ha, cost, vis_le (i := i) k.1]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have c : (Fintype.card (Group l) : ℝ) ≤ 8 := Allowance.card_crew_le (rides l)
    bank [c, ha]

variable [Gimbal] [Calendar]

open Mesh Calendar

/-- Near emission fed back to self; far emission from the opposite leg
(unless traveling solo). -/
abbrev Recycled (v : Voyage l i) (far : RawFax i) :=
  Fed i (waterAt v.water) (waterAt (c := route l) (v.near, far))

/-- Through-spin premium in an upper grade: the near field that feeds
the path coefficients is small at that grade, too. This pays the whole
next slice because at the sample point the path bill only requires
a **strict** prefix, by ticket preload. -/
lemma Ready.light {v : Voyage l i} (h : v.Ready) (wet : Snap i)
    {far} (recycle : v.Recycled far) {k} (hk : k ≤ Raw.high)
    (cargo : ∀ j, mass k (v.packet j).toSm ≤ high 931 i)
    (gust : ∀ t ∈ Leg.spin l, ∀ j, mass k (v.addend j t) ≤ (high 905 i)⁻¹) :
    ∀ t ∈ Leg.spin l, ∀ j, mass k (v.dial j t).near ≤ (high 900 i)⁻¹ := by
  apply spin_induction i
  intro n t sl ht hn ih j
  have paid (j) : mass k (v.path j (time i 0 n)) ≤ high 900 i * high 931 i :=
    (((h.ticket j).preload hk (Ico_subset_Icc_self hn)
      (fun s hs => ih s hs j)).2 _ (.inl rfl) _).trans
        (mul_le_mul_of_nonneg_left (cargo j) (scalePower_pos ..).le)
  have read : v.water.1 j t = v.near j (time i 0 n) :=
    congrArg (fun x => x.1 j) (recycle.read n t sl)
  change mass k (v.water.1 j t + v.addend j t) ≤ _
  rw [read, v.near_eq wet]
  exact (mass_add (collect wet hk paid j) (gust t ht j)).trans (by bank)

end Voyage

end

/-! ## Pose receipts

Readings through this voyage, decoding the phase masks. On *spin*
the Vapor fields supply rate and chart prices without discussing
filled endpoint values.
-/

namespace Voyage

/-- The charts and chart speed contributed by this leg. -/
def chart : Leg → FrameRegistration.TravelAt ℝ → (Sim ℝ × Sim ℝ) × Sim ℝ
  | .arrive | .sail => fun _ => ((ident, ident), 0)
  | .toMain => fun c => ((c.1.1, ident), c.1.2)
  | .issue => fun c => ((c.2.1.1, c.2.2), c.2.1.2)

private lemma chart_zero (l) : chart l FrameRegistration.Raw.bystander = ((ident, ident), 0) := by
  cases l <;> rfl

lemma halves {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {x y : X × Y} {r} (h : ‖x - y‖ ≤ r) : ‖x.1 - y.1‖ ≤ r ∧ ‖x.2 - y.2‖ ≤ r :=
  max_le_iff.mp h

private lemma chart_lip (l) (c d) : ‖chart l c - chart l d‖ ≤ ‖c - d‖ := by
  obtain ⟨m, n⟩ := halves (le_refl ‖c - d‖)
  obtain ⟨a, b⟩ := halves m
  obtain ⟨p, g⟩ := halves n
  obtain ⟨e, f⟩ := halves p
  cases l with
  | arrive | sail => simp only [chart, sub_self, norm_zero, norm_nonneg]
  | toMain => exact max_le (max_le a (show ‖(ident : Sim ℝ) - ident‖ ≤ _ by simp)) b
  | issue => exact max_le (max_le e g) f

open FrameRegistration.Raw (travel lookTravel regular α bystander Snug Geared)
variable [Scale] [Params] [Width] {l : Leg} {i : ℕ}

abbrev speed (v : Voyage l i) (t) := Raw.sim v.prep.2.1 t
abbrev wide (v : Voyage l i) (t) := v.prep.2.2.2.1 t
abbrev view (v : Voyage l i) := lookTravel (travel v.pose)

/-- At a given instant: which chart, wide jet and clock fed the shot? -/
structure Reading (v : Voyage l i) (t : ℝ) : Prop where
  wide : v.wide t = regular v.pose t
  rate : 1 + (v.vapor t).1 = α v.pose t
  map : ((v.vapor t).2, v.speed t) = chart l (v.view t)

/-- In-service pose qualifies. -/
structure Posed [FrameRegistration.Score] (v : Voyage l i) : Prop where
  snug : Snug i v.pose
  geared : ∃ x, Geared i x v.pose

namespace Posed

variable [FrameRegistration.Score] {v : Voyage l i} (p : v.Posed)
include p

open FrameRegistration.Mask

lemma read {t} (ht : t ∈ spin l) : v.Reading t := by
  obtain ⟨_, g⟩ := p.geared
  have h := g.phase t
  cases l <;> simp only [spin, mem_Ico, Leg.start, Leg.stop, time02, time13] at ht
  · have e := congrArg (·.2.1.2) h
    simp only [bundle, cut, ite_eq_left ht] at e
    refine ⟨e, ?_, rfl⟩
    rw [g.slow ⟨ht.1, ht.2.trans (by norm_num)⟩]
    exact add_zero _
  · have e := congrArg (·.2.2.1) h
    simp only [bundle, cut, ite_eq_left ht] at e
    have a := congrArg (·.1.1) e
    have b := congrArg (1 + ·.1.2) e
    have c := congrArg (fun x => ((x.2.1.1, (ident : Sim ℝ)), x.2.1.2)) e
    exact ⟨a, b, c⟩
  · have e := congrArg (·.2.2.1) h
    simp only [bundle, cut, ite_eq_left ht] at e
    have a := congrArg (·.1.1) e
    have b := congrArg (1 + ·.1.2) e
    exact ⟨a, b, rfl⟩
  · have e := congrArg (·.2.2.2) h
    simp only [bundle, cut, ite_eq_left ht] at e
    have a := congrArg (·.1.1) e
    have b := congrArg (1 + ·.1.2) e
    have c := congrArg (fun x => ((x.2.1.1, x.2.2), x.2.1.2)) e
    exact ⟨a, b, c⟩

lemma gain_eq :
    v.gain = if l = .toMain then (FrameRegistration.Raw.m v.pose)⁻¹ ^ 2 else 1 := by
  obtain ⟨_, g⟩ := p.geared
  cases l <;> try rfl
  have e := congrArg (·.2.2.1.2.2) (g.phase 0)
  exact e.trans (congrArg Prod.fst g.viscosity)

lemma vapor_near {t} (ht : t ∈ spin l) :
    ‖v.vapor t - calm‖ ≤ FrameRegistration.Raw.thinness i ∧
      ‖v.speed t‖ ≤ FrameRegistration.Raw.thinness i := by
  have u := (p.read ht)
  have a := (chart_lip l _ _).trans (p.snug.travel (span_life l i (Ico_subset_Icc_self ht)))
  rw [chart_zero, ← u.map] at a
  obtain ⟨b, c⟩ := halves a
  have d := p.snug.rate t
  rw [← u.rate, add_sub_cancel_left] at d
  exact ⟨max_le (by simpa using d) b, by simpa using c⟩

lemma vapor_osc {t s e} (ht : t ∈ spin l) (hs : s ∈ spin l)
    (h : FrameRegistration.Raw.Parallel i v.pose v.pose t s e) :
    ‖v.vapor t - v.vapor s‖ ≤ e := by
  have a := h.rate
  rw [← (p.read ht).rate, ← (p.read hs).rate, add_sub_add_left_eq_sub] at a
  have c := (chart_lip l (v.view t) (v.view s)).trans h.travel
  rw [← (p.read ht).map, ← (p.read hs).map] at c
  exact max_le a (halves c).1

lemma swing_eq {t} (ht : t ∈ spin l) :
    v.swing t = FrameRegistration.Raw.ride (v.vapor t).2.1 (v.speed t) := by
  have e := congrArg (fun x => FrameRegistration.Raw.ride x.1.1 x.2) (p.read ht).map
  rw [show FrameRegistration.Raw.ride (v.vapor t).2.1 (v.speed t) = _ from e]
  cases l
  · exact FrameRegistration.Raw.ride_id.symm
  · have lt : t < 0.13 := ht.2.trans_eq time13
    simp only [swing, motionOf, FrameRegistration.Raw.toMain, ite_eq_left lt]
    rfl
  · exact FrameRegistration.Raw.ride_id.symm
  · have lt : t < 1 := ht.2
    simp only [swing, motionOf, FrameRegistration.Raw.side, ite_eq_left lt]
    rfl

lemma moves : Ride.Moves v.swing (span l) := by
  obtain ⟨_, g⟩ := p.geared
  have fixed (I) : Ride.Moves (fun _ => .refl) I := ⟨.const _ _, .const _ _⟩
  cases l
  · exact fixed _
  · have sub : span .toMain ⊆ Icc 0 0.13 :=
      Icc_subset_Icc (by norm_num [Leg.start]) time13.le
    exact ⟨g.toMainMoves.lin.mono sub, g.toMainMoves.c.mono sub⟩
  · exact fixed _
  · exact ⟨g.sideMoves.lin.mono (span_year _), g.sideMoves.c.mono (span_year _)⟩

variable {w : Voyage l i} (r : w.Posed) {u : ℝ}
include r

lemma vapor_eq (m : FrameRegistration.Raw.RegularMatch i u v.pose w.pose)
    {t} (ht : t ∈ spin l) (lt : t < u) :
    v.vapor t = w.vapor t ∧ v.speed t = w.speed t := by
  have e : v.view t = w.view t := m.travel lt
  have c := ((p.read ht).map.trans (congrArg _ e)).trans (r.read ht).map.symm
  exact ⟨Prod.ext (add_left_cancel (((p.read ht).rate.trans
    (m.rate lt)).trans (r.read ht).rate.symm)) (Prod.mk.inj c).1,
    (Prod.mk.inj c).2⟩

end Posed

lemma swing_same {v w : Voyage l i} {u} (m : FrameRegistration.Raw.RegularMatch i u v.pose w.pose)
    {t} (le : t ≤ u) : (v.swing t).toSeat = (w.swing t).toSeat := by
  cases l
  · rfl
  · exact m.landing le
  · rfl
  · exact m.issued le

abbrev beacon (v : Voyage l i) := v.prep.2.2.2.2

lemma beacon_eq (v : Voyage l i) :
    v.beacon = if l = .issue then v.proxy else 0 := by cases l <;> rfl

variable [FrameRegistration.Score] [Roster] [PacketTravel.Direct] [Reservation] [Gimbal]

structure Used (v : Voyage l i) : Prop where
  posed : v.Posed
  ready : v.Ready

end Voyage

end StableCascade.Helm

end

end OAI.MathematicalPhysics.NavierStokes
