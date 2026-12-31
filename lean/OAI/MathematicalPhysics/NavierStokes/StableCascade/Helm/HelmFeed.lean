module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.Desks
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.Corners
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.SliceFeed
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Feeds
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FuseFeed
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.AndVelocityEstimates

/-!
# The journey's interface with slot physics

Producing an actual vorticity feed and paying it in full.
The prefix/sample warranties are already available, so to read
these equations one can take a whole meshed play through a slot.
The knot bills, however, really work across different plays.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Helm

open Analysis.AsymptoticField MemoryGeometry PacketTravel CascadeTransport Mesh PhysicalCascade
open Calendar Set
open scoped FastVector

/-! ## One or two legs in a passage -/

@[expose] public def passage : Leg → Passage
  | .arrive => .dock
  | .sail | .toMain => .sail
  | .issue => .issue

abbrev spins (k : Passage) := Ico k.start k.stop

lemma begin_leg (l) : (passage l).start = l.start := by
  cases l <;> norm_num [passage, Passage.start, Leg.start]

lemma end_leg (l) : (passage l).stop = l.stop := by
  cases l <;> norm_num [passage, Passage.stop, Leg.stop]

public lemma leg_span (l) : (passage l).leg = span l := by
  rw [Passage.leg, span, begin_leg, end_leg]

lemma leg_spin (l) : spins (passage l) = spin l := by
  rw [spins, spin, begin_leg, end_leg]

abbrev legs : Passage → ℕ
  | .dock => 1
  | .sail => 2
  | .issue => 1

def part : (k : Passage) → Fin (legs k) → Leg
  | .dock => fun _ => .arrive
  | .sail => fun n => if n.val = 0 then .sail else .toMain
  | .issue => fun _ => .issue

lemma passage_part (k n) : passage (part k n) = k := by
  cases k
  · rfl
  · simp only [part]; split <;> rfl
  · rfl

lemma card_parts (k) : (Fintype.card (Fin (legs k)) : ℝ) ≤ 2 := by
  cases k <;> simp [legs]

lemma part_span (k n) : span (part k n) = k.leg := by rw [← leg_span, passage_part]

lemma part_spin (k n) : spin (part k n) = spins k := by rw [← leg_spin, passage_part]

section

-- Desk instances will be forced on us by the record witnesses.
attribute [local instance] Dock.desk Sail.desk Issue.desk

variable [Scale] [P : Params] [Width] [Roster] [PacketTravel.Direct] [Reservation]
variable [SlotSession] [PoseLine] [Command] [Intake] [Departure] [Lighthouse]
variable [Gimbal] [Wet] {i : ℕ}

def run (s : Session i) : (l : Leg) → Voyage l i
  | .arrive => Dock.voyage s
  | .sail => Sail.side s
  | .toMain => Sail.direct s
  | .issue => Issue.voyage s

def distant (s : Session i) : Leg → RawFax i
  | .arrive | .issue => 0
  | .sail => (run s .toMain).fax
  | .toMain => (run s .sail).fax

lemma run_pose (s : Session i) (l) : (run s l).pose = PoseLine.bundle s := by cases l <;> rfl
lemma run_gust (s : Session i) (l) : (run s l).gust = gust s := by cases l <;> rfl

local instance journeys : TripFeed where
  tripQ s
    | .dock => (run s .arrive).q
    | .sail => (run s .sail).q + (run s .toMain).q
    | .issue => (run s .issue).q

lemma parts (s : Session i) (k t) : tripQ s k t = ∑ n, (run s (part k n)).q t := by
  cases k
  · rw [Fin.sum_univ_one]; rfl
  · rw [Fin.sum_univ_two]; rfl
  · rw [Fin.sum_univ_one]; rfl

lemma sent (s : Session i) (k t) :
    TripFeed.broadcast s k t = ∑ n, (run s (part k n)).fax t := by
  cases k
  · rw [Fin.sum_univ_one]; rfl
  · rw [Fin.sum_univ_two]; rfl
  · rw [Fin.sum_univ_one]; rfl

/-! ## Agreed desks, feedback on trials: settle bills -/

variable [Swept] [FrameRegistration.Score] [Calendar] [Almanac] [Main.Downbeat]

/-- Static scale facts for each piece of the assembly. -/
structure Charted (i : ℕ) : Prop where
  sep : Separated P
  money : Tropical.Funded i
  count : Widths i
  charts : Charts i
  lines : Lines i
  room : Airspace.Buoy i
  stamp : Stamped i

/-- Collect good indices. This includes the feedback receipt, not
needed to install each individual desk but crucial now. -/
structure Book (i : ℕ) : Prop where
  charted : Charted i
  timely (l : Leg) : OnTime (fun s : Session i => run s l)
  feedback : ∀ s : Session i, Trial s → Feedback s
  snap : Snap i
  early : Main.Downbeat.stop i ≤ 0.30
  body : CavityDisplay.Table i
  still : gust (padRun i) = 0
  entry : (run (padRun i) .sail).Heavy (high 930 i)

namespace Book

variable (g : Book i)
include g

lemma used (s : Session i) (l) : (run s l).Used :=
  (g.timely l).used _

lemma recycle {s : Session i} (h : Trial s) (l) :
    (run s l).Recycled (distant s l) := by
  have b := g.feedback s h
  cases l
  · exact b.water0
  · exact b.waterM
  · exact b.water1
  · exact b.water2

lemma sewn : TripFeed.Sewn i := by
  cases g.charted
  constructor
  · intro s _
    exact (g.used s .arrive).posed.accepted
  · intro s _
    exact congrArg₂ (· + ·) ((g.used s .sail).start.trans (entry_sail _))
      ((g.used s .toMain).start.trans (entry_toMain _))
  · intro s _
    have pass : (run s .sail).lands = (run s .issue).cargo := rfl
    change (run s .sail).q _ + (run s .toMain).q _ = _
    rw [add_comm, (g.used s .toMain).posed.landed, run_pose,
      (g.used s .sail).posed.pass, pass, ← (g.used s .issue).start, Leg.start, time13]
    rfl
  · intro s t _ _ hk
    have tie : (run t .arrive).cargo = (run s .issue).lands := hk
    rw [← run_pose s .issue]
    exact ((g.used t .arrive).start.trans (congrArg _ tie)).trans
      (g.used s .issue).posed.issued.symm

lemma dawn : Extra i (tripQ (padRun i) .issue 1) := by
  cases g.charted
  have still (l) := (run_gust (padRun i) l).trans g.still
  have ht : (1 : ℝ) ∈ span .issue := right_mem_Icc.mpr (Leg.start_lt_stop _).le
  have fee := (g.used _ .sail).preload (g.used _ .issue) g.snap
    (g.recycle (Swept.pad i) _) (g.recycle (Swept.pad i) _) (still _) (still _) g.entry rfl ht
  exact (fee.weaken (show skim i ≤ high 947.9 i by bank)).order (by decide)

lemma cheap_jet (s : Session i) (k) {t} (ht : t ∈ k.leg) :
    JetBoundOn m 1 1 (tripQ s k t) univ (high 933 i)⁻¹ := by
  cases g.charted
  rw [parts, Finset.sum_fn]
  refine JetBoundOn.weaken (JetBoundOn.sum (B := fun _ => skim i) (fun n _ =>
    (g.used s _).jet (by rw [part_span]; exact ht))) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  bank [card_parts k]

lemma billed (s : Session i) (k : Passage) {t} (ht : t ∈ k.leg) : Billed i (tripQ s k t) := by
  cases g.charted
  have src : Source (tripQ s k t) := by rw [parts]; exact .sum (fun _ => (run s _).source t) _
  have bill := g.cheap_jet s k ht
  refine ⟨src.smooth, src.sol, ?_, bill.weaken (by bank), fun x =>
    (bill x trivial).norm_le.trans (by bank)⟩
  intro x hx
  by_contra! h
  apply hx
  rw [parts, Finset.sum_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_contra hn
  have act := (run s _).support t hn
  have fit := (g.used s _).posed.at_active (by rw [part_span]; exact ht) act
  exact h (fit.1.trans (by bank))

lemma good : TripFeed.Good i := by
  cases g.charted
  constructor
  · exact fun _ k _ ht => g.billed _ k ht
  · intro s _ t ht x hx
    have v := g.used s .issue
    have off : x ∈ ((run s .issue).active t)ᶜ := by
      have ht' : t ∈ span .issue := (leg_span .issue) ▸ (show t ∈ (passage .issue).leg from ht)
      intro hn
      have low := ((v.posed.at_active ht' hn).2 rfl).1
      exact (by norm_num : (0.001 : ℝ) ≤ 0.10).not_gt (hx.trans_lt low)
    filter_upwards [((run s .issue).active_closed t).isOpen_compl.mem_nhds off] with y hy
    exact not_not.mp fun hn => hy ((run s .issue).support _ hn)
  · intro s _ x hx
    by_contra h
    have v := g.used s .issue
    have endpt : (1 : ℝ) ∈ span .issue := right_mem_Icc.mpr (Leg.start_lt_stop _).le
    have high := ((v.posed.at_active endpt ((run s .issue).support _ h)).2 rfl).2 rfl
    exact (by norm_num : (0.95 : ℝ) < 0.999).not_ge (le_trans high hx)
  · intro s s' j k _ _ past ht _
    rw [parts, parts]
    exact Finset.sum_congr rfl fun n _ =>
      ((g.timely _).past past).q (by rw [part_span]; exact ht) le_rfl

lemma mild : TripFeed.Mild i := by
  cases g.charted
  constructor
  intro s _ k t ht
  have hp := Ico_subset_Icc_self ht
  have hj := g.cheap_jet s k hp
  refine (g.body.cheap_bs
    (fun x hx => le_trans ((g.billed s k hp).support hx) (show 0.8 * acr 1067 i ≤ rc i by bank))
    ((hj.order (by decide)).weaken (by bank))
    (fun x => (hj x trivial).norm_le.trans (by bank))).weaken (by bank)

lemma fax_osc (s : Session i) (l : Leg) {a j t} (ht : t ∈ slice i a j) :
    ‖(run s l).fax t - (run s l).fax (time i a j)‖ ≤ chilly 0.1 i := by
  have f := (g.timely l).fax
  rcases a with _ | a
  · exact f.quiet s j t ht
  · have late : 1 ≤ time i (a + 1) j :=
      (time_issue i).symm.trans_le (time_compare (by omega))
    rw [f.support s t (fun h => h.2.not_ge (late.trans ht.1)),
      f.support s _ (fun h => h.2.not_ge late), sub_self, norm_zero]
    exact (Real.exp_pos _).le

variable [KernelTheory]

/-- We even get exact agreement for the outer peek. -/
lemma peep : TripFeed.Peep i := by
  cases g.charted
  constructor
  · intro s _ k
    constructor
    · intro t ht
      rw [sent]
      refine Finset.sum_eq_zero fun n _ => ?_
      have e := (run s (part k n)).dew_off g.snap (t := t) (by rw [part_spin]; exact ht)
      exact congrArg (·.2.1) e
    · intro a j t _ ht x
      rw [sent, sent]
      refine (SolX.norm_apply_le (_ - _) x).trans ?_
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le_of_le _ (fun n _ => g.fax_osc s (part k n) ht)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      bank [card_parts k]
  · intro s _ k t ht x hx
    suffices e : biotSavart 0 (tripQ s k t) x = TripFeed.broadcast s k t x by
      rw [e, sub_self, norm_zero]; exact (Real.exp_pos _).le
    let ev : Raw.Message i →ₗ[ℝ] R3 := ⟨⟨fun f => f x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    change _ = ev _
    rw [parts, Source.bs_sum (fun _ => (run s _).source t), Finset.sum_apply, sent, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have p := (g.used s (part k n)).posed
    have ht' : t ∈ spin (part k n) := by rw [part_spin]; exact ht
    exact (p.fax_now g.snap ht' (p.exterior (Ico_subset_Icc_self ht') hx)).symm

section Velocity

variable (s : Session i) {l : Leg} {t : ℝ}

omit [KernelTheory] in
lemma incoming (ht : t ∈ spin l) :
    (run s l).incoming t = TripFeed.across s (passage l) t := by
  rw [Voyage.incoming, Voyage.wallIn, (run s l).beacon_eq]
  split
  next e =>
    subst l
    rw [(g.used s _).posed.issue ht]
    rfl
  next ne =>
    have e : ⇑((0 : RawFax i) t) = (0 : Flow) := rfl
    rw [e, Ribbon.Seat.turn_zero, smul_zero]
    cases l <;> first | rfl | contradiction

lemma bs_near (ht : t ∈ spin l) (j) {u} (hu : ‖u‖ ≤ CapsuleExposure.tripWidth i) :
    let x := ((run s l).seat t j).place u
    biotSavart 0 (tripQ s (passage l) t) x = biotSavart 0 ((run s l).q t) x + distant s l t x := by
  cases g.charted
  have plus : biotSavart 0 (tripQ s .sail t) =
      biotSavart 0 ((run s .sail).q t) + biotSavart 0 ((run s .toMain).q t) :=
    ((run s _).source t).bs_plus ((run s _).source t)
  let p l := (g.used s l).posed
  cases l
  · exact (add_zero _).symm
  · simp only [passage, plus, Pi.add_apply]
    rw [← (p .sail).alongside g.snap (p _) (.inr ⟨rfl, rfl⟩) ht j hu, add_comm]
    rfl
  · simp only [passage, plus, Pi.add_apply]
    rw [← (p .toMain).alongside g.snap (p _) (.inl ⟨rfl, rfl⟩) ht j hu]
    rfl
  · exact (add_zero _).symm

lemma match_velocity (ht : t ∈ spin l) (j) (u) (hu : ‖u‖ ≤ CapsuleExposure.tripWidth i) :
    let x := ((run s l).seat t j).place u
    TripFeed.drift s (passage l) t x =
      (run s l).velocity t (distant s l t) x := by
  dsimp only [TripFeed.drift, Voyage.velocity, Voyage.base, Pi.add_apply]
  rw [g.incoming s ht, run_pose, run_gust, g.bs_near s ht j hu]

end Velocity

lemma spot {s : Session i} (h : Trial s) {l : Leg} {t} (ht : t ∈ spin l) (j x) :
    ((run s l).piece j).Fits (TripFeed.dust i) (PhysicalCascade.viscosity i)
      (FrameRegistration.Raw.α (PoseLine.bundle s) t)
      t (TripFeed.drift s (passage l) t) x (TripFeed.clear i (passage l) t x) := by
  cases g.charted
  rw [← run_pose s l]
  refine (g.used s l).fits g.snap (g.recycle h l) ht j (g.match_velocity s ht j) ?_ x
  intro z hz
  have fit := (g.used s l).posed.fit (Ico_subset_Icc_self ht) j (hz.trans Raw.radius_width)
  refine ⟨fit.1.trans (by bank), fun e => (fit.2 ?_).1.le.trans (by norm_num)⟩
  cases l <;> simp only [passage] at e <;> cases e
  rfl

lemma motion {s : Session i} (h : Trial s) : TripFeed.Motion s := by
  cases g.charted
  constructor
  · intro t ht y hy
    have hs : t ∈ spin .issue := by rw [← leg_spin]; exact ht
    exact (g.used s .issue).posed.wall_fee g.snap g.early (g.feedback s h).wall hs hy
  · intro k
    refine ⟨{
      Cell := Σ n, Port (part k n) i
      piece := fun j => (run s _).piece j.2
    }, ?_⟩
    constructor <;> dsimp only
    · rw [Fintype.card_sigma, Nat.cast_sum]
      refine (Finset.sum_le_sum (fun n _ => Widths.card (part k n))).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_sub_iff_add_le]
      bank [card_parts k]
    · intro t _
      rw [Finset.sum_apply, Fintype.sum_sigma, parts]
      simp only [Voyage.q_sum]
    · rintro ⟨n, j⟩
      have bill := (g.used s (part k n)).good j
      rw [← begin_leg, ← end_leg, passage_part] at bill
      exact bill
    · rintro ⟨n, j⟩ t ht x
      have bill := g.spot h (l := part k n) (by rw [part_spin]; exact ht) j x
      rw [passage_part] at bill
      exact bill

end Book
end

section

variable [Scale] [Params] [Width] [Roster] [PacketTravel.Direct] [Reservation] [Gimbal]
variable [SlotSession] [PoseLine] [Command] [Intake] [Departure] [Lighthouse] [Midpoint] [TripFeed]

/-- Identify each passage with the desk voyage(s) producing it. -/
public class Manifest : Prop where
  dock {i} (s : SlotSession.Session i) : TripFeed.tripQ s .dock = (Dock.voyage s).q
  sail {i} (s : SlotSession.Session i) : TripFeed.tripQ s .sail = (Sail.side s).q + (Sail.direct s).q
  issue {i} (s : SlotSession.Session i) : TripFeed.tripQ s .issue = (Issue.voyage s).q

end

public theorem feed [KernelTheory] :
    WStep (Dock.Record Sail.Record Issue.Record
          PodLaw DirectOk Secure Roster.Sound DirectLands ThroughBooking Count
          Census Airspace.Permit PhysicalCascade.Echo
          Classic Main.Downbeat.Ready Wet.SnapLaw CavityDisplay.Deals
          Closed Cabled Preselected Departure.Stoked)
      (TripFeed Helm.Manifest TripFeed.Clear : TripFeed.Moving) := by
  filter_upwards [eventually_isSeparated]
  intros
  have a := Dock.Record.desk
  have b := Sail.Record.desk
  have c := Issue.Record.desk
  subst_vars
  let arr := Dock.desk
  let mid := Sail.desk
  let post := Issue.desk
  have chart : Ev i, Charted i := by
    filter_upwards [eventually_funded, widths, charts, lines, Airspace.berths, Classic.good]
      with i f w c l r s
    exact ⟨inferInstance, f, w, c, l, r, s⟩
  have book : Ev i, Book i := by
    filter_upwards [chart, Dock.Record.timely, Sail.Record.timely, Issue.Record.timely,
      Closed.good, Wet.SnapLaw.good, Main.Downbeat.Ready.times,
      CavityDisplay.Deals.good, Departure.Stoked.high]
      with i h d m r fb w e b high
    have blank := Preselected.blank i
    refine ⟨h, ?_, fb, w, e.2, b, funext (Cabled.blank blank), high _ blank⟩
    exact fun
      | .arrive => d
      | .sail => m.1
      | .toMain => m.2
      | .issue => r
  let := journeys
  exact ⟨journeys, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    ⟨book.mono fun _ g => ⟨g.good, g.sewn, g.peep, g.mild, g.dawn⟩⟩,
    ⟨book.mono fun _ g _ => g.motion⟩⟩

end StableCascade.Helm

end

end OAI.MathematicalPhysics.NavierStokes
