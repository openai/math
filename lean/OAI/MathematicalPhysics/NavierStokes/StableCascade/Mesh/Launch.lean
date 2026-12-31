module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Walls
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Display
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Raw slot synthesis (Paper IV GP)

From the reserve prices and centering (see Walls):

* `sessions`: start the open-wall plays, charge for the input wires.
* `feedback`: after through-play bills, close internal feedback and
  improve session prices.

Then `assemble` and `success` (using displays):
we can pay for
*slot causality* at knot cuts from message chronology;
*legality* including year-start preload tests from displays,
via absolute centering;
*Taylor* on the encoded ports by the calibrated rider.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Mesh

open Analysis.AsymptoticField Calendar Budget RegularStages ControllerOperation CascadeTransport
open SlotShape (rateAt regAt singAt)
open scoped FastCol Fast Arrow.RawVS FastTide

/-!
## Building the open-wall slot

A session is a row of primary inputs and a wall tape. We generate
the input wires with the needed timing, authorize model calculations
through the calibrated rider and allocate payments for the rest
of the slot.
-/

namespace OpenPlay

variable [Scale] [p : Params] [Width] [Calendar] {i : ℕ}

abbrev Scene (i : ℕ) := Row i × Tape i

/-! ### Comparison request: encode the *trimmed* port deviations -/

theorem request (x : ∀ i, Row i) :
    ∃ z, Packs (fun i => (x i).1.trim) z ∧ ‖z‖ ≤ Real.exp (-radiusLog) :=
  Emb.packs_ball pack (holds_of_all fun i => (x i).1.norm_trim)

def ask (s : ∀ i, Scene i) : Freight :=
  (request (fun i => (s i).1)).choose

/-! ### Preparing the walls -/

variable [Anchor]

open Classical in
def record (l : Knot i) (v : TideValue i) :=
  if Fits v (Anchor.tape i l) then v else Anchor.tape i l

def importWalls (s : Scene i) : RawTide i :=
  ocean (fun l => record l (s.2 l))

theorem room (s : Scene i) : Room (importWalls s) (ocean (Anchor.tape i)) := by
  intro t
  rw [importWalls, tideAt_ocean, tideAt_ocean]
  rcases year_cases i t with ⟨l, hl⟩ | ht
  · rw [hold_eq _ hl, hold_eq _ hl]
    unfold record
    split
    · assumption
    · exact Fits.refl _
  · rw [hold_zero _ ht, hold_zero _ ht]
    exact Fits.refl _

variable [Activation.Screens] [Saddle] [Center]

theorem represent (s : ∀ i, Scene i) :
    ∃ w, Represents (fun i => importWalls (s i)) w ∧
      gap w (target 0) ≤ Real.exp earlierBudget :=
  gap.of_room Center.tide (fun _ => room _)

/-! ### Setting up subscriptions -/

def TapeSame {i} (u v : Tape i) (a j : ℕ) : Prop :=
  ∀ l : Knot i, Before 0 l a j → Positive i l → u l = v l

def cost (s : ∀ i, Scene i) : ℝ := errorBill (represent s).choose (target (ask s))

local instance lab : SlotSession where
  Session := Scene
  nonempty _ := ⟨(0, Anchor.tape _)⟩
  past {i} s s' a j :=
    (shape i).Agree a (baseAt a j) s.1 s'.1 ∧ TapeSame s.2 s'.2 a j
  rate {i} s s' a j := (shape i).Agree a (rateAt a j) s.1 s'.1
  regular {i} s s' a j := (shape i).Agree a (regAt width a j) s.1 s'.1
  singular {i} s s' a j := (shape i).Agree a (singAt a j) s.1 s'.1
  pay d s := prices (cost s) d

local instance bench : Bench := ⟨ask⟩

theorem vouched : Vouched := ⟨fun _ => (request _).choose_spec.2⟩

/-! ### Wire values and chronology -/

def receive {i} (x : Row i) : Port i := envelope (Anchor.port i) x

local instance intake : Intake where
  k s := recv (receive s.1).Ks
  j s := recv (receive s.1).Js
  d s := recv (receive s.1).Ds
  w s := recv (receive s.1).Ws
  packet s := (receive s.1).b
  water0 s := (importWalls s).1
  water1 s := (importWalls s).2.1.1
  waterM s := (importWalls s).2.1.2
  water2 s := (importWalls s).2.2.1
  wall s := (importWalls s).2.2.2

theorem stored (i) {X : Type} [Zero X] (f : TideValue i → X) (hf : f 0 = 0) :
    Stored i (fun s t => f (tideAt (importWalls s) t)) where
  support _ _ ht := by rw [importWalls, tideAt_ocean, hold_zero _ ht, hf]
  held _ j _ ht := by
    have hl := slice_positive ht
    rw [importWalls, tideAt_ocean, hold_eq (j := knot hl) _ ht,
      hold_eq (j := knot hl) (t := time i 0 j) _ (slice_left hl)]
  earlier h t lt := by
    rw [importWalls, importWalls, tideAt_ocean, tideAt_ocean]
    rcases year_cases i t with ⟨l, hl⟩ | ht
    · rw [hold_eq _ hl, hold_eq _ hl, h.past.2 l (slice_before hl lt) (slice_positive hl)]
    · rw [hold_zero _ ht, hold_zero _ ht]

theorem charged : Intake.Charged where
  heldK _ := recv_held _
  heldJ _ := recv_held _
  heldD _ := recv_held _
  heldW _ := recv_held _
  packet h := Envelope.packet _ h.past.1
  regular h := Envelope.regular _ h.past.1
  child h := Envelope.child _ h.past.1
  rate h := Envelope.rate _ h.rate
  reg h := Envelope.reg _ h.regular
  now h := Envelope.now _ h.singular
  water0 i := stored i Prod.fst rfl
  water1 i := stored i (·.2.1.1) rfl
  waterM i := stored i (·.2.1.2) rfl
  water2 i := stored i (·.2.2.1) rfl
  wall i := stored i (·.2.2.2) rfl

/-! ### Authorization -/

theorem low (s : Test) : (fee 954)⁻¹ ≤ cost s := seed ..

theorem water_allowance (s : Test) :
    Approximates Tide0 (pay .arrive s)
      (fun i => (importWalls (s i)).1) (target (spot s)).1 ∧
    Approximates Later (pay .sail s)
      (fun i => (importWalls (s i)).2) (target (spot s)).2 := by
  have hw := (represent s).choose_spec.1
  obtain ⟨a, b⟩ := gap.le_iff.mp (gap_seed (represent s).choose (target (spot s)))
  exact ⟨⟨_, hw.fst, a⟩, ⟨_, hw.snd, b⟩⟩

section
wvariable Rider

theorem ties (s : Test) : Represents (fun i => (Intake.k (s i),
      (Intake.j (s i), Intake.d (s i), Intake.w (s i)), Intake.packet (s i)))
      (model s).recv := by
  have p : Packs (fun i => receive (s i).1) (Saddle.z₀ + spot s) :=
    Center.port.add (request _).choose_spec.1
  unfold model
  have := vouched
  rw [(Vouched.response s).recv]
  exact p.gather

theorem fare : Intake.Fare where
  k s := (ties s).1
  j s := (ties s).2.1.1
  d s := (ties s).2.1.2.1
  w s := (ties s).2.1.2.2
  packet s := (ties s).2.2
  water0 s := (water_allowance s).1
  water1 s := (water_allowance s).2.fst.fst
  waterM s := (water_allowance s).2.fst.snd
  water2 s := (water_allowance s).2.snd.fst
  wall s := (water_allowance s).2.snd.snd

wvariable Running
variable [Separated p]

theorem high (s : Test) : cost s ≤ Real.exp earlierBudget :=
  seed_cap (vouched.small s) (represent s).choose_spec.2

theorem funded : Funded where
  lower d s := (prices.range (low s) d).1
  upper d s := prices.cap (low s) d (high s)
  minus _ := le_rfl
  sail s := prices.sail (low s)
  main _ := le_rfl
  issue _ := le_rfl

end

variable [PhysicalCascade.Almanac]

local instance wire : Command :=
  command fun _ s => s.1.2

theorem cable : Cabled :=
  cabled (fun i (s : Session i) => s.1.2) (fun h _ _ lt => h.past.1.ctrl _ _ lt.stamp)

/-- A tag for the particular session implementation.
An equality in disguise: constructor demands exactly the four indicated
local instances `lab`, `bench`, `wire`, `intake`. Pattern matching lets
us recover them even with many dependent hypotheses. -/
public class inductive Recipe : [SlotSession] → [Bench] → [Command] → [Intake] → Prop where
  | private make : Recipe

end OpenPlay

open OpenPlay

public theorem sessions :
    WStep (Center Rider Running PhysicalCascade.Almanac)
      (SlotSession Funded Bench Vouched Command Cabled Intake Intake.Fare Intake.Charged : Recipe) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  let := lab
  let := bench
  let := wire
  let := intake
  exact ⟨lab, funded, bench, vouched, wire, cable, intake, fare, charged, .make⟩

section
wvariable Recipe

/-- The clipped incoming walls are close to the center. -/
public theorem intake_room {i} (s : SlotSession.Session i) :
    Room (Intake.water0 s, (Intake.water1 s, Intake.waterM s),
      Intake.water2 s, Intake.wall s) (ocean (Anchor.tape i)) := by
  cases ‹Recipe›
  exact room s

end

/-!
## The water-wall sweep

Close the within-slot feedback by a finite sweep of the calendar.
At a positive knot, emitted water can be sampled without knowing
the current tape value. This is used both

1. to solve for the tape (any primary input);
2. to descend causality of session observables through feedback,
   without e.g. sweeping all possible primary prefixes in advance.

The open-play prices ensure that these samples land in the domain
required by the player; post-feedback all prices improve.
-/

namespace Sweep

attribute [local instance] lab bench intake wire
variable [Scale] [p : Params] [Width]
wvariable Center
variable {i : ℕ}

section
variable [Arrival] [Midpoint] [Post]

def peek (x : Row i) (u : Tape i) (j : Knot i) : TideValue i :=
  tideAt (sendTide (x, u)) (time i 0 j)

def tape (x : Row i) : Tape i :=
  (exists_fill wellFounded_lt 0 (peek x)).choose

def route (x : Row i) : Session i := (x, tape x)

local instance swept : Swept where
  Trial s := ∃ x, route x = s
  padRun _ := route 0
  pad _ := ⟨_, rfl⟩

theorem trial (x : Row i) : Trial (route x) := ⟨x, rfl⟩

section
variable (r : Reports i)
include r

/-- Current tape value is not needed to peek. -/
theorem observe {x y : Row i} {u v} {j : Knot i}
    (hj : Positive i j) (h : (shape i).Agree 0 (singAt 0 j) x y) (hu : TapeSame u v 0 j) :
    peek x u j = peek y v j :=
  have past : Past (x, u) (y, v) 0 j :=
    ⟨Nat.zero_le _, hj.lt.le, h.mono (phase (by decide)), hu⟩
  r.sample ⟨⟨⟨past, h.mono (phase (by decide))⟩, h.mono (phase (by decide))⟩, h⟩ hj

theorem sample (x : Row i) {j : Knot i} (hj : Positive i j) :
    tape x j = peek x (tape x) j := by
  have h : (shape i).Agree 0 (singAt 0 j) x x := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  refine (exists_fill wellFounded_lt 0 (peek x)).choose_spec j |>.trans
    (observe r hj h (fun l lt _ => ite_eq_left ?_))
  exact (lt.resolve_left (lt_irrefl 0)).2

theorem same {a j} {x y : Row i} (h : (shape i).Agree a (baseAt a j) x y) :
    TapeSame (tape x) (tape y) a j := by
  intro l
  induction l using (wellFounded_lt (α := Knot i)).induction with
  | h l ih =>
    intro lt hl
    rw [sample r _ hl, sample r _ hl]
    refine observe r hl (h.mono lt.stamp.le) (fun k kl => ih k ?_ (kl.trans lt))
    exact (kl.resolve_left (lt_irrefl 0)).2

section
variable {a j : ℕ} (ha : a ≤ width + 1) (hj : j ≤ K i) {x y : Row i}
include ha hj

theorem past (h : (shape i).Agree a (baseAt a j) x y) : Past (route x) (route y) a j :=
  ⟨ha, hj, h, same r h⟩

theorem rate (h : (shape i).Agree a (rateAt a j) x y) : HasRate (route x) (route y) a j :=
  ⟨past r ha hj (h.mono (phase (by decide))), h⟩

theorem reg (h : (shape i).Agree a (regAt width a j) x y) : HasReg (route x) (route y) a j :=
  ⟨rate r ha hj (h.mono (phase (by decide))), h⟩

theorem now (h : (shape i).Agree a (singAt a j) x y) : Now (route x) (route y) a j :=
  ⟨reg r ha hj (h.mono (phase (by decide))), h⟩

end

/-- In-domain wall samples then give playback with feedback. -/
theorem playback (x : Row i)
    (b : Room (sendTide (route x)) (ocean (Anchor.tape i))) :
    Fed i (tideAt (importWalls (route x))) (tideAt (sendTide (route x))) := by
  refine fed (stored i id rfl) r (fun j hj => ?_)
  have fit := b (time i 0 j)
  rw [tideAt_ocean, hold_eq _ (slice_left hj)] at fit
  rw [importWalls, tideAt_ocean, hold_eq _ (slice_left hj)]
  change record j (tape x j) = _
  rw [sample r x hj]
  exact ite_eq_left fit

end

theorem blank [PhysicalCascade.Almanac] : Preselected := ⟨fun _ _ _ => rfl⟩

/-! ### Price improvement -/

wvariable Rider Running
variable [Separated p] [Vouched] [Arrival.Fare] [Midpoint.Fare] [Post.Fare]

/-- Emitted walls fit the input domain even for open plays. -/
theorem emission_room : Ev i, ∀ s : Session i, Room (sendTide s) (ocean (Anchor.tape i)) := by
  refine holds_all_dep.mpr fun s => ?_
  obtain ⟨y, hy, m⟩ := margin s (low s) (fun _ => rfl)
  exact gap.room hy Center.tide ((gap.triangle ..).trans_lt
    (max_lt (m.trans_le (high s)) (gap_station (Vouched.small s))))

variable [Arrival.Charged] [Midpoint.Charged] [Post.Charged]

theorem fed_trials : Ev i, ∀ s : Session i, Trial s →
    Fed i (tideAt (importWalls s)) (tideAt (sendTide s)) := by
  filter_upwards [reports, emission_room] with i r b
  rintro _ ⟨x, rfl⟩
  exact playback r x (b _)

theorem closed : Closed where
  good := by
    filter_upwards [fed_trials] with i h s hs
    have f := h s hs
    exact ⟨f.fst, f.snd.fst.fst, f.snd.fst.snd, f.snd.snd.fst, f.snd.snd.snd⟩

theorem tight : Tight where
  upper d s hs := by
    obtain ⟨y, hy, m⟩ := margin s (low s) (fun _ => rfl)
    have eq : y = (represent s).choose := by
      refine hy.eq (transferYears (represent s).choose_spec.1 (a := 0.1) (by norm_num) ?_)
      filter_upwards [fed_trials, hs] with i f t using (f _ t).close
    -- Weighted emission error is strictly below seed.
    -- With feedback, the seed must have used the floor.
    rw [eq] at m
    exact prices.floor (low s) d (collapse m)

end

attribute [local instance] swept
variable [PhysicalCascade.Almanac]

/-- Again tag the recipe; this time including internal feedback.
The three play wires as constructor parameters remain abstract; we will
just need their warranties. -/
public class inductive _root_.OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Runs :
    [SlotSession] → [Bench] → [Command] → [Intake] → [Arrival] → [Midpoint] → [Post] → [Swept] →
      Prop where
  | private make [Arrival] [Midpoint] [Post] : Runs

end Sweep

open Sweep

public theorem feedback :
    WStep (Rider Running Vouched Recipe
        Arrival.Fare Arrival.Charged Midpoint.Fare Midpoint.Charged Post.Fare Post.Charged)
      (Swept Tight Preselected Closed : Runs) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  cases ‹Recipe›
  exact ⟨swept, tight, blank, closed, .make⟩

/-! ## Message bill -/

section

open Age Set

variable [Scale]

theorem Approximates.array {A : VS} {α : Type} [Nonempty α] [Fintype α]
    {r} {x : ∀ i, α → A.raw i} {y : α → A.X}
    (h : ∀ a, Approximates A r (fun i => x i a) (y a)) :
    Approximates (VS.of (α → A.X)) r x y := by
  choose z hz b using h
  exact ⟨z, hz, (pi_norm_le_iff_of_nonempty _).mpr b⟩

variable [p : Params] [Calendar] [SlotSession] [Swept]

abbrev responseCost := (fee 952.5)⁻¹

/-- Returning knot values as a centered slot supply. Through-slice pricing
compares its held encoding against epochs of the model supply. -/
private theorem dispatch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Test} (hs : Ev i, Trial (s i)) (a : edge)
    (f : ℕ → ℕ → E) (g : CCad E)
    (h : ∀ l t, Telegraph.Check s a l t →
      Approximates (VS.of (Col E)) responseCost (fun i => f i (l i)) (g (Hyper.mk t))) :
    Approximates (VS.of (CCad E)) responseCost
      (fun i => expand (readLine fun l : Knot i => f i l)) (Age.split a g) := by
  refine Approximates.cad_iff.mpr fun t => ?_
  have test : Hyper.mk t ∈ Ico 0 1 ↔ Ev i, t i ∈ Ico 0 1 := by
    rw [mem_Ico]
    transfer i
    rfl
  rw [Age.split_apply]
  split
  · rename_i ht
    obtain ⟨l, hl⟩ := holds_exists_dep.mp ((test.mp ht).mono fun i hi =>
      (year_cases i _).resolve_right (not_not.mpr hi))
    rw [dnN_mk]
    exact (h (fun i => l i) _ ⟨hs, a.isLt, hl.mono fun _ => dnN_slice.mpr⟩).congr
      (hl.mono fun i hi => (expand_readLine (fun j => f i j) hi).symm)
  · rename_i ht
    exact Approximates.of_represents
      (Represents.zero.congr ((holds_not.mpr (test.not.mp ht)).mono fun _ hi =>
        (expand_zero _ hi).symm))
      (inv_nonneg.mpr (Real.exp_pos _).le)

wvariable Post.Fare Tight Telegraph.Fare Width.Poly

theorem reply [Separated p] {s : Test} (hs : Ev i, Trial (s i)) :
    ∃ y, Packs (fun i => message (s i)) y ∧
      ‖y - Saddle.give (spot s)‖ ≤ responseCost := by
  have k (a : edge) := dispatch hs a (fun i => Telegraph.k (s i) a) _
    (fun _ _ => Telegraph.Fare.k)
  have j (a : edge) := dispatch hs a (fun i => Telegraph.j (s i) a) _
    (fun _ _ => Telegraph.Fare.j)
  have d (a : edge) := dispatch hs a (fun i => Telegraph.d (s i) a) _
    (fun _ _ => Telegraph.Fare.d)
  have w (a : edge) := dispatch hs a (fun i => Telegraph.w (s i) a) _
    (fun _ _ => Telegraph.Fare.w)
  have price : pay .issue s * fee 930 ≤ responseCost := by trop [Tight.upper .issue s hs]
  have b := (Post.Fare.packet s).mono price
  rw [Saddle.give, Ball.dispatch_apply]
  exact (Approximates.array k).prod
    ((Approximates.array fun a => (j a).prod ((d a).prod (w a))).prod b)

end

open ReturningProfiles.Locking

/-! ## Reinserting trial sessions as a raw player -/

section

variable [Scale] [p : Params] [Width] [Calendar]

theorem packs_take (a : Fin (width + 1 + 1)) {x : _ → ∀ i, Port i} {X : _ → Freight}
    (h : ∀ b, Packs (x b) (X b)) :
    Packs (fun i => ZPort.take a (fun b => x b i)) (ZPort.take a X) := by
  refine ⟨fun e => ?_, fun e => ?_, (h a).2.2⟩
  · let k := fun i => expand (i := i) (E := FrameRegistration.HighJet)
    change Emb.Packs k (fun i => if e.val ≤ a.val then (x (ZPort.lag a e.val) i).k e else 0)
      (if e.val ≤ a.val then (X (ZPort.lag a e.val)).k e else 0)
    split
    · exact (h _).1 e
    · exact Emb.packs_zero _
  · change Emb.Packs packJ (fun i => if e.val < a.val then (x (ZPort.lag a (e.val + 1)) i).j e else 0)
      (if e.val < a.val then (X (ZPort.lag a (e.val + 1))).j e else 0)
    split
    · exact (h _).2.1 e
    · exact Emb.packs_zero _

attribute [local instance] lab bench intake wire swept
wvariable Center
variable [Arrival] [Midpoint] [Post] [Telegraph]

variable [PhysicalCascade.Almanac] [PoseLine] [PhysicalCascade.Camera]

local instance engine : Engine where
  movie x := PhysicalCascade.movie (Sweep.route x)
  give {i} x := message (Sweep.route x) - Anchor.port i
  chair := Anchor.port
  op := Saddle.S

theorem encoding : Engine.family.Encoding Packs where
  ball := Emb.packs_ball pack
  zero := Emb.packs_zero _
  iso hx hy _ := (hx.sub hy).norm_le
  take a := packs_take a
  give h := ⟨fun a => (h a.succ).1 a, fun a => (h a.castSucc).2.1 a, (h 1).2.2⟩

variable {i : ℕ}

/-- Message chronology suffices, even when walls are internally solved. -/
theorem causal (hr : Reports i) (post : Post.Given i)
    (sent : ∀ a < PhysicalCascade.maxAge, ∀ l, Positive i l → ∀ s s' : Session i, Trial s → Trial s' →
      Telegraph.Given a l s s') : (Engine.slot i).Causal := by
  intro m x y h
  have cut (a : edge) (l : Knot i) (hl : Positive i l) :=
    sent a a.isLt l hl (route x) (route y) (trial x) (trial y)
  cases m with
  | packet =>
    have agree := past hr (Nat.succ_pos _) (Nat.zero_le _) h
    exact congrArg (fun b => b - (Anchor.port i).b)
      (post.packet agree (one_le_time Nat.one_pos _ _))
  | rate a l =>
    have rate := rate hr a.isLt.le (Nat.le_of_lt_succ l.isLt) h
    have same : ((message (route x)).j a l).2 = ((message (route y)).j a l).2 :=
      Prod.ext (press_eq fun hl => ((cut a l hl).rate rate).1)
        (press_eq fun hl => ((cut a l hl).rate rate).2)
    exact congrArg (fun r => r - ((Anchor.port i).j a l).2) same
  | reg a l =>
    have reg := reg hr a.isLt (Nat.le_of_lt_succ l.isLt) h
    have same : (message (route x)).k a l = (message (route y)).k a l :=
      press_eq fun hl => (cut a l hl).regular reg
    exact congrArg (fun k => k - (Anchor.port i).k a l) same
  | sing a l =>
    have now := now hr a.isLt.le (Nat.le_of_lt_succ l.isLt) h
    have same : ((message (route x)).j a l).1 = ((message (route y)).j a l).1 :=
      press_eq fun hl => (cut a l hl).singular now
    exact congrArg (fun j => j - ((Anchor.port i).j a l).1) same

section

variable {a : edge} {l : Knot i}

theorem linked {x y : Row i} (hx : ‖x.1‖ ≤ outer i) (hy : ‖y.1‖ ≤ outer i)
    (hk : y.1.k a l = (Engine.give x).k a l)
    (hj : x.1.j a l = (Engine.give y).j a l) :
    Linked (route x) (route y) a l := by
  intro hl
  have K : (receive y).k a l = (message (route x)).k a l := by
    rw [receive, envelope, Port.trim_eq hy]
    exact add_eq_of_eq_sub' hk
  have J : (receive x).j a l = (message (route y)).j a l := by
    rw [receive, envelope, Port.trim_eq hx]
    exact add_eq_of_eq_sub' hj
  dsimp only [Intake.k, Intake.j, Intake.d, Intake.w, Sweep.route]
  simp only [recv_time _ a l hl, Port.Ks, Port.Js, Port.Ds, Port.Ws, K, J]
  exact ⟨val_press hl _, val_press hl _, val_press hl _, val_press hl _⟩

theorem posted {x y : Row i} (hy : ‖y.1‖ ≤ outer i) (h : y.1.b = (Engine.give x).b) :
    Posted (route x) (route y) := by
  change (receive y).b = _
  rw [receive, envelope, Port.trim_eq hy]
  exact add_eq_of_eq_sub' h

end

theorem morning (h : Reports i) {x : Row i} (hx : ‖x.1‖ ≤ outer i)
    {a} (ha : a ≤ width + 1) (h₀ : (Engine.slot i).Launch x a) :
    Morning (route x) a := by
  cases a with
  | zero => exact posted hx h₀
  | succ a => exact past h ha (Nat.zero_le _) h₀

theorem connection (x : Row i) (hx : ‖x.1‖ ≤ outer i) :
    Connection x (Sweep.route x) := by
  have h : absolute x = receive x := by rw [receive, envelope, Port.trim_eq hx]; rfl
  refine ⟨trial x, ?_, ?_, ?_, ?_, ?_, rfl, rfl, (add_sub_cancel ..).symm⟩ <;> rw [h] <;> rfl

theorem hub : Hub where
  connect x hx := ⟨_, connection x hx⟩
  pad i := connection 0 (by change ‖(0 : Mesh.Port i)‖ ≤ _; rw [norm_zero]; exact (scalePower_pos ..).le)

wvariable Rider
variable [Tight] [Post.Fare] [Telegraph.Fare] [Vouched] [Separated p]

theorem calibration : Engine.family.Calibration Packs Saddle.S radiusLog where
  encoding := encoding
  pos := Rider.positive
  zero := map_zero _
  coercive := Rider.coercive
  taylor x hx X hX := by
    -- Trial-play calibration: raw inputs pack to the model spot.
    let s : Test := fun i => route (x i)
    have packs : Packs (fun i => (x i).1) (spot s) :=
      (request x).choose_spec.1.congr (hx.mono fun _ => Port.trim_eq)
    rw [Represents.eq hX packs]
    obtain ⟨z, hz, h⟩ := reply (s := s) (holds_of_all fun _ => trial _)
    have t := (Vouched.response s).taylor
    refine ⟨_, hz.sub Center.port, ?_⟩
    have u : ‖z - Saddle.z₀ - (Saddle.give (spot s) - Saddle.z₀)‖ ≤ (fee 952.5)⁻¹ := by
      rw [sub_sub_sub_cancel_right]
      exact h
    exact um_trans (u.trans (by trop [])) (t.trans (by trop []))

variable [PhysicalCascade.Cinema] [PhysicalCascade.Programs]
variable [Arrival.Charged] [Midpoint.Charged] [Post.Charged] [Telegraph.Charged]

theorem ready [Displays] : Ready where
  calibration := calibration
  good := by
    filter_upwards [reports, Displays.good, Post.Charged.good, Telegraph.Charged.good]
      with i hr _ post sent
    exact
      { causal := causal hr post sent
        paid x := PhysicalCascade.Programs.paid.mpr ⟨_, trial x, rfl⟩
        ctrl _ := rfl
        extra _ _ hx ha launch :=
          Display.extra (trial _) (morning hr hx ha launch)
        now _ _ _ _ ha hl q :=
          Display.causal (trial _) (trial _) (now hr ha hl (q.mono (phase (by decide))))
        edge _ _ hx hy _ _ hk hj :=
          Display.adjacent (linked hx hy hk hj)
        issue _ _ _ hy hb :=
          Display.issue (trial _) (trial _) (posted hy hb) }

end

public theorem assemble :
    WStep (Displays Runs Rider Tight Post.Fare Telegraph.Fare Vouched
        Arrival.Charged Midpoint.Charged Post.Charged Telegraph.Charged PhysicalCascade.Programs)
      (Engine Ready : Hub) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  cases ‹Runs›
  exact ⟨engine, ready, hub⟩

public theorem success :
    WStep (Ready PhysicalCascade.Recorded PhysicalCascade.Rendered PhysicalCascade.Patrolled) (: Success) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  intro N hN
  refine ⟨inferInstance, width, KPort.X, JPort.X, (SideQ .issue).X,
    inferInstance, inferInstance, inferInstance,
    inferInstance, Engine.family, Packs, Engine.op, radiusLog, Ready.calibration, ?_⟩
  filter_upwards [Tropical.eventually_funded, Ready.good, PhysicalCascade.priced,
      PhysicalCascade.Recorded.good, PhysicalCascade.Rendered.good, PhysicalCascade.Patrolled.good]
    with i _ _ ⟨b, c⟩ _ _ _
  exact ⟨Certified.causal, b, c.finance hN, _, Certified.legal c⟩

end StableCascade.Mesh

end

end OAI.MathematicalPhysics.NavierStokes
