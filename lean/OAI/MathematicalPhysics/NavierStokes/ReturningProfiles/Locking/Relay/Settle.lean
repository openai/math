module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay.Output
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.HorizonStage
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.FaresTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.KindlingOutput
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.HelmFeed
import Mathlib.Analysis.SpecificLimits.Basic
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates

/-!
# Settle each passage

In a challenge, with bills already paid up to the start
of the passage, pay through it (§11).

* Dock: even a low packet challenge comes with the handled
  absolute ceiling (by validity of all the runs).
* Sail: parallel trip feedback (direct → side and vice versa).
  Entry at high grades already.
* Issue: use late prices. Water wall emission even at
  half price, to close late feedback onto Main.

Output interfaces and report on all passages in
[Output](Output.lean).
-/

open OAI.Analysis.AsymptoticField
open SeparatedParameters Tropical OAI.MathematicalPhysics.NavierStokes.Restart.IV
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay

open VorticityPreparation.Asymptotic StableCascade.CapsuleExposure StableCascade.CascadeTransport
  StableCascade.Helm StableCascade.Mesh StableCascade.PacketTravel Fares
open scoped Analysis.VectorCalculus.FastVector

/-!
## Absorbing a feedback cost without small-denominator losses

Used for the trip's internal water lines. After paying individual high
grades at all three runs, inflate change prices by `2^n` (and defect
prices by its square). This fits any finite set of costs for large `n`.
But while the prices are inflated, one application of the voyage
estimate pays the required feedback costs one notch cheaper. We can
walk all the way back to zero, no iteration of the voyage itself and
no price depending on mesh length.
-/

section

open Filter

def inflate (P : Sec) (n : ℕ) : Sec := P.scale (2 ^ n) (by positivity)

lemma absorb (P : Sec) (Fits : Sec → Prop)
    (start : ∀ᶠ n in atTop, Fits (inflate P n))
    (step : ∀ n, Fits (inflate P (n+1)) → Fits (inflate P n)) : Fits P := by
  have init : inflate P 0 = P := by ext <;> simp [inflate, Sec.scale]
  obtain ⟨n, hn⟩ := start.exists
  rw [← init]
  induction n with
  | zero => exact hn
  | succ n ih => exact ih (step n hn)

lemma loosen (P : Sec) (n : ℕ) : P.Relax 1 (inflate P n) 1 :=
  .into (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
    (by rw [mul_one]; exact one_le_pow₀ (one_le_pow₀ (by norm_num)))

lemma discount [Scale] [p : Params] [Separated p] (i : ℕ) [Tropical.Funded i] (P : Sec) (n : ℕ) :
    (inflate P (n+1)).Relax (Fares.gain i) (inflate P n) 1 := by
  have h : (0:ℝ) < 2 ^ n := by positivity
  apply Sec.Relax.both <;> rw [pow_succ _ n] <;> bank [h]

lemma grow : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

lemma eventually_cost (P : Sec) (b : Prong → ℝ) :
    ∀ᶠ n in atTop, ∀ l, b l ≤ (inflate P n).cost l * 1 := by
  have h l := (grow.const_mul_atTop (P.cost_pos l)).eventually (eventually_ge_atTop (b l))
  filter_upwards [h .fst, h .snd] with n ha hb l
  rw [mul_one]
  cases l
  · exact ha
  · exact hb

lemma eventually_defect (P : Sec) (b : ℝ) :
    ∀ᶠ n in atTop, b ≤ (inflate P n).d * 1 := by
  simp only [mul_one, inflate, Sec.scale]
  exact ((grow.atTop_mul_atTop₀ grow).const_mul_atTop P.d_pos).eventually
    (eventually_ge_atTop b) |>.mono fun n h => by rw [sq]; exact h

lemma eventually_bill (P : Sec) {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E] (x : Fork → E) :
    ∀ᶠ n in atTop, (inflate P n).Bill 1 x := by
  filter_upwards [eventually_cost P (‖chg · x‖), eventually_defect P ‖bend P.t x‖]
    with n a b
  exact ⟨a, b⟩

end

/-!
## Paying for self interaction

Before using second-order control on an entire voyage we must
finance it on `water`, including feedback from that same voyage.
Water also carries the emission of the opposite leg while two legs
sail in parallel.

1. Fares uses the exact sample ties to bootstrap
   the higher individual grades across a finite passage.
2. For secant estimates we pay the whole leg at once. Bootstrap by
   **inflating** the fork price; visibility permits absorbing the
   costs of internal feedback. For an opposing pair of voyages
   inflate the prices together.

No cost exponential in the number of samples and no loss depending
on the shortest chord length.
-/

section

open StableCascade.MemoryGeometry StableCascade.Calendar Filter Set
open StableCascade.PhysicalCascade (m)

variable [Scale] [p : Params] [Width] {i : ℕ}
variable {P : Sec} {l : Leg}

omit [Scale] [Params] [Width] in
lemma finance_near (P : Sec) (k : ℕ) (x : Fork → Breeze m) :
    ∀ᶠ n in atTop, ∀ t, (inflate P n).Spray k 1 (fun b => x b t) := by
  filter_upwards [eventually_cost P (fun l => ‖(chg l x).atOrder k‖),
    eventually_defect P ‖bend P.t x‖] with n a b t
  exact ⟨fun l => ((Breeze.norm_le_iff _).mp (a l)) t, (Breeze.norm_le_iff _).mp b t⟩

lemma finance (P : Sec) (kd : ℕ) (v : Fork → Voyage l i) :
    ∀ᶠ n in atTop, WaterBid (inflate P n) kd v :=
  (eventually_all.mpr fun j => finance_near P kd (fun b => (v b).water.1 j)).and
    (eventually_bill P (fun b => (v b).water.2))

variable [Roster] [PacketTravel.Direct] [Reservation] [Gimbal] [Wet] [FrameRegistration.Score] [Calendar]

/-- Receive the leg's near emission and a remote fax, on left samples only. -/
structure Receives (v : Fork → Voyage l i) (fax : Fork → RawFax i) : Prop where
  support (b) : ∀ t ∉ Ico 0 1, waterAt (v b).water t = 0
  fed (b) : (v b).Recycled (fax b)

variable {kb kd : ℕ} {A : ℝ} {v : Fork → Voyage l i} {fax : Fork → RawFax i}

omit [FrameRegistration.Score] in
lemma Receives.transfer (h : Receives v fax) {Q M} (r : P.Relax M Q 1)
    (near : ∀ j t, P.Spray kd M (fun b => (v b).near j t)) (far : P.Bill M fax) :
    WaterBid Q kd v := by
  suffices h : ∀ t, (∀ j, Q.Spray kd 1 (fun b => (v b).water.1 j t)) ∧
      Q.Bill 1 (fun b => (v b).water.2 t) from
    ⟨fun j t => (h t).1 j, .smTime fun t => (h t).2⟩
  intro t
  by_cases ht : t ∈ Ico 0 1
  · obtain ⟨n, ht⟩ := exists_slice (show t ∈ Age.R.window i 0 by
      rwa [Age.R.window, Age.Clock.window_zero])
    have e b := (h.fed b).read n t ht
    constructor
    · intro j
      have e' b : (v b).water.1 j t = (v b).near j (time i 0 n) :=
        congrArg (fun x => x.1 j) (e b)
      simp only [e']
      exact ⟨fun l => ((near ..).diff l).trans (r.cost l), by
        rw [← r.same]; exact (near ..).defect.trans r.d⟩
    · have e' b : (v b).water.2 t = fax b (time i 0 n) := congrArg Prod.snd (e b)
      simp only [e']
      exact (far.relax r).atTime _

  · have en b j : (v b).water.1 j t = 0 := congrArg (fun x => x.1 j) (h.support b t ht)
    have ef b : (v b).water.2 t = 0 := congrArg Prod.snd (h.support b t ht)
    simp only [en, ef]
    refine ⟨fun _ => ⟨fun _ => ?_, ?_⟩, ⟨fun _ => ?_, ?_⟩⟩ <;>
      simp [bend, chg, (Q.cost_pos _).le, Q.d_pos.le]

variable [Separated p] [Tropical.Funded i]
variable (r : Resources i)
include r

lemma single (g : Start P kb kd A v) (h : Receives v 0) :
    Costs P kb kd A v := by
  refine r g (.mono le_rfl) h.fed (absorb P (fun P => WaterBid P kd v) (finance ..) fun n w => ?_)
  have one := r g (loosen P _) h.fed w
  refine h.transfer (discount i P n) one.near ?_
  exact (Sec.Bill.const 0).weaken (inv_nonneg.mpr (scalePower_pos ..).le)

lemma pair {l' : Leg} {v' : Fork → Voyage l' i}
    (g : Start P kb kd A v) (g' : Start P kb kd A v')
    (h : Receives v (fun b => (v' b).fax)) (h' : Receives v' (fun b => (v b).fax)) :
    Costs P kb kd A v ∧ Costs P kb kd A v' := by
  suffices w : WaterBid P kd v ∧ WaterBid P kd v' from
    ⟨r g (.mono le_rfl) h.fed w.1, r g' (.mono le_rfl) h'.fed w.2⟩
  refine absorb P (fun P => WaterBid P kd v ∧ WaterBid P kd v')
    ((finance ..).and (finance ..)) fun n w => ?_
  have one := r g (loosen P _) h.fed w.1
  have two := r g' (loosen P _) h'.fed w.2
  exact ⟨h.transfer (discount i P n) one.near two.fax, h'.transfer (discount i P n) two.near one.fax⟩

end

/-!
## Exchange rates by passage

Convert challenge currency to the prices appropriate for the
passage before boarding (the water inputs are handled separately,
above); upon landing convert back.

Each voyage operates with unit multipliers for packet and pose
changes and defects, allowing it to issue the needed warranties
for self-interaction and other emissions. `Exchange` specifies
what this costs in passage ingress and landing.
-/

section

open StableCascade.PhysicalCascade Set

variable [Scale] [p : Params] [Width] {i : ℕ}
variable {l : Leg} {v : Fork → Voyage l i}

/- Preparation only rearranges pose parameters, inserts beacon and
fills in constants. -/
set_option synthInstance.maxSize 2000 in
lemma prep {Q : Sec} (h : Q.Bill 1 (fun b => (v b).pose))
    (g : Q.Bill 1 (fun b => (v b).proxy)) :
    Q.Bill 1 (fun b => (v b).prep) := by
  have const {E : Type} [SeminormedAddCommGroup E] [Module ℝ E] (x : E) :
      Q.Bill 1 (fun _ => x) := (Sec.Bill.const x).weaken zero_le_one
  have a := h.snd.fst.snd
  have b := h.snd.snd.fst
  have c := h.snd.snd.snd
  have d := const (Raw.defaultChart 1)
  cases l with
  | arrive =>
      exact .prod (const _) (.prod (const _) (.prod (const _) (.prod a (const _))))
  | toMain =>
      exact .prod (.prod b.fst.snd (.prod b.snd.fst.fst d))
        (.prod b.snd.fst.snd (.prod b.snd.snd (.prod b.fst.fst (const _))))
  | sail =>
      exact .prod (.prod b.fst.snd (.prod d d))
        (.prod (const _) (.prod (const _) (.prod b.fst.fst (const _))))
  | issue =>
      exact .prod (.prod c.fst.snd (.prod c.snd.fst.fst c.snd.snd))
        (.prod c.snd.fst.snd (.prod (const _) (.prod c.fst.fst g)))

/-- Absolute cargo `A` and multiplier `M` at ingress,
`B` and `N` once ashore. -/
structure Exchange (i : ℕ) (A M B N : ℝ) : Prop where
  rate : high 880 i ≤ M
  ceiling : M ≤ high 946 i
  room : A + 1 ≤ cargoMax i
  base : high 904 i * A ≤ B
  cost : M ^ 2 * high 930 i ≤ N

namespace Exchange

variable {A M B N : ℝ}
variable (e : Exchange i A M B N)
include e

omit [Width] in
abbrev pay (P : Sec) : Sec :=
  P.scale M ((scalePower_pos ..).trans_le e.rate)

variable [Separated p]

omit [Width] in
-- bank needs a funded scale even just for search.
lemma redeem [Tropical.Funded i] (P : Sec) : (e.pay P).Relax (high 930 i) P N :=
  .out (by bank [e.rate, e.cost]) e.cost

variable [MemoryGeometry.Roster] [PacketTravel.Direct] [Reservation] [Gimbal]

section
variable [Tropical.Funded i] [Wet] {P : Sec} {kb kd : ℕ}
variable (h : Costs (e.pay P) kb kd A v)
include h

lemma lands :
    P.Cargo (route l) (CascadeTransport.lands l) kb kd B N (fun b => (v b).lands) :=
  h.lands.relax e.base (e.redeem P)

lemma q (hb : kb = m+2) (hd : kd = m+1) {t} (ht : t ∈ Leg.span l) :
    P.Jets (m+2) (m+1) m 1 N (fun b => (v b).q t) univ :=
  (h.q hb hd t ht).relax le_rfl ((Sec.Relax.mono (by bank)).trans (e.redeem P))

end

variable [Calendar] [Almanac] [Markers]
  [SlotSession] [Swept] [Intake] [Command] [PoseLine] [FrameRegistration.Score]

set_option synthInstance.maxSize 2000 in
lemma board [Tropical.Funded i] {c : Challenge i} (stage : Horizon.Stage c) (full : Bool)
    (used : ∀ b, (v b).Used)
    (pose : ∀ b, (v b).pose = PoseLine.bundle (c.s b))
    (gust : ∀ b, (v b).gust = Mesh.gust (c.s b))
    (cargo : c.P.Cargo (route l) (embarks l) (kb full) (kd full) A M (fun b => (v b).cargo))
    (proxy : (e.pay c.P).Bill 1 (fun b => (v b).proxy)) :
    Start (e.pay c.P) (kb full) (kd full) A v := by
  have more : c.P.Relax M (e.pay c.P) 1 := .into (by rw [mul_one]) (by bank [e.rate])
  refine
    { kb_lo := by cases full <;> decide
      kb_hi := by cases full <;> decide
      kd_lo := by cases full <;> decide
      kd_hi := by cases full <;> decide
      used := used
      cargo := cargo.relax le_rfl more
      room := e.room
      gust := ?_
      gust_support := ?_
      prep := prep ?_ proxy
      small := ?_ }
  · intro t _
    simp only [gust]
    exact (stage.gust t).relax (by bank) ((Sec.Relax.mono (by bank [e.rate])).trans more)
  · intro b t _
    rw [gust]
    exact fun _ hx => (stage.gust_support b t hx).trans (by bank)
  · simp only [pose]
    exact stage.bundle.relax ((Sec.Relax.mono e.rate).trans more)
  · intro a
    change c.P.cost a * M ≤ _
    bank [c.small.cost a, e.rate, e.ceiling]

end Exchange

end

/-! ## Assembly on challenge sessions -/

open StableCascade.PhysicalCascade Horizon

public theorem dock :
    WStep (Closed Intake.Charged Manifest Versatile StageReady Dock.Record) (: Docked) := by
  filter_upwards [eventually_isSeparated]
  intros
  have eq := Dock.Record.desk
  subst_vars
  let := Dock.desk
  constructor
  filter_upwards [eventually_funded, Versatile.fares, Closed.good, StageReady.good,
    Dock.Record.timely] with i _ r walls stage time c
  have e : Exchange i (high 929.8 i) (high 900 i) (high 929.9 i) (high 930.1 i) := by
    constructor <;> bank
  have cargo : c.P.Cargo .late .issue c.kb c.kd (high 929.8 i) (high 900 i)
      (fun b => Intake.packet (c.s b)) := by
    refine Sec.Cargo.mono ?_ le_rfl (show 1 ≤ _ by bank)
    unfold Challenge.kb Challenge.kd
    cases g : c.full with
    | true => exact c.packetFull g
    | false => exact c.packet.cargo fun j => ((time.used _).ready.fare j).trans (by bank)
  have dry := e.board (v := fun b => Dock.voyage (c.s b)) (stage c) c.full
    (fun _ => time.used _) (fun _ => rfl) (fun _ => rfl)
    cargo ((Sec.Bill.const 0).weaken zero_le_one)
  have costs := single r dry ⟨fun _ => (Intake.Charged.water0 i).support _,
    fun b => (walls _ (c.trial b)).water0⟩
  refine ⟨e.lands costs, ?_⟩
  intro full t ht
  simp only [Manifest.dock]
  exact (e.q costs (by rw [full]; rfl) (by rw [full]; rfl) (by rw [← leg_span]; exact ht)).weaken
    (by bank) (by bank)

public theorem sail :
    WStep (Closed Intake.Charged Manifest Versatile StageReady Sail.Record SparkReady)
      (: Sailed) := by
  filter_upwards [eventually_isSeparated]
  intros
  have eq := Sail.Record.desk
  subst_vars
  let := Sail.desk
  constructor
  filter_upwards [eventually_funded, Versatile.fares, Closed.good, StageReady.good,
    Sail.Record.timely, SparkReady.good] with i _ r walls stage time spark c
  have e : Exchange i (high 929.45 i) (high 944.9 i) (high 929.5 i) (high 944.95 i) := by
    constructor <;> bank
  have s := e.board (v := fun b => Sail.side (c.s b)) (stage c) true
    (fun _ => time.1.used _) (fun _ => rfl) (fun _ => rfl)
    (spark c).side ((Sec.Bill.const 0).weaken zero_le_one)
  have d := e.board (v := fun b => Sail.direct (c.s b)) (stage c) true
    (fun _ => time.2.used _) (fun _ => rfl) (fun _ => rfl)
    (spark c).direct ((Sec.Bill.const 0).weaken zero_le_one)
  obtain ⟨s', d'⟩ := pair r s d
    ⟨fun _ => (Intake.Charged.water1 i).support _, fun b => (walls _ (c.trial b)).water1⟩
    ⟨fun _ => (Intake.Charged.waterM i).support _, fun b => (walls _ (c.trial b)).waterM⟩
  refine ⟨e.lands d', e.lands s', ?_⟩
  intro _ t ht
  simp only [Manifest.sail, Pi.add_apply]
  exact ((e.q s' rfl rfl (by rw [← leg_span]; exact ht)).add
    (e.q d' rfl rfl (by rw [← leg_span]; exact ht))).weaken (by bank) (by bank)

public theorem issue :
    WStep (Closed Intake.Charged Manifest Versatile StageReady Issue.Record Sailed Radiance)
      (: Issued) := by
  filter_upwards [eventually_isSeparated]
  intros
  have eq := Issue.Record.desk
  subst_vars
  let := Issue.desk
  constructor
  filter_upwards [eventually_funded, Versatile.fares, Closed.good, StageReady.good,
    Issue.Record.timely, Sailed.good, Radiance.good] with i _ r walls stage time sailed main c
  have e : Exchange i (high 929.5 i) (high 945 i * high 931 i) (high 929.6 i) (high 946 i) := by
    constructor <;> bank
  have dry := e.board (v := fun b => Issue.voyage (c.s b)) (stage c) true
    (fun _ => time.used _) (fun _ => rfl) (fun _ => rfl)
    ((sailed c).pass.mono le_rfl (by bank))
    ((main c).proxy.relax (.both (by bank) (by bank)))
  have costs := single r dry ⟨fun _ => (Intake.Charged.water2 i).support _,
    fun b => (walls _ (c.trial b)).water2⟩
  refine ⟨e.lands costs, costs.wall.relax (.both (by bank) (by bank)), ?_⟩
  intro _ t ht
  simp only [Manifest.issue]
  exact (e.q costs rfl rfl (by rw [← leg_span]; exact ht)).weaken (by bank) (by bank)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay
