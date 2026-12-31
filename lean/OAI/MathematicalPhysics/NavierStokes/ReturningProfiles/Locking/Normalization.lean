module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.MeterBoot
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Recovery.Instant
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Scalars


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open PhysicalCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.RegularStages StableCascade.Budget
  StableCascade.Calendar StableCascade.Mesh ReturningProfiles Chronicle ReturningProfiles Set
open scoped Analysis.VectorCalculus.FastVector Fast

section

variable [Scale] [w : Params] [Width] [Calendar] [Almanac] [Markers] [Cinema] [Engine]
/-! ## Output

Comparison estimate in synchronized epochs, uniform in histories
and shift (using earlier epoch for decay). -/

public class Locked (i : ℕ) : Prop where
  uniform : ∃ δ : ℕ → ℝ, ReturningProfiles.Decays δ ∧
    ∀ {p} {x y : Execution i}, x.Sound p → y.Sound p →
    ∀ r e, Match x.toHistory e y.toHistory (e+r) (δ e)

public theorem Locked.sync {i} [Locked i] {p} {x y : Execution i}
    (hx : x.Sound p) (hy : y.Sound p) (r) :
    Synchronized x.toHistory y.toHistory r := by
  obtain ⟨δ, hd, h⟩ := Locked.uniform (i := i)
  exact ⟨δ, hd, h hx hy r⟩

public class EventuallyLocked : Prop where
  good : Ev i, Locked i

variable {i : ℕ}

/-! ## Tests -/

def lag (i : ℕ) := i + maxAge + 2

abbrev duet (x : Execution i) (b : ℕ) (y : Execution i) (c : ℕ) (σ : ℝ) : Duet :=
  ⟨σ, y.chronicle c, x.chronicle b⟩

def Thin (i : ℕ) (d : Duet) : Prop :=
  ∀ a ≤ maxAge, ∀ j ≤ K i, ∀ z ∈ Lens.shell i a j,
    ‖d.dy a j z‖ ≤ (high 960 i)⁻¹

/-- Inputs billed for the slot when comparing with divisor `σ`. -/
structure Dues (x : Execution i) (l : ℕ) (y : Execution i) (r : ℕ)
    (σ : ℝ) : Prop where
  row : RowTest i σ (x.row l) (y.row r)
  born : (duet x l y r σ).Start i
  residual : Thin i (duet x l y r σ)

/-- The full tests, uniformly in the histories. -/
structure Tests (i l : ℕ) (σ : ℝ) : Prop where
  floor : 1 / (2 : ℝ) ^ l ≤ σ
  paid {p} {x y : Execution i} : x.Sound p → y.Sound p → ∀ r,
    Dues x l y (r + l) σ ∧ Match x.toHistory l y.toHistory (r + l) (high 951.7 i * σ)

/-- Comparing suffixes starting at `l` and `r`, using divisor `σ`. -/
structure Band (p : GeoBudget) (x : Execution i) (l : ℕ) (y : Execution i) (r : ℕ)
    (σ : ℝ) : Prop where
  left : x.Sound p
  right : y.Sound p
  gi : GI.Spec i
  unit : σ ∈ Ioc (0 : ℝ) 1
  floor : 1 / (2 : ℝ) ^ min l r ≤ σ
  wind (e) : maxAge + 1 ≤ e → GI.Test p x.toHistory (l + e) y.toHistory (r + e) σ
  dues (b) : Dues x (l + b) y (r + b) σ

variable {p : GeoBudget} {x y : Execution i}

namespace Execution.Sound

variable (h : x.Sound p) [Certified i]
include h

theorem sends (b) : (x.chronicle b).Sends i (x.chronicle (b + 1)) := by
  have small c : ‖(x.row c).1‖ ≤ Mesh.outer i :=
    (h.norm c).trans (div_le_self (scalePower_pos ..).le (by norm_num))
  apply h.good.sends
  rw [h.film b, h.film (b + 1)]
  exact Certified.issue _ _ (small _) (small _) (h.tie b).b

theorem tape (b : ℕ) : (x.film b).raw = (x.row b).2 := by
  rw [h.film, Certified.ctrl]

end Execution.Sound

theorem Execution.Sound.linked [Dialed i] (h : x.Sound p) (l) :
    LinkedRows i (fun b => x.row (l + b)) where
  norm _ := h.norm _
  tie _ := h.tie _
  hot _ := Dialed.hot h _

omit [Width] [Engine] in
theorem through [Separated w] [Tropical.Funded i] {e f : ℕ} {h g : History i} {σ δ}
    (hh : h.Good p) (hg : g.Good p) (pos : 0 < σ)
    (s : Motion.Near h e g f (σ * high 951 i)) (v : GI.Pair p h e g f σ)
    (pay : σ * high 951.6 i ≤ δ) : Match h e g f δ := by
  refine ⟨s.mono hh (le_trans (by bank [pos]) pay), ?_⟩
  intro j hj t ht z
  apply le_trans _ pay
  refine (v.jet (hh.sliceTime_mem _ hj ht) (hg.sliceTime_mem _ hj ht) ?_ z).norm_le.trans
    (div_le_self (by bank [pos]) (p.one_le_core z))
  rw [History.sliceTime_eq, History.sliceTime_eq,
    add_sub_add_comm, ← mul_sub, ← mul_sub]
  have hm : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg hm]
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (s.time _ hj.le) hm)
    (mul_le_mul_of_nonneg_left (s.time _ hj) ht.1)).trans
  rw [← add_mul, sub_add_cancel, one_mul]
  bank [pos]

section

variable [Separated w] [Tropical.Funded i] [Snapshots i]
  [Renewed i] [Propagate i] [Dialed i] [Motion.Equipped i]

theorem initial (gi : GI.Spec i) (l) : Tests i l 1 where
  floor := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  paid hx hy r := by
    have u := hx.good.book l
    have v := hy.good.book (r + l)
    refine ⟨⟨Propagate.start (hx.linked l) (hy.linked (r + l)) 0, Renewed.start v u, ?_⟩, ?_⟩
    · intro a ha j hj z hz
      have hz := Lens.shell_bay hz
      have hu := hits.shell ((u.obs ha hj).aims z) ha hz
      have hv := hits.shell ((v.obs ha hj).aims z) ha hz
      dsimp only [Duet.dy, duet]
      rw [rise_apply, norm_rise _ _ _ zero_le_one, inv_one, one_mul]
      exact (norm_sub_le_of_le hu hv).trans (by bank [])
    · exact through hx.good hy.good one_pos
        (by rw [one_mul]; exact Motion.Equipped.loose hx.good hy.good)
        (gi.pair hx.good hy.good one_pos (gi.start hx.good hy.good _ _)) (by bank [])

end

/-! ## Port secants and velocity recovery -/

namespace Band

variable {l r e b : ℕ} {σ : ℝ} (d : Band p x l y r σ)
include d

local notation "X" => x.toHistory
local notation "Y" => y.toHistory
local notation "sw" e:arg => Motion.Switch i σ X (l + e) Y (r + e)
local notation "duo" b:arg => duet x (l + b) y (r + b) σ

theorem vel (he : maxAge + 1 ≤ e) : GI.Pair p X (l + e) Y (r + e) σ :=
  d.gi.pair d.left.good d.right.good d.unit.1 (d.wind e he)

theorem shell (he : maxAge + 1 ≤ e) :
    ∀ a ≤ maxAge, ∀ j ≤ K i, ∀ z ∈ Lens.shell i a j,
      ‖rise σ ((y.spot (r + e) a j).error (y.u (r + e) a j))
        ((x.spot (l + e) a j).error (x.u (l + e) a j)) z‖ ≤ (high 960 i)⁻¹ := by
  intro a ha j hj z hz
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show a ≤ e by omega)
  rw [← add_assoc, ← add_assoc, ← x.dated_spot, ← y.dated_spot]
  exact (d.dues b).residual _ ha _ hj z hz

variable [Propagate i] [Dialed i]

theorem slot (hb : 1 ≤ b) :
    MovieBond i σ (x.film (l + b : ℕ)) (y.film (r + b : ℕ)) := by
  rw [d.left.film, d.right.film]
  exact Propagate.bond (d.left.linked _) (d.right.linked _) d.unit (fun b => (d.dues b).row) _ hb

theorem bonds (he : maxAge + 1 ≤ e) :
    ∀ a ≤ maxAge, ∀ j ≤ K i, Echo.Bond i a j σ (x.spot (l + e) a j) (y.spot (r + e) a j) := by
  intro a ha j hj
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show a ≤ e by omega)
  rw [← add_assoc, ← add_assoc, ← x.dated_spot, ← y.dated_spot]
  exact (d.slot (by omega)).bond ha hj

variable [Motion.Equipped i]

theorem switch (he : maxAge + 1 ≤ e) : sw e :=
  Motion.Equipped.switch d.left.good d.right.good (d.bonds he)

section
variable [Recovery.Equipped i]

theorem recover (he : maxAge + 1 ≤ e) :
    GI.Recovered X (l + e) Y (r + e) σ ∧
    (Motion.Read p X (l + e) Y (r + e) σ →
    ∀ a ≤ active, ∀ j, Positive i j →
      VentPrice i a j (m + 1)
        (rise σ
          (y.u (r + e) a j - (y.spot (r + e) a j).inner i a)
          (x.u (l + e) a j - (x.spot (l + e) a j).inner i a))) := by
  exact Recovery.Equipped.instant d.left.good d.right.good
    (d.vel he)
    (d.switch he) (d.bonds he) (d.shell he)

theorem gust (he : maxAge + 1 ≤ e) :
    GI.Test p X (l + e + 1) Y (r + e + 1) (σ / 2) := by
  have he' : maxAge + 1 ≤ e + 1 := he.trans (Nat.le_succ _)
  refine d.gi.improve (e := l + e) (f := r + e) d.left.good d.right.good ?_ d.unit.2
    (d.wind _ he) (d.switch he).out ((d.switch he).time _ le_rfl)
    (d.wind (e + 1) he') (d.switch he').time (d.recover he').1
  apply le_trans _ d.floor
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

omit d in
theorem ascends (gi : GI.Spec i) (hx : x.Sound p) (hy : y.Sound p) (r : ℕ)
    (ramp : Ramp (Tests i) l σ) :
    Band p x l y (r + l) σ := by
  have pack {l σ} (paid : ∀ b, Tests i (l + b) σ) (unit : σ ∈ Ioc (0 : ℝ) 1)
      (wind : ∀ e, maxAge + 1 ≤ e → GI.Test p X (l + e) Y (r + l + e) σ) :
      Band p x l y (r + l) σ := by
    refine ⟨hx, hy, gi, unit, ?_, wind, ?_⟩
    · rw [min_eq_left (by omega)]
      exact (paid 0).floor
    · intro b; rw [add_assoc r]
      exact ((paid b).paid hx hy r).1
  induction ramp with
  | start paid =>
    exact pack paid ⟨one_pos, le_rfl⟩ (fun _ _ => gi.start hx.good hy.good _ _)
  | @next n s paid _ ih =>
    refine pack paid ⟨half_pos ih.unit.1, (half_le_self ih.unit.1.le).trans ih.unit.2⟩ ?_
    intro e he
    rw [← add_assoc r, add_right_comm n 1 e, add_right_comm (r + n) 1 e]
    exact ih.gust he

end

/-! ## Renewal -/

theorem read (he : maxAge + 1 ≤ e) : Motion.Read p X (l + e) Y (r + e) σ :=
  Motion.Equipped.read d.left.good d.right.good d.unit.1 d.unit.2 (d.switch he)
    (d.vel he)

variable [Snapshots i]

theorem pair (hb : maxAge + 1 ≤ b) : (duo b).Pair i p := by
  have read a : Motion.Read p X (l + b + a) Y (r + b + a) σ := by
    rw [add_assoc, add_assoc]
    exact d.read (by omega)
  refine ⟨d.right.good.book _, d.left.good.book _,
    fun {a} _ ha hj => (read a).jet ha hj, ?_⟩
  intro a j ha hj
  dsimp only [duet, History.chronicle, Chronicle.stepError]
  rw [x.dated_spot, y.dated_spot]
  exact (read a).step ha hj

variable [Renewed i]

theorem settled (hb : maxAge + 1 ≤ b) : (duo b).Settled i :=
  Renewed.renew (d.pair hb) (d.slot (by omega)) (d.dues _).born

theorem birth [Certified i] (hb : maxAge + 2 ≤ b) :
    (duet x (l + b) y (r + b) (σ / 2)).Start i := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have hb : maxAge + 1 ≤ b := by omega
  exact Renewed.issue (d := duo b) (p := p)
    (c₀ := y.chronicle (r + b + 1)) (c₁ := x.chronicle (l + b + 1))
    (d.pair hb) (d.slot (b := b) (by omega)) (d.settled hb)
    (d.right.sends (r + b)) (d.left.sends (l + b))

theorem residual [Separated w] [Tropical.Funded i] (hb : maxAge + 1 ≤ b) :
    Thin i (duet x (l + b) y (r + b) (σ / 2)) := by
  intro a ha j hj z hz
  have h := (d.settled hb ha hj z).shell ha (Lens.shell_bay hz)
  dsimp only [Duet.dy, duet] at h ⊢
  rw [rise_apply, norm_rise _ _ _ d.unit.1.le] at h
  rw [rise_apply, norm_rise _ _ _ (half_pos d.unit.1).le, inv_div, div_eq_mul_inv, mul_assoc]
  bank [h]

variable [Metered i] [Certified i]

theorem better [Recovery.Equipped i] (hb : lag i ≤ b) :
    RowTest i (σ / 2) (x.row (l + b)) (y.row (r + b)) := by
  unfold lag at hb
  have hb' : maxAge + 1 ≤ b := by omega
  constructor
  · exact Propagate.improve (d.left.linked _) (d.right.linked _) d.unit
      (fun b => (d.dues b).row) b (by omega)
  · -- All epochs needed for control recovery are sufficiently late.
    have work : (duo b).Recovered i := by
      intro a j ha hj
      have late : maxAge + 1 ≤ b + a := by omega
      have h := (d.recover late).2 (d.read late) a ha j hj
      rw [← add_assoc, ← add_assoc, ← x.dated_spot, ← y.dated_spot] at h
      exact h
    rw [← d.left.tape, ← d.right.tape]
    exact Metered.step (d.pair hb') (d.slot (by omega)) (d.settled hb') work

end Band

/-! ## Normalization -/

variable [Separated w] [Tropical.Funded i] [Snapshots i] [Renewed i] [Propagate i] [Dialed i]
variable [Motion.Equipped i] [Recovery.Equipped i] [Metered i] [Certified i]

theorem closing (gi : GI.Spec i) : Locked i where
  uniform := by
    obtain ⟨s, decay, h⟩ := normalize (Tests i) (lag i) (fun _ _ p => p.floor)
      (initial gi)
      (fun l σ ramp => by
        have late : maxAge + 2 ≤ lag i := by unfold lag; omega
        constructor
        · apply le_trans _ (div_le_div_of_nonneg_right ramp.top.floor zero_le_two)
          rw [div_div, ← pow_succ]
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))
        intro p x y hx hy r
        have d := Band.ascends gi hx hy r ramp
        have he : maxAge + 1 ≤ lag i := by omega
        rw [← add_assoc]
        exact ⟨⟨d.better le_rfl, d.birth late, d.residual he⟩,
          through hx.good hy.good d.unit.1 ((d.switch he).mono hx.good (by bank [d.unit.1]))
            (d.vel he) (by bank [d.unit.1])⟩)
    refine ⟨_, decay.const_mul (show 0 ≤ high 951.7 i by bank []), ?_⟩
    intro p x y hx hy r e
    rw [add_comm e]
    exact ((h e).paid hx hy r).2

end

public theorem lock :
    WStep (Ready Secants Tuned MeterKit Renewal Recorded
        Motion.Licensed GI.Applies Recovery.Licensed)
      (: EventuallyLocked) := by
  filter_upwards [eventually_isSeparated] with w hw
  intros
  constructor
  filter_upwards [eventually_funded, Ready.good, Secants.good,
      Tuned.good, MeterKit.good, Renewal.good, Recorded.good,
      Motion.Licensed.good, GI.Applies.good, Recovery.Licensed.good]
    with i _ _ ⟨_, _⟩ _ _ _ _ _ gi _
  exact closing gi

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
