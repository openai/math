module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Coverage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Well
public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated

/-!
# Residual aims

Price list for renewal (Paper IV GV, Paper V §§14–15).
At each observation point of
each knot we ask some (possibly multiple or no) radial prices on the
residual. `aim` requires meeting them all at that point. This includes
targets ready to transfer across the age seams and at issue.

Calendar: year (age) a, knot j. Stage s is our accounting index;
it advances once per episode (not per knot). It erodes seal margins
slightly (`width`, `depth`) and relaxes price tags.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Set Calendar
open scoped FastVector

variable [Scale] [p : Params] [Calendar]

set_option backward.isDefEq.respectTransparency false in
/-- The two chamber seals, relevant for different parts of the year. -/
inductive Score.Chamber
  | minus
  | main
  deriving DecidableEq, Fintype

def Score.Chamber.stamp [Almanac] : Score.Chamber → ℕ → ℝ → R3 → ℝ
  | .minus => S
  | .main => D

/-- A delivery arc with signed transport available. -/
inductive Ink
  | minus (k : Take)
  | main

namespace Ink

def act : Ink → Act
  | minus k => .hold k
  | main => .duet .pre

omit [Scale] p [Calendar] in
theorem year (c : Ink) : c.act.Year 0 := by cases c <;> exact rfl

def chamber : Ink → Score.Chamber
  | minus _ => .minus
  | main => .main

/-- High-accuracy provisions on more local footprints in the minus chamber. -/
def guards [Markers] (i : ℕ) : Ink → Flow → Flow → Prop
  | minus .pre => Well.beforeDonation i
  | minus .post => Well.afterDonation i
  | main => fun _ _ => True

/-- Accounting index at start. -/
def stage : Ink → ℕ
  | minus .pre => 1
  | minus .post => 3
  | main => 6

end Ink

def bay [Almanac] (i a j : ℕ) (w : ℝ) : Set R3 :=
  {x | w ≤ Q i (time i a j) x ∧ (a ≠ 0 → E i (time i a j) x ≤ 1 - w)}

namespace Score

/-- Two uses of the same price system. Paper IV carries the price
`.single` for a single-history through-film test. In Paper V we also
use a relaxed price `.secant` for normalized differences. This buys
us room to pay small but persistent sources coming from changes in
the drift. In particular the very high accuracy on protected balls
is now expressed using the *same* fund X instead of Y. -/
inductive Plan
  | single
  | secant

abbrev Plan.price (single secant : ℝ) : Plan → ℝ
  | .single => single
  | .secant => secant

def erode (r : ℝ) (s : ℕ) : ℝ := r + pad * s
abbrev width (d : Plan) := erode (d.price 0.08 0.14)
abbrev depth (d : Plan) := erode (d.price 0.65 0.67)

abbrev xpow (d : ℝ) := scalePower (p.S 165 * d)
abbrev rcpow (d : ℝ) := scalePower (HarmonicTransfer.Ex.Rc * d)

/-- Cost stride per accounting step. -/
abbrev stride (i : ℕ) := Real.exp (xpow 0.9 i)

abbrev baseFund (d : Plan) (i : ℕ) :=
  Real.exp (d.price (-4 * xFund i) (-0.001 * xFund i))
abbrev reserveFund (d : Plan) (i : ℕ) :=
  Real.exp (d.price (-2 * yFund i) (-0.01 * xFund i))
abbrev deepFund (d : Plan) (i : ℕ) :=
  Real.exp (d.price (-vpow 0.004 i) (-vpow 0.0028 i))

/-- Active years, usual price. -/
abbrev basePrice (d : Plan) (i s : ℕ) :=
  baseFund d i * stride i ^ s

/-- Active years, high accuracy in mature chamber. -/
abbrev deepPrice (d : Plan) (i s : ℕ) :=
  deepFund d i * Real.exp (vpow 0.002 i) ^ s

/-- Late years. -/
abbrev latePrice (i s : ℕ) :=
  (high 960.5 i)⁻¹ * cash 1150 i ^ s

/-- Protected balls. -/
abbrev protectedPrice (d : Plan) (i s : ℕ) :=
  reserveFund d i * rcpow 0.025 i * 32 ^ s

/-- Clean balls. -/
abbrev cleanPrice (d : Plan) (i s : ℕ) :=
  reserveFund d i * stride i ^ s

/-- Ready for issue. -/
abbrev sendPrice (d : Plan) (i : ℕ) :=
  Real.exp (d.price (-6 * xFund i) (-0.004 * xFund i))

/-- Ready for issue, protected. -/
abbrev packetPrice (d : Plan) (i : ℕ) :=
  reserveFund d i * ratio i ^ 2 / rcpow 0.2 i

/-- Beginning of finishing stretch this year. -/
def restart (i a : ℕ) : ℕ :=
  if a = 0 then assign i + 1 else 0

/-- Accounting at knot `j` of year `a`. Finer than `Act`: the current
stage for a positive slice accounts at its *end*, advancing once for
all the slices in that act. We also single out the stage records of a
pause or year start. (After year 0 we simply advance once per year.)
-/
inductive Stage (i : ℕ) : ℕ → ℕ → ℕ → Prop
  | birth : Stage i 0 0 0
  | beam {j} : 0 < j → j ≤ arr i → Stage i 0 j 1
  | ink (c : Ink) {j} :
      c.act.first i < j → j ≤ c.act.last i → Stage i 0 j (c.stage + 1)
  | donate : Stage i 0 (dona i + 1) 3
  | cut : Stage i 0 (leave i + 1) 5
  | sail {j} : leave i + 1 < j → j ≤ land i → Stage i 0 j 6
  | mark : Stage i 0 (assign i + 1) 8
  | sequel {a} : a ≠ 0 → Stage i a 0 (a + 8)
  | finish {a j} : restart i a < j → Stage i a j (a + 9)

variable [Almanac]

/-- Places needing payment for issue. -/
def send (i : ℕ) : Set R3 :=
  {x | 0.03 ≤ E i 1 x}

def packet (i : ℕ) : Set R3 :=
  {x | x ∈ send i ∧ ratio i • x ∈ Metric.closedBall (recipient i) (2 * reserve i)}

/-- Prices in force at every knot. -/
inductive Tariff (d : Plan) (i a j s : ℕ) (x : R3) : ℝ → Prop
  | base : a ≤ active → x ∈ bay i a j (width d s) → Tariff d i a j s x (basePrice d i s)
  | deep : a ≤ active → Mature i a j → depth d s ≤ D i (time i a j) x →
      Tariff d i a j s x (deepPrice d i s)
  | late : active < a → x ∈ bay i a j (width d s) → Tariff d i a j s x (latePrice i s)

variable [Markers]

/-- Prices at certain landmarks in year 0. -/
inductive Special (d : Plan) (i : ℕ) (x : R3) : ℕ → ℝ → Prop
  | arr : x ∈ clean i 0.48 → Special d i x (arr i) (protectedPrice d i 1)
  | donaP : x ∈ protectedBall i 0.010 → Special d i x (dona i) (protectedPrice d i 2)
  | donaC : x ∈ clean i 0.19 \ eclipse i → Special d i x (dona i) (cleanPrice d i 2)
  | markP : x ∈ protectedBall i 0.009 → Special d i x (dona i + 1) (protectedPrice d i 3)
  | markC : x ∈ clean i 0.18 → Special d i x (dona i + 1) (cleanPrice d i 3)
  | leaveP : x ∈ protectedBall i 0.004 → Special d i x (leave i) (protectedPrice d i 4)
  | leaveC : x ∈ clean i 0.141 → Special d i x (leave i) (cleanPrice d i 4)
  | cutP : x ∈ protectedBall i 0.003 → Special d i x (leave i + 1) (protectedPrice d i 5)
  | cutC : x ∈ clean i 0.14 → Special d i x (leave i + 1) (cleanPrice d i 5)
  | send : x ∈ send i → Special d i x (K i) (sendPrice d i)
  | packet : x ∈ packet i → Special d i x (K i) (packetPrice d i)

/-- All requested prices at a given knot. -/
inductive Bid (d : Plan) (i : ℕ) (x : R3) : ℕ → ℕ → ℝ → Prop
  | usual {a j s v} : Stage i a j s → Tariff d i a j s x v → Bid d i x a j v
  | launch : x ∈ launchBall i → Bid d i x 0 0 (reserveFund d i)
  | special {j v} : Special d i x j v → Bid d i x 0 j v

theorem Special.pos {d : Plan}
    {i : ℕ} {x : R3} {j : ℕ} {v : ℝ} (h : Special d i x j v) : 0 < j := by
  have := marker_order i
  cases h <;> omega

end Score

/-- Residual target at an observation point. -/
def hits [Almanac] [Markers] (d : Score.Plan) (i a j : ℕ) (x η : R3) : Prop :=
  ∀ ⦃v⦄, Score.Bid d i x a j v → ‖η‖ ≤ v

abbrev aim [Almanac] [Markers] := hits .single

/-!
## Margins in force at a knot

Every knot has an accounting stage. Prices erode moderately and
the variation in stamp thresholds is small over all stages in
play; here are some consequences of meeting the aim, for use by
the controller.
-/

section

omit [Scale] p [Calendar] in
theorem Ink.stage_le (c : Ink) : c.stage ≤ 6 := by rcases c with (_ | _) | _ <;> decide

namespace Score

variable {i a j s : ℕ}

abbrev finalStage : ℕ := maxAge + 9

theorem Stage.bound (h : Stage i a j s) (ha : a ≤ maxAge) : s ≤ finalStage := by
  unfold finalStage
  cases h with
  | ink c => exact Nat.le_trans (Nat.add_le_add_right c.stage_le 1) (by omega)
  | _ => omega

theorem exists_stage (i a j : ℕ) : ∃ s, Stage i a j s := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases j.eq_zero_or_pos with rfl | jpos
    · exact ⟨_, .birth⟩
    rcases le_or_gt j (arr i) with h | h
    · exact ⟨_, .beam jpos h⟩
    rcases le_or_gt j (dona i) with d | d
    · exact ⟨_, .ink (.minus .pre) h d⟩
    rcases (Nat.succ_le_of_lt d).eq_or_lt with rfl | h
    · exact ⟨_, .donate⟩
    rcases le_or_gt j (leave i) with d | d
    · exact ⟨_, .ink (.minus .post) h d⟩
    rcases (Nat.succ_le_of_lt d).eq_or_lt with rfl | h
    · exact ⟨_, .cut⟩
    rcases le_or_gt j (land i) with d | d
    · exact ⟨_, .sail h d⟩
    rcases le_or_gt j (assign i) with h | h
    · exact ⟨_, .ink .main d h⟩
    rcases (Nat.succ_le_of_lt h).eq_or_lt with rfl | h
    · exact ⟨_, .mark⟩
    exact ⟨_, .finish h⟩
  rcases j.eq_zero_or_pos with rfl | jpos
  · exact ⟨_, .sequel ha⟩
  exact ⟨_, .finish (by simpa [restart, ha] using jpos)⟩

theorem ink_stage (c : Ink) (i : ℕ) : Stage i 0 (c.act.first i) c.stage := by
  rcases c with (_ | _) | _
  · exact .beam (arr_pos i) le_rfl
  · exact .donate
  · exact .sail (leave_lt i) le_rfl

theorem at_stop (c : Ink) (i : ℕ) : Stage i 0 (c.act.last i) (c.stage + 1) :=
  .ink c (c.act.order _) le_rfl

end Score

theorem bay_mono [Almanac] {i a j : ℕ} {u w : ℝ} (h : u ≤ w) :
    bay i a j w ⊆ bay i a j u :=
  fun _ hx => ⟨h.trans hx.1, fun ha => (hx.2 ha).trans (sub_le_sub_left h _)⟩

/-! ### Widths -/

namespace Score

variable {s : ℕ} [sep : Separated p]
include sep

section
omit [Scale] [Calendar]

theorem pad_pos : 0 < pad := by separate

private theorem erosion (hs : s ≤ finalStage) : pad * s ≤ 0.001 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by separate)).trans (by
    unfold finalStage maxAge
    push_cast
    separate)

omit sep in
theorem erode_step {r : ℝ} : erode r s + pad ≤ erode r (s + 1) :=
  le_of_eq (by rw [erode, erode, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc])

theorem erode_lo {r : ℝ} : r ≤ erode r s :=
  le_add_of_nonneg_right (mul_nonneg pad_pos.le (Nat.cast_nonneg _))

variable (d : Plan)

theorem width_lo : 0.08 ≤ width d s :=
  le_trans (by cases d <;> norm_num [Plan.price]) erode_lo

theorem width_bound (hs : s ≤ finalStage) :
    width d s ≤ d.price 0.081 0.141 :=
  (add_le_add_right (erosion hs) _).trans (by cases d <;> norm_num [Plan.price])

theorem width_hi (hs : s ≤ finalStage) : width d s ≤ 0.2 :=
  (width_bound d hs).trans (by cases d <;> norm_num [Plan.price])

theorem depth_lo : 0.65 ≤ depth d s :=
  le_trans (by cases d <;> norm_num [Plan.price]) erode_lo

theorem depth_bound (hs : s ≤ finalStage) :
    depth d s ≤ d.price 0.651 0.671 :=
  (add_le_add_right (erosion hs) _).trans (by cases d <;> norm_num [Plan.price])

theorem depth_hi (hs : s ≤ finalStage) : depth d s ≤ 0.69 :=
  (depth_bound d hs).trans (by cases d <;> norm_num [Plan.price])

end

/-! ### Prices over all stages -/

omit [Calendar]
open Real BankTac

omit sep in
theorem xpow_eq (i : ℕ) (a : ℝ) : xFund i ^ a = xpow a i :=
  Real.rpow_mul (Scale.pos i).le _ _ |>.symm

private theorem levies (i : ℕ) [Funded i] : ceiling p ≤ scalePower (dust p) i := by
  have lo : 1 ≤ log (scalePower 1 i) :=
    Funded.line.trans (log_le_log (scalePower_pos (dust p) i) (scalePower_mono (by separate) i))
  have hi : log (scalePower (ceiling p) i) < scalePower (dust p) i := Funded.stretch
  rw [scalePower_one] at lo
  rw [scalePower, log_rpow (Scale.pos i)] at hi
  exact le_trans (le_mul_of_one_le_right (p.B_pos _).le lo) hi.le

variable (d : Plan) (i : ℕ) [Funded i]

private theorem count (hs : s ≤ finalStage) : s ≤ scalePower (dust p) i :=
  (Nat.cast_le (α := ℝ) |>.mpr hs).trans ((show (finalStage : ℝ) ≤ ceiling p by
    unfold finalStage maxAge
    push_cast
    separate).trans (levies i))

/-- Weak prices uniformly through all stages. -/
abbrev baseCap (d : Plan) (i : ℕ) :=
  exp (d.price (-3 * xFund i) (-0.0009 * xFund i))

abbrev deepCap (d : Plan) (i : ℕ) :=
  exp (d.price (-vpow 0.003 i) (-vpow 0.0027 i))

theorem base_hi (hs : s ≤ finalStage) :
    basePrice d i s ≤ baseCap d i := by
  have scale : stride i ^ s ≤ exp (xpow 0.95 i) := by
    rw [stride, ← exp_nat_mul]
    exact exp_le_exp_of_le (by bank [count i hs])
  cases d <;> bank [scale]

theorem deep_hi (hs : s ≤ finalStage) :
    deepPrice d i s ≤ deepCap d i := by
  have scale : exp (vpow 0.002 i) ^ s ≤ exp (vpow 0.0025 i) := by
    rw [← exp_nat_mul]
    exact exp_le_exp_of_le (by bank [count i hs])
  cases d <;> bank [scale]

omit [Funded i] in
theorem late_hi (hs : s ≤ finalStage) :
    latePrice i s ≤ (high 960.4 i)⁻¹ := by
  unfold latePrice high vpow cash
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_scalePower (p.S_pos 1150).le i) hs)
    (inv_nonneg.mpr (scalePower_pos ..).le)).trans ?_
  rw [← Pi.pow_apply, ← scalePower_mul_natCast,
    ← Pi.inv_apply, ← scalePower_neg, ← scalePower_add_apply, ← Pi.inv_apply, ← scalePower_neg]
  exact scalePower_mono (by unfold finalStage maxAge; push_cast; separate) i

omit [Funded i] sep

omit [Scale] p in
private theorem grows {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) : x ≤ x * y ^ s :=
  le_mul_of_one_le_right hx (one_le_pow₀ hy)

theorem base_lo (s : ℕ) : baseFund d i ≤ basePrice d i s :=
  grows (exp_pos _).le (one_le_exp (scalePower_pos ..).le)

theorem deep_lo (s : ℕ) : deepFund d i ≤ deepPrice d i s :=
  grows (exp_pos _).le (one_le_exp (scalePower_pos ..).le)

theorem late_lo (s : ℕ) : (high 960.5 i)⁻¹ ≤ latePrice i s :=
  grows (inv_nonneg.mpr (scalePower_pos ..).le) (one_le_scalePower (p.S_pos _).le _)

end Score

/-! ### Renting the prices -/

open Score Real

variable {d : Plan}
variable [Almanac] [Markers] {i a j s : ℕ} {x η : R3}
variable [sep : Separated p]
include sep

/-- Base price in particular on bay .2. -/
theorem hits.base (h : hits d i a j x η) (hm : a ≤ maxAge) (ha : a ≤ active)
    (st : Stage i a j s) (hx : x ∈ bay i a j 0.2) :
    ‖η‖ ≤ basePrice d i s :=
  h (.usual st (.base ha (bay_mono (width_hi d (st.bound hm)) hx)))

variable [Funded i]

theorem hits.mild (h : hits d i a j x η) (hm : a ≤ maxAge) (ha : a ≤ active)
    (hx : x ∈ bay i a j (d.price 0.081 0.141)) : ‖η‖ ≤ baseCap d i := by
  obtain ⟨s, st⟩ := exists_stage i a j
  have hs := st.bound hm
  exact (h (.usual st (.base ha (bay_mono (width_bound d hs) hx)))).trans (base_hi d i hs)

theorem hits.deepCore (h : hits d i a j x η) (hm : a ≤ maxAge) (ha : a ≤ active)
    (mature : Mature i a j)
    (hx : d.price 0.651 0.671 ≤ Almanac.D i (time i a j) x) : ‖η‖ ≤ deepCap d i := by
  obtain ⟨s, st⟩ := exists_stage i a j
  have hs := st.bound hm
  exact (h (.usual st (.deep ha mature ((depth_bound d hs).trans hx)))).trans (deep_hi d i hs)

/-- Through all years, all shell points meet this price. -/
theorem hits.shell (h : hits d i a j x η) (hm : a ≤ maxAge)
    (hx : x ∈ bay i a j 0.2) :
    ‖η‖ ≤ (high 960 i)⁻¹ / big 300 i ^ 20 := by
  obtain ⟨s, st⟩ := exists_stage i a j
  have hs := st.bound hm
  rcases le_or_gt a active with ha | ha
  · exact ((h.base hm ha st hx).trans (base_hi d i hs)).trans (by cases d <;> bank [])
  · have := h (.usual st (.late ha (bay_mono (width_hi d hs) hx)))
    exact (this.trans (late_hi i hs)).trans (by bank [])

/-- After main assignment and through remaining active years, high accuracy
in the deep part of that chamber. -/
theorem hits.deep (h : hits d i a j x η) (hm : a ≤ maxAge) (ha : a ≤ active)
    (mature : Mature i a j)
    (hx : 0.75 ≤ Almanac.D i (time i a j) x) : ‖η‖ ≤ deepCap d i := by
  exact h.deepCore hm ha mature (le_trans (by cases d <;> norm_num [Plan.price]) hx)

namespace aim
export hits (shell)
end aim

end

/-!
## Price locations and seals

Stamped points give access to the bay. In particular we will check
that a year start can be paid for just by keeping residuals small within
the bay.
-/

namespace Score

omit [Calendar]
variable {i : ℕ} {r r' : ℝ}

private theorem gift_nonneg : 0 ≤ gift i :=
  mul_nonneg (by norm_num)
    (mul_nonneg (scalePower_pos ..).le (Real.rpow_nonneg (scalePower_pos ..).le _))

theorem clean_mono (le : r ≤ r') : clean i r ⊆ clean i r' :=
  Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right le gift_nonneg)

theorem protected_mono (le : r ≤ r') : protectedBall i r ⊆ protectedBall i r' :=
  Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right le gift_nonneg)

end Score

theorem time_season (i a j) : time i a j ∈ season i :=
  ⟨time_nonneg .., (time_lt_last ..).le⟩

variable {i a j : ℕ}

theorem time_pockets (ha : a ≠ 0) : time i a j ∈ pockets i :=
  ⟨one_le_time (Nat.pos_of_ne_zero ha) _ _, (time_lt_last ..).le⟩

theorem time_wakes (h : a ≠ 0 ∨ land i ≤ j) : time i a j ∈ wakes i := by
  refine ⟨?_, (time_lt_last ..).le⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact (time_land i).ge.trans (time_mono _ _ (h.resolve_left (not_not.mpr rfl)))
  · exact le_trans (by norm_num) (time_pockets ha).1

theorem Mature.after_land (h : Mature i a j) : a ≠ 0 ∨ land i ≤ j :=
  h.imp (fun ha => ha.ne') (fun hj => (land_lt _).le.trans hj.le)

open Score

variable [Almanac] [Stamped i] [sep : Separated p] {x : R3}
include sep

theorem bay_of_s {t} (hx : 0.001 ≤ S i t x) :
    x ∈ bay i 0 j 0.2 := by
  have size := (Stamped.s (i := i)).small trivial hx
  have pos := Stamped.inscribed (time_season i 0 j) (size.trans (scalePower_mono (by separate) i))
  exact ⟨le_trans (by norm_num) pos, fun h => (h rfl).elim⟩

theorem bay_of_d (h : a ≠ 0 ∨ land i ≤ j) (hx : 0.001 ≤ D i (time i a j) x) :
    x ∈ bay i a j 0.2 := by
  have size := Stamped.d.small (time_wakes h) hx
  have pos := Stamped.inscribed (time_season i a j) (size.trans (scalePower_mono (by separate) i))
  refine ⟨le_trans (by norm_num) pos, fun ha => ?_⟩
  exact (Stamped.separate (time_pockets ha) hx).le.trans (by norm_num)

namespace Score

theorem send_bay (hx : x ∈ send i) : x ∈ bay i 0 (K i) 0.2 := by
  have hq := time_season i 0 (K i)
  have one : (1 : ℝ) ∈ pockets i := ⟨le_rfl, (time_issue i).ge.trans hq.2⟩
  have size := Stamped.e.small one (x := x) (le_trans (by norm_num : (0.001 : ℝ) ≤ 0.03) hx)
  have pos := Stamped.inscribed hq (size.trans (scalePower_mono (by separate) i))
  exact ⟨le_trans (by norm_num) pos, fun h => (h rfl).elim⟩

omit [Stamped i] sep in
theorem launch_bay [Reserves i] (hx : x ∈ launchBall i) : x ∈ bay i 0 0 0.2 := by
  refine ⟨?_, fun h => (h rfl).elim⟩
  rw [time_origin]
  exact le_trans (by norm_num) (Reserves.room hx).2

variable {d : Plan} {s : ℕ} {v : ℝ}

theorem Tariff.bay (h : Tariff d i a j s x v) : x ∈ bay i a j 0.08 := by
  cases h with
  | deep _ hm hx =>
      apply bay_mono (by norm_num : (0.08 : ℝ) ≤ 0.2)
      apply bay_of_d hm.after_land
      exact le_trans (by norm_num) ((depth_lo d).trans hx)
  | base _ hx | late _ hx =>
      exact bay_mono (width_lo d) hx

theorem Bid.bay [Reserves i] [Markers] (h : Bid d i x a 0 v) : x ∈ bay i a 0 0.08 := by
  cases h with
  | usual _ tar => exact tar.bay
  | launch hx => exact bay_mono (by norm_num) (launch_bay hx)
  | special spec => exact (lt_irrefl _ spec.pos).elim

end Score

/-- At year start, a slack-sized residual in bay .04 is good enough. -/
theorem aim.accepts [Reserves i] [Funded i] [Markers] {η}
    (h : x ∈ bay i a 0 0.04 → ‖η‖ ≤ chilly 0.007 i) :
    aim i a 0 x η := by
  intro v hv
  have hits := h (bay_mono (by norm_num) hv.bay)
  cases hv with
  | usual _ tar =>
    cases tar with
    | base => exact (hits.trans (by bank [])).trans (base_lo .single i _)
    | deep => exact (hits.trans (by bank [])).trans (deep_lo .single i _)
    | late => exact (hits.trans (by bank [])).trans (late_lo ..)
  | launch => exact hits.trans (by bank [])
  | special sp => exact (lt_irrefl _ sp.pos).elim

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
