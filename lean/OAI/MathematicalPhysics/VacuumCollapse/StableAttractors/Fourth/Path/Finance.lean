module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Helm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunRead
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Price of a path

Here we do all accounting on the scalar side. For a path of `Run`, i.e.
a reachable node after paying the ERun weight bound, calculate a price
for

  launch coefficient × ERun weight × (relative temporal weight)
     × (cost of n derivatives at end frequency).

Up to incidental tolls we should pay only the `due`: the frequency
*change* times n plus, only in the nominal job, the duration (all in
powers). Thus in the redshift case the due is incidental too.

In the unmarked case this due stays within budget (or we have a
negligible launch coefficient by entry test). In the marked case we
use an internal decision about the due to mark the term long or short.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Price
open I Run
open Ep (K)

variable [Epoch]

theorem base_eq : R.base = Ep.a * Epoch.tiny 70000000 := rfl

namespace Ticket
variable (q : Ticket)

abbrev k := q.j.shape
abbrev A [Cur] := Atom R q.k
abbrev Term [Cur] := Run.Term R q.k
abbrev Piece [Cur] := Run.Piece R q.k

/-- Upper cap used in routing and ERun. -/
@[price_unfold] abbrev top := q.x + Ep.p

@[price_unfold] abbrev run := Run.fee * (Ep.a + q.top)

/-- Time growth, net of weight. -/
def dt : ℝ := if q.j = .nominal then 1 else 0

/-- Path price above baseline. -/
@[price_unfold] def due (m m' T : ℝ) := q.dt * T + q.n * (m' - m)

/-- Cutoff for the long decision. -/
@[price_unfold] def bar := 1.04 * Ep.b + 2*q.inc

/-- Tight request: no-entry incidence test required. -/
def Tight := q.mark = false ∧ q.j = .nominal ∧ q.t < 2.06

section Prices
variable [Ladder]

theorem incPos : 0 < q.inc := by
  have h := q.toll
  unfold Job.Toll at h
  price

theorem level :
    2 * R.base ≤ q.x ∧ q.x ≤ q.top ∧ 0 < Ep.p ∧ Ep.p ≤ q.x := by
  rw [base_eq]
  price [q.bottom]

theorem n_le : q.n ≤ Ep.root := by
  unfold n
  cases q.j <;> simp only [Job.order] <;> price

theorem top_le : 100*q.top ≤ q.inc := by
  have h := q.toll
  unfold Job.Toll at h
  price

/-- Convenient common envelope paying for EDrop, ERun and ELaunch fees. -/
theorem envelope : Epoch.big 550000 * q.x ≤ q.inc := by
  rcases q.toll with h | h
  · calc
      _ ≤ Epoch.big 550000 * Epoch.big 700000 := by price only [h.1]
      _ ≤ q.inc := by price only [h.2]
  · calc
      _ ≤ Epoch.big 550000 * (1.5 * Ep.eps0) := by price only [h.2.1]
      _ ≤ q.inc := by price only [h.2.2]

theorem run_le : q.run ≤ q.inc := by
  price [q.envelope, q.bottom]

theorem drop_le {m : ℝ} (hm : m ≤ q.top) :
    (m + Ep.p) * Epoch.big 500000 ≤ q.inc := by
  price [q.envelope, q.bottom]

theorem wave_le : q.n * (Run.fee * Ep.a) ≤ q.inc := by
  calc
    _ ≤ Ep.root * (Run.fee * Ep.a) := by price only [q.n_le]
    _ ≤ q.inc := by price only [q.top_le, q.bottom]

private theorem nBase : q.n * R.base ≤ q.x := by
  rw [base_eq]
  calc
    _ ≤ Ep.root * (Ep.a * Epoch.tiny 70000000) := by price only [q.n_le]
    _ ≤ q.x := by price only [q.bottom]

theorem launch_le : Launch.fee R q.n q.x ≤ q.inc := by
  unfold Launch.fee
  price only [q.envelope, q.bottom, q.nBase]

theorem slow_le : q.n * Launch.slow R ≤ q.inc := by
  unfold Launch.slow
  price only [q.top_le, q.bottom, q.nBase]

/-- Full-duration redshift pays even when leftover factor is positive. -/
theorem red {m m' T : ℝ} (hm : m ≤ q.top) (hm' : 0 ≤ m') (hT : 0 ≤ T)
    (h : m' - m ≤ -Ep.κ * T) :
    q.due m m' T ≤ q.inc := by
  have hred : m' ≤ m := by price only [h, hT]
  unfold due dt
  split
  next he =>
    have hs : Ep.κ⁻¹ ≤ q.n + (1 : ℝ) := by
      unfold n
      rw [he]
      change _ ≤ Ep.root + (1 : ℝ)
      have := Ep.s_close
      unfold Ep.s at this
      price -lex only [this]
    have he' : T ≤ Ep.κ⁻¹ * (m - m') := by price -lex only [h, Ep.κ_pos]
    have : T ≤ (q.n + (1 : ℝ)) * (m - m') := by price -lex only [hred, he', hs]
    price -lex only [this, hm, hm', q.top_le, q.incPos]
  next => price -lex only [q.incPos, hred]

end Prices

variable [Cur]

/-- Internal loss predictor. -/
def risk (a : q.A) (e : q.A) : ℝ :=
  Real.exp (q.dt * (e.s - a.s)) * (e.M / a.M)^q.n

def MarkLong (a : q.A) (e : q.A) : Prop :=
  q.mark = true ∧ K.val ^ q.bar < q.risk a e

end Ticket

/-- Global choices and solvers. -/
structure Stage (q : Ticket) where
  δ : ℋ ℝ
  h : Helm
  B : ℋ (Book R q.k)
  launch : ℋ (X 4 → q.k.Field → Launch.Output R q.k)
  run : ℋ (Input R q.k → Solution R q.k)
  drop : ℋ (Book R q.k → q.A → q.k.Field)
  good : Coupler.Good R q.C
  guides : h.Guides δ q.top
  margin : Margin h.r
  spills : q.long ≤ q.tiny + spillGain * h.spills
  book : Book.Works h.c q.C q.top B
  launches (y : ℋ (X 4)) (f : ℋ q.k.Field) : Launch.Source h.c R q.C q.n q.x q.c y f →
    Launch.Launched h.c q.C q.n q.x q.c Ep.p B y f (launch y f)
  runs (i : ℋ (Input R q.k)) : Input.Valid h.c h.reach q.top i →
    Solution.Good h.c h.reach q.top q.C B i (run i)
  drops : Drop.Admits q.C h.r drop

namespace Ticket
variable (q : Ticket)

def W [Cur] (t : ℝ) := Real.exp (q.γ * t)

def Wt (t : ℋ ℝ) (b : ℝ) (z : ℋ ℂ) : Prop :=
  K.g.Dom z (q.W t * K.val ^ b)

end Ticket

variable {q : Ticket} {s : Stage q} {w : Slot}

/-- Initial state and price for an ERun solve. -/
structure Coupon (s : Stage q) (w : Slot) where
  a : ℋ q.A
  z : ℋ ℂ
  m : ℝ
  seed : s.h.Seed s.δ q.top a
  freq : K.Mag m a.M
  cost : q.Wt a.s (q.c - q.n * m + q.inc) z
  gap : q.Tight → 1.0558 * Ep.a ≤ m → Ep.EntryRay q.t a.node → ∀ b, q.Wt a.s b z
  window : Ev (|a.s - w.o| ≤ 0.31 * length)
  past : Ev (q.j.rough → w.a + w.τ ≤ a.s ∧ 0 ≤ w.τ)

/-- Path data for one term out of an ERun solve. -/
structure Arrival (c : Coupon s w) (u : ℋ q.Term) where
  m : ℝ
  T : ℝ
  paid : Ev (u.Paid s.h.c.d s.h.reach q.top (s.h.input c.a))
  freq : K.Mag m u.atom.M
  time : K.Mag T (Real.exp (u.atom.s - c.a.s))

namespace Ticket
open Gauge

variable {x y : ℋ ℝ} {z z' : ℋ ℂ} {a b : ℝ}

theorem Wpos (q : Ticket) [Cur] (t) : 0 < q.W t := Real.exp_pos _

theorem shift (q : Ticket) (hxy : Ev (x ≤ y + 1)) :
    K.g.Dom (q.W x) (q.W y) :=
  q.rate.exp_le hxy

namespace Wt

theorem dom (h : q.Wt x a z) : K.g.Dom z (q.W x * K.val ^ a) := h

theorem shift (h : q.Wt x a z) (hxy : Ev (x ≤ y + 1)) : q.Wt y a z :=
  h.dom.trans ((q.shift hxy).mul_right _)

theorem mono (h : q.Wt x a z) (hab : a ≤ b) : q.Wt x b z :=
  h.dom.trans (((K.pow_mag a).bd.mono hab).dom.mul_left _)

theorem mul (h : q.Wt x a z) (h' : K.Bd b z') :
    q.Wt x (a+b) (z*z') := by
  refine (h.dom.mul h'.dom).congr_right ?_
  evt []
  rw [Real.rpow_add K.pos, mul_assoc]

theorem plain (h : q.Wt x a z) (hγ : Ev (q.γ = 0)) : K.Bd a z := by
  rw [Scale.bd_iff_dom]
  refine h.dom.congr_right ?_
  evt [hγ]
  simp [W, hγ]

end Wt

theorem rate_ok (q : Ticket) : Ev (q.k.rate R ≤ q.dt + q.γ) := by
  unfold k dt
  cases h : q.j
  · evt [q.rate.nonneg] with hg
    exact le_add_of_nonneg_right hg
  · evt [q.rate.high h] with hg
    change 1 ≤ 0 + _
    rwa [zero_add]
  · evt [q.rate.nonneg] with hg
    change -49 ≤ 0 + _
    price only [hg]

/-- Discounting elapsed time. -/
theorem discount (h : q.Wt x a z) (hxy : Ev (x ≤ y))
    (hh : K.g.Dom z' (Real.exp (q.k.rate R * (y-x)) * K.val ^ b))
    {d : ℝ} (ht : K.Bd d (Real.exp (q.dt * (y-x)))) :
    q.Wt y (a+b+d) (z*z') := by
  refine (h.dom.mul hh).trans ?_
  suffices K.g.Dom (q.W y * K.val ^ (a+b) * Real.exp (q.dt * (y-x)))
      (q.W y * K.val ^ (a+b+d)) by
    refine Dom.trans ?_ this
    apply Dom.of_le
    evt [hxy, q.rate_ok] with hxy hok
    have hk := K.pos
    unfold W
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
      mul_mul_mul_comm, ← Real.rpow_add hk, mul_right_comm (Real.exp (q.γ*y)),
      ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    price only [hxy, hok]
  refine (ht.dom.mul_left _).congr_right ?_
  evt []
  rw [Real.rpow_add K.pos (a+b), mul_assoc]

end Ticket

namespace Coupon
variable (c : Coupon s w)

abbrev hit (p : ℋ Point) :=
  Ev ((s.h.input c.a).Reaches s.h.c.d s.h.reach p)

theorem report : s.h.Report q.top c.a := s.guides.report c.seed

theorem le_top : c.m ≤ q.top :=
  (c.report.valid.range ⟨0, 0, c.a.node⟩ (Ev.all Input.Reaches.start) c.freq).2

theorem arrival {u : ℋ q.Term} (h : Ev (u.Paid s.h.c.d s.h.reach q.top (s.h.input c.a))) :
    Nonempty (Arrival c u) := by
  have hp : c.hit u.point := h.mono fun h => h.reaches
  obtain ⟨m, _, hm⟩ := c.report.valid.scale _ hp
  obtain ⟨T, hT⟩ := (c.report.time _ hp).2
  exact ⟨⟨m, T, h, hm, hT⟩⟩

end Coupon

namespace Arrival
variable {c : Coupon s w} {u : ℋ q.Term} (e : Arrival c u)

abbrev holds := s.h.Holds c.a.node u.atom.node c.m e.m e.T
@[price_unfold] abbrev due := q.due c.m e.m e.T

theorem Tmag : K.Mag (q.dt * e.T) (Real.exp (q.dt * (u.atom.s - c.a.s))) := by
  unfold Ticket.dt
  split
  · simpa only [one_mul] using e.time
  · simp only [zero_mul, Real.exp_zero]
    exact K.const_mag one_ne_zero

theorem predicted : K.Mag e.due (q.risk c.a u.atom) := by
  unfold due Ticket.due
  rw [mul_comm (q.n:ℝ)]
  exact e.Tmag.mul ((e.freq.div c.freq).pow _)

include e

theorem hit : c.hit u.point := e.paid.mono fun h => h.reaches

theorem later : Ev (c.a.s ≤ u.atom.s) := (c.report.time _ e.hit).1

theorem floor : R.base/2 ≤ e.m := (c.report.valid.range _ e.hit e.freq).1

theorem le_top : e.m ≤ q.top := (c.report.valid.range _ e.hit e.freq).2

variable [Ladder]

/-- Only the held regime of a nominal solve can cost more than incidentals. -/
theorem expensive (h : q.inc < e.due) : e.holds ∧ q.j = .nominal ∧ e.due = e.T := by
  obtain ⟨pos, red | hold⟩ := c.report.frequency _ e.hit c.freq e.freq e.time
  · have hf := e.floor
    rw [base_eq] at hf
    exact (h.not_ge (q.red c.le_top (by price only [hf]) pos red)).elim
  refine ⟨hold, ?_⟩
  simp only [due, Ticket.due, Ticket.dt, hold.freq, sub_self, mul_zero, add_zero] at h ⊢
  by_cases j : q.j = .nominal
  · simp [j]
  rw [ite_eq_right j, zero_mul] at h
  exact (q.incPos.asymm h).elim

theorem limit : e.due ≤ 2.06 * Ep.b + q.inc := by
  rcases le_or_gt e.due q.inc with h | h
  · price only [h]
  obtain ⟨f, -, eq⟩ := e.expensive h
  price only [eq, f.limit, q.incPos]

/-- Apply the scalar charge calculation from any starting coefficient
price, including arbitrarily favorable prices from a test. -/
theorem transport {b : ℝ} (l : ℕ) (hl : Ev (l ≤ u.l))
    (hz : q.Wt c.a.s (b - q.n * c.m) c.z) :
    q.Wt u.atom.s
      (b + e.due - q.n * e.m + q.inc - spillGain * l)
      (c.z * u.weight) := by
  have spill := spill_bd q.run (hl.mono fun h => Nat.cast_le.mpr h)
  have w := (weight_dom e.paid).trans (spill.dom.mul_left _)
  exact (Ticket.discount hz e.later w e.Tmag.bd).mono (by price -lex only [q.run_le])

theorem paid_end (l : ℕ) (hl : Ev (l ≤ u.l)) :
    q.Wt u.atom.s
      (q.c + q.inc + e.due - q.n * e.m + q.inc - spillGain * l)
      (c.z * u.weight) :=
  e.transport l hl (c.cost.mono (by price -lex))

/-- Fit a budget b (short, long, or tiny-source price). -/
abbrev Fits (b : ℝ) :=
  q.Wt u.atom.s (b - q.n * e.m + 4 * q.inc) (c.z * u.weight)

theorem fits {b : ℝ} (hd : e.due ≤ b - q.c + 2 * q.inc) : e.Fits b :=
  (e.paid_end 0 (Ev.all (Nat.zero_le _))).mono (by price -lex only [hd])

theorem cheap (hh : ¬e.holds) : e.Fits q.short := by
  have : e.due ≤ q.inc := le_of_not_gt fun h => hh (e.expensive h).1
  exact e.fits (by price only [this, q.sign, q.incPos])

theorem spills (hl : Ev (s.h.spills ≤ u.l)) : e.Fits q.tiny :=
  (e.paid_end _ hl).mono (by price -lex only [e.limit, q.incPos, s.spills])

theorem long : e.Fits q.long := e.fits (by price -lex only [e.limit, q.incPos])

theorem short (hl : Ev (¬q.MarkLong c.a u.atom)) : e.Fits q.short := by
  cases hm : q.mark
  · rcases le_or_gt e.due (q.t * Ep.b + q.inc) with h | h
    · exact e.fits (by price -lex only [h, q.incPos])
    -- Exceeding the short price forces a positive entry pose.
    obtain ⟨hh, hj, eq⟩ := e.expensive (by price only [h, q.sign])
    have hd' : q.t * Ep.b < e.T := by price -lex only [h, eq, q.incPos]
    have ht : q.t < 2.06 := (mul_lt_mul_iff_left₀ (by price : 0 < Ep.b)).mp
      (hd'.trans_le hh.limit)
    have gap := c.gap ⟨hm, hj, ht⟩ hh.high (hh.entry _ hd')
    exact (e.transport (b := q.short-e.due) 0 (Ev.all (Nat.zero_le _)) (gap _)).mono
      (by price -lex only [q.incPos])
  · apply e.fits
    have h : e.due ≤ q.bar := e.predicted.lo.le (.of_le (by
      evt [hl] with hl
      have hn : q.risk c.a u.atom ≤ _ := not_lt.mp fun h => hl ⟨hm, h⟩
      rwa [Real.norm_of_nonneg (by unfold Ticket.risk Atom.M len; positivity)]))
    rw [Ticket.short, (q.marked hm).1]
    price -lex only [h]

/-- A positively marked piece will carry the peel geometry and
high frequency needed for labeling. -/
theorem peel (hl : Ev (q.MarkLong c.a u.atom)) :
    q.mark = true ∧ 1.0558 * Ep.a ≤ e.m ∧ s.h.Peels u.atom.node := by
  have hm : q.mark = true := Ev.const_iff.mp (hl.mono fun h => h.1)
  refine ⟨hm, ?_⟩
  have hd : q.bar ≤ e.due :=
    Scale.Lo.le (.of_ge (hl.mono fun h => h.2.le.trans (Real.le_norm_self _))) e.predicted.bd
  obtain ⟨f, -, eq⟩ := e.expensive (by price only [hd, q.incPos])
  rw [f.freq]
  exact ⟨f.high, f.peel (by price -lex only [hd, eq, q.incPos])⟩

theorem low (hl : Ev (u.atom.M ≤ K.val ^ (0.9 * R.base))) :
    e.m ≤ 0.9 * R.base ∧ e.Fits q.short := by
  have h : e.m ≤ 0.9 * R.base :=
    e.freq.lo.le (.of_le (hl.mono fun h => by
      rwa [Real.norm_of_nonneg (by exact Real.sqrt_nonneg _)]))
  refine ⟨h, e.cheap fun hh => ?_⟩
  rw [base_eq, hh.freq] at h
  price only [h, hh.high]

end Arrival

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path
