module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Finance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Running the EPath solver on one start current

An atom's contribution consists of
* the waves along the run; these are marked long or short using
  the loss predictor, with positive marking guaranteeing peel;
* terms addressing stop currents. Low stops return currents
  themselves as slow sources; core stops need EDrop; the rest are
  written off as errors.

We do this taking a real part after scaling at production, to handle
directly both marking and temporal weights. The contribution is
`Stage.pay`; see `Coupon.pay` for the estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path

open scoped Accelerate FastAdditive

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Price

open I Run
open Ep (K)

section Realization

variable {ι : Type}

/-- Realize the contribution with a complex coefficient. -/
def cash (z : ℂ) : Twin.Field ι ℂ →+ Twin.Field ι ℝ where
  toFun u x i := (z * u x i).re
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp only [Pi.add_apply, mul_add, Complex.add_re]

theorem cash_mul (z w : ℂ) (u : Twin.Field ι ℂ) :
    cash (z*w) u = cash z (w • u) :=
  funext fun x => funext fun i => congrArg Complex.re (mul_assoc z w (u x i))

theorem tsupport_cash (z : ℂ) (u : Twin.Field ι ℂ) :
    tsupport (cash z u) ⊆ tsupport u :=
  closure_mono fun _ hx he => hx (by ext; simp [cash, he])

variable [Fintype ι]

theorem act_cash (P : Twin ι) (z : ℂ) {u : Twin.Field ι ℂ} (hu : ∀ x, CAt 2 u x) :
    P.act (cash z u) = cash z (P.act u) :=
  funext fun x => P.act_clm (Complex.reCLM.comp (ContinuousLinearMap.lsmul ℝ ℂ z)) (hu x)

private def realMap : (Twin.Idx ι → ℂ) →L[ℝ] Twin.Idx ι → ℝ :=
  .pi fun i => Complex.reCLM.comp (.proj i)

end Realization

variable [Epoch] {q : Ticket}

section Convert
open Gauge

variable {ι : Type} [Fintype ι] {d : View K (X 4)}
    {b c m : ℝ} {t : ℋ ℝ} {z : ℋ ℂ} {u : ℋ (Twin.Field ι ℂ)} {n : ℕ}

/-- Starts no earlier than one before t (allow short patch offsets). -/
def After {E : Type} [Zero E] (t : ℋ ℝ) (u : ℋ (X 4 → E)) :=
  Ev (tsupport u ⊆ {x | t ≤ x 0 + 1})

omit [Fintype ι] in
theorem W_at (hz : q.Wt t b z) (ha : After t u) {x : ℋ (X 4)}
    (hs : Ev (x ∈ tsupport u)) :
    K.g.Dom z (q.W (x 0) * K.val ^ b) :=
  (hz.shift (by evt [ha, hs] with a s; exact a s)).dom

theorem cash_band (hz : q.Wt t b z) (ha : After t u)
    (hu : d.bare.Band n m c u) :
    (d.growth q.γ).Band n m (b+c) (cash z u) := by
  rw [add_comm b c]
  refine (hu.smul_supported z ?_).map realMap
  intro x hx hs
  refine ⟨hx, ?_⟩
  change K.g.Dom (‖z‖ * 1) _
  simp only [mul_one]
  exact (W_at hz ha hs).norm

theorem cash_null (hz : q.Wt t b z) (ha : After t u)
    (hu : ∀ a, d.bare.Bd a u) (a : ℝ) :
    (d.growth q.γ).Bd a (cash z u) := by
  intro x hx
  by_cases hs : Ev (x ∈ tsupport u)
  · refine (((W_at hz ha hs).smul (hu (a-b) x hx)).clm realMap).congr_right ?_
    evt []
    change _ * (1 * _) = q.W (x 0) * _
    rw [one_mul, mul_assoc, ← Real.rpow_add K.pos, add_sub_cancel]
  · rw [← Ev.not_iff] at hs
    exact Dom.zero.congr (hs.mono fun h =>
      (image_eq_zero_of_notMem_tsupport (fun e => h (tsupport_cash _ _ e))).symm)

end Convert

variable {s : Stage q} {w : Slot} {c : Coupon s w} {u : ℋ q.Term}

section Time

omit [Epoch] in
theorem d_range [Cur] (k : Clock) : 0 < k.d ∧ k.d < 1 := ⟨k.pos, k.lt_one⟩

theorem Stage.delay (s : Stage q) : Margin s.h.c.d :=
  ⟨Ev.all ⟨s.h.c.pos, (d_range _).2.le⟩, s.guides.good.d_mag.lo⟩

omit [Epoch] in
theorem window_size (b : ℝ) :
    Ev (100 ≤ length ∧ b * Real.log K.val + 3 ≤ 0.09 * length) := by
  evt [K.large (Real.exp (100 * (1 + |b|)))] with h
  rw [← Real.le_log_iff_exp_le K.pos] at h
  have hsq : (Real.log K.val)^2 ≤ length :=
    pow_le_pow_right₀ (by price) (by decide)
  price

variable {t t' : ℋ ℝ} {slow : Bool} {v : ℋ q.k.Field}

theorem After.of_ne (h : Ev (∀ x, v x ≠ 0 → t ≤ x 0 + 1)) : After t v :=
  h.mono fun h => closure_minimal (fun x hx => h x hx)
    (isClosed_le continuous_const (by fun_prop))

theorem After.shift (h : After t v) (he : Ev (t' ≤ t)) : After t' v := by
  unfold After at *
  evt [h, he]
  exact fun _ hx => he.trans (h hx)

/-- Combining the two time checks: `After` (to restore correct
temporal weight) plus the desired output mask. -/
structure Timely (q : Ticket) (w : Slot) (slow : Bool) (t : ℋ ℝ) (v : ℋ q.k.Field) : Prop where
  after : After t v
  mask : Ev (tsupport v ⊆ w.mask q slow)

theorem Timely.of_ne (h : Ev (∀ x, v x ≠ 0 → t ≤ x 0 + 1 ∧ x ∈ w.mask q slow)) :
    Timely q w slow t v :=
  ⟨After.of_ne (h.mono fun h x hx => (h x hx).1),
   h.mono fun h => closure_minimal (fun x hx => (h x hx).2) (w.closed ..)⟩

theorem Timely.cashTime (h : Timely q w slow t v) {z : ℋ ℂ} :
    Ev (tsupport (cash z v) ⊆ w.mask q slow) :=
  h.mask.mono fun h => (tsupport_cash ..).trans h

/-- Temporal extent, after allowing constant offsets at the end. -/
theorem Arrival.mask (e : Arrival c u) (slow : Bool) :
    Ev (∀ x : X 4, c.a.s ≤ x 0 → x 0 ≤ u.atom.s + 3 → x ∈ w.mask q slow) := by
  evt [e.time.bd (e.T+1) (by price), window_size (e.T+1), c.window, c.past] with he hw hc hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos K.pos,
    Real.exp_le_exp, mul_comm] at he
  intro x hx hx'
  refine ⟨by price! only [he, hw, hc, hx, hx'], fun h => ?_⟩
  split <;> price! only [hp h, hx]

theorem Arrival.timing (e : Arrival c u)
    (hv : Ev (∀ x, v x ≠ 0 → u.atom.s ≤ x 0 + 1 ∧ c.a.s ≤ x 0 ∧ x 0 ≤ u.atom.s + 3)) :
    Timely q w slow u.atom.s v := by
  apply Timely.of_ne
  evt [e.mask slow, hv] with hm hv
  intro x hx
  exact ⟨(hv x hx).1, hm x (hv x hx).2.1 (hv x hx).2.2⟩

theorem collar [Cur] : R.h ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le (neg_nonpos.mpr R.mesh_pos.le)

end Time

section Book
namespace Arrival
variable (e : Arrival c u)

theorem book : Book.WorksAt s.h.c q.C s.B u.atom e.m :=
  s.book.reached s.guides.good c.report.valid e.hit e.freq

theorem lower : R.base/4 ≤ e.m ∧ 0 ≤ e.m := by
  price only [e.floor, R.base_pos]

/-- Charged contribution from any of the endpoint types (book current,
run body or drop). -/
theorem charge {d : View K (X 4)} {v : ℋ q.k.Field} {b x : ℝ}
    (h : e.Fits b) (ha : After u.atom.s v)
    (hv : d.bare.Band q.n x (q.n * e.m + 2*q.inc) v) :
    (d.growth q.γ).Band q.n x (b + 6*q.inc) (cash (c.z * u.weight) v) :=
  (cash_band h ha hv).grow (by price -lex)

include e

theorem current_time :
    Timely q w true u.atom.s (s.B.J q.C u.atom) := by
  apply e.timing
  evt [e.book.short_J, e.later] with hj hl
  intro x hx
  price! only [(hj x hx).1, hl, collar]

theorem current [Ladder] {b : ℝ} (h : e.Fits b) :
    q.here.Band q.n e.m (b + 6*q.inc) (cash (c.z * u.weight) (s.B.J q.C u.atom)) := by
  apply e.charge (d := q.here) h e.current_time.after
  have h0 : q.here.bare.Band 0 e.m (100*e.m) (s.B.J q.C u.atom) :=
    (View.band_zero_bare e.lower.2).mpr fun x _ => (e.book.tame_J x).sym
  refine (h0.trade q.n).grow ?_
  rw [Nat.sub_zero, max_eq_left e.lower.2]
  price -lex only [e.le_top, q.top_le, q.incPos]

end Arrival
end Book

section Stop

open Classical in
/-- Resolve a stopped current. -/
def Stage.endPayment (s : Stage q) [Cur] (z : ℂ) (u : q.Term) : q.Out :=
  if s.h.spills ≤ u.l then 0
  else if u.atom.M ≤ K.val ^ (0.9 * R.base) then
    (0, 0, cash (z * u.weight) (s.B.J q.C u.atom))
  else if Drop.Gate s.h.r u.atom.node then
    (cash (z * u.weight) (s.drop s.B u.atom), 0, 0)
  else 0

namespace Arrival
open scoped Dominance

variable (e : Arrival c u)
include e

theorem outside (ho : Ev (∀ x ∈ Ep.wedge 25, s.h.c.d ≤ dist x u.atom.pt)) :
    Paid q w (6*q.inc) (cash (c.z * u.weight) (s.B.J q.C u.atom)) 0 := by
  apply Paid.writeoff
  intro x hx
  have hlt : Ev (K.val ^ (-0.9 * R.mesh) < s.h.c.d) := by
    dominance only [R.mesh_pos, s.delay.2, s.h.c.eventual]
  apply Gauge.Dom.zero.congr
  change Ev (x ∈ Ep.wedge 25) at hx
  evt [hx, ho, hlt, e.book.short_J] with hx ho hlt hj
  have he : s.B.J q.C u.atom x = 0 :=
    by_contradiction fun h => hlt.not_ge ((ho x hx).trans (hj x h).2)
  ext
  simp [cash, he]

variable [Ladder]

/-- At the gate use the short EDrop solution. -/
theorem gate (hg : Ev (Drop.Gate s.h.r u.atom.node)) :
    Paid q w (6*q.inc) (cash (c.z * u.weight) (s.B.J q.C u.atom))
      (cash (c.z * u.weight) (s.drop s.B u.atom), 0, 0) := by
  have fit := e.cheap fun h => h.notGate hg
  let v : ℋ q.k.Field := s.drop s.B u.atom
  have det : Drop.Detached q.C s.h.r s.B u.atom e.m v :=
    s.drops _ _ _ _ e.lower.1 e.freq hg e.book
  have lag : Ev (s.h.r ^ 5 ≤ u.atom.s - c.a.s) := by
    evt [c.report.exit, e.hit, hg] with he hp hg
    exact (he u.point hp).2 hg
  have ht : Timely q w false u.atom.s v := e.timing (by
    evt [det.short, s.margin.1, lag] with hs hm hl
    have hr : s.h.r ^ 5 ≤ 1 := pow_le_one₀ hm.1.le hm.2
    intro x hx
    price! only [hr, hl, hs x hx])
  have hv : q.here.bare.Band q.n q.cap (q.n * e.m + 2*q.inc) v := by
    refine ((det.band _ q.n_le).widen ?_).grow ?_
    · price only [e.le_top]
    · price -lex only [q.drop_le e.le_top, q.incPos]
  apply (Paid.emitShort (e.charge (d := q.here) fit ht.after hv) ht.cashTime).diff
  let f : ℋ q.k.Field := q.P.act v - s.B.J q.C u.atom
  have ha : After u.atom.s f := by
    unfold After
    evt [ht.after, e.current_time.after] with h₁ h₂
    exact (tsupport_sub ..).trans (Set.union_subset ((q.P.tsupport_act _).trans h₁) h₂)
  have hn : ∀ a, q.here.bare.Bd a f := fun a => (det.error 0 a).bd
  refine (cash_null (d := q.here) fit ha hn _).congr ?_
  evt [det.smooth] with hs
  unfold f
  rw [map_sub, act_cash]
  exact fun x => (hs x trivial).lower (by decide)

open Classical in
theorem stop (he : Ev (¬ (s.h.input c.a).Can u.point)) :
    Paid q w (6*q.inc) (cash (c.z * u.weight) (s.B.J q.C u.atom))
      (s.endPayment c.z u) := by
  unfold Stage.endPayment
  refine Paid.branch (fun hb => .writeoff (e.current (e.spills hb)).bd) fun hb => ?_
  refine Paid.branch (fun hl => ?_) fun hl => ?_
  · obtain ⟨hm, h⟩ := e.low hl
    rw [base_eq] at hm
    have hm' : e.m ≤ slowCut := by price only [hm]
    exact Paid.emitSlow ((e.current h).widen hm') e.current_time.cashTime
  refine Paid.branch e.gate fun hg => e.outside ?_
  evt [hb, hl, hg, e.hit, c.report.exit, he] with hb hl hg hp hx he
  exact ((((hx u.point hp).1 he).resolve_left hb).resolve_left hl).resolve_left hg

end Arrival
end Stop

section Body

open Classical in
def Ticket.bodyPayment (q : Ticket) [Cur] (a : q.A) (z : ℂ) (p : q.Piece) : q.Out :=
  if q.MarkLong a p.atom then
    (0, cash (z * p.weight) p.u, 0)
  else
    (cash (z * p.weight) p.u, 0, 0)

/-- Test to justify labeling peeled waves as long pieces. -/
def CanLabel : Prop :=
  ∀ {q : Ticket} {s : Stage q} {w : Slot} {c : Coupon s w} {p : ℋ q.Piece}
    (e : Arrival c p.toTerm),
    Ev (p.Fits s.h.c.d s.B) → q.mark = true →
    1.0558 * Ep.a ≤ e.m → s.h.Peels p.atom.node →
    K.Modt (c.z * p.weight) →
      Labeled q (cash (c.z * p.weight) p.u)

structure Body {p : ℋ q.Piece} (e : Arrival c p.toTerm) : Prop where
  fits : Ev (p.Fits s.h.c.d s.B)
  wave (x : ℋ (X 4)) : K.Tame x (e.m + Run.fee * Ep.a) q.run p.u

namespace Body
variable {p : ℋ q.Piece} {e : Arrival c p.toTerm}

theorem smooth (h : Body e) : Ev (∀ x, CAt 2 p.u x) :=
  Ev.forall_iff.mpr fun x => (h.wave x).smooth.mono fun h => h.lower le_top

theorem timing (h : Body e) : Timely q w false p.atom.s p.u := by
  apply e.timing
  evt [h.fits, e.later] with hf hl
  intro x hx
  price! only [(hf.support x hx).1, hf.sep.2, hl, collar, (d_range s.h.c).2]

open Classical in
theorem paid [Ladder] (h : Body e) (label : CanLabel) :
    Paid q w (6*q.inc) (cash (c.z * p.weight) (q.P.act p.u))
      (q.bodyPayment c.a c.z p) := by
  have ht := h.timing
  have hv (d : View K (X 4)) :
      d.bare.Band q.n q.cap (q.n * e.m + 2*q.inc) p.u := by
    have hw : 0 ≤ e.m + Run.fee * Ep.a := by price only [e.lower.2]
    have hw' : d.bare.Band 0 _ _ p.u :=
      (View.band_zero_bare hw).mpr fun x _ => (h.wave x).sym
    refine ((hw'.trade q.n).widen ?_).grow ?_
    · price only [e.le_top]
    · rw [Nat.sub_zero, max_eq_left hw]
      price -lex only [q.run_le, q.wave_le]
  have he := h.smooth.mono fun hu => act_cash q.P (c.z * p.weight) hu
  unfold Ticket.bodyPayment
  refine Paid.congr (Paid.branch (fun hl => ?_) (fun hl => ?_)) he
  · obtain ⟨hm, hi, hp⟩ := e.peel hl
    have hz := label e h.fits hm hi hp
      (Ticket.Wt.plain e.long (q.marked hm).2).modt
    exact Paid.emitLong (e.charge e.long ht.after (hv q.all)) ht.cashTime hz
  · exact Paid.emitShort (e.charge (e.short hl) ht.after (hv q.here)) ht.cashTime

end Body
end Body

/-- Full answer for a start current. -/
def Stage.pay (s : Stage q) [Cur] (a : q.A) (z : ℂ) : q.Out :=
  let r := s.run (s.h.input a)
  (∑ i ∈ Finset.range r.pieces, q.bodyPayment a z (r.piece i)) +
  (∑ i ∈ Finset.range r.stops, s.endPayment z (r.stop i))

namespace Coupon
variable (c : Coupon s w)

abbrev res [Cur] := s.run (s.h.input c.a)
abbrev error [Cur] := c.res.residual q.C s.B (s.h.input c.a)

theorem good : Solution.Good s.h.c s.h.reach q.top q.C s.B (s.h.input c.a) c.res :=
  s.runs _ c.report.valid

theorem pieces {i : ℋ ℕ} (hi : Ev (i ∈ Finset.range c.res.pieces)) :
    ∃ e : Arrival c (c.res.piece i).toTerm, Body e := by
  obtain ⟨lt, h, fits⟩ := c.good.piece_info hi
  obtain ⟨e⟩ := c.arrival h
  exact ⟨e, fits, c.good.wave i lt _ e.freq⟩

theorem stops {i : ℋ ℕ} (hi : Ev (i ∈ Finset.range c.res.stops)) :
    Nonempty (Arrival c (c.res.stop i)) ∧
      Ev (¬ (s.h.input c.a).Can (c.res.stop i).point) := by
  obtain ⟨h, stop⟩ := c.good.stop_info hi
  exact ⟨c.arrival h, stop⟩

private theorem afterSum {r : ℋ (Finset ℕ)} {f : ℋ (ℕ → q.k.Field)} {g : ℋ (ℕ → ℂ)}
    (h : ∀ i : ℋ ℕ, Ev (i ∈ r) → After c.a.s (f i)) :
    After c.a.s (∑ i ∈ r, g i • f i) :=
  maskSum fun i hi => (h i hi).mono fun h =>
    (tsupport_smul_subset_right (fun _ => g i) (f i)).trans h

-- To cash out the negligible equation error we check temporal support
-- of body & terminal also as *inputs* to the payment rule.

theorem residual_after : After c.a.s c.error := by
  have start := s.book.reached s.guides.good c.report.valid (a := c.a)
    (Ev.all Input.Reaches.start) c.freq
  have h₀ : After c.a.s (s.B.J q.C c.a) :=
    After.of_ne (start.short_J.mono fun h x hx =>
      (h x hx).1.1.trans (le_add_of_nonneg_right zero_le_one))
  have hb : After c.a.s c.res.body := by
    apply c.afterSum
    intro i hi
    obtain ⟨e, h⟩ := c.pieces hi
    exact h.timing.after.shift e.later
  have ht : After c.a.s (c.res.terminal q.C s.B) := by
    apply c.afterSum
    intro i hi
    obtain ⟨e⟩ := (c.stops hi).1
    exact e.current_time.after.shift e.later
  unfold After at h₀ hb ht ⊢
  evt [h₀, hb, ht]
  exact (tsupport_add ..).trans (Set.union_subset
    ((tsupport_sub ..).trans (Set.union_subset ((q.P.tsupport_act _).trans hb) h₀)) ht)

theorem residual_bd (a : ℝ) : q.here.bare.Bd a c.error := by
  obtain ⟨b, hb'⟩ := s.guides.length (max (q.k.rate R) 0)
  intro x _
  refine (c.good.equation x (a-b-q.run) (Ev.all (.inl rfl))).trans ?_
  change K.g.Dom (Real.exp (max (q.k.rate R) 0 * (s.h.steps * (3*s.h.c.d/2))) *
    K.val ^ (a - b - q.run + q.run)) (1 * K.val ^ a)
  refine (hb'.dom.mul_right _).congr_right ?_
  evt []
  rw [sub_add_cancel, ← Real.rpow_add K.pos, add_sub_cancel, one_mul]

theorem body_source : Ev (
    (∑ i ∈ Finset.range c.res.pieces, cash (c.z * (c.res.piece i).weight)
      (q.P.act (c.res.piece i).u)) =
    cash c.z (q.P.act c.res.body)) := by
  have hs : Ev (∀ i ∈ Finset.range c.res.pieces, ∀ x, CAt 2 (c.res.piece i).u x) := by
    refine Ev.forall_imp.mpr fun i hi => ?_
    obtain ⟨_, h⟩ := c.pieces hi
    exact h.smooth
  evt [hs]
  simp only [cash_mul, ← map_sum]
  congr 1
  funext x
  unfold Solution.body
  rw [Finset.sum_apply, Twin.act_sum]
  · exact Finset.sum_congr rfl fun i hi => (q.P.act_smul (c.res.piece i).weight (hs i hi x)).symm
  · intro i hi
    exact contDiffAt_const.smul (hs i hi x)

variable [Ladder]

theorem pay (label : CanLabel) :
    Paid q w (7*q.inc) (cash c.z (s.B.J q.C c.a)) (s.pay c.a c.z) := by
  obtain ⟨nb, nt⟩ := c.good.card
  have hb : Paid q w (6*q.inc+q.run) (cash c.z (q.P.act c.res.body))
      (∑ i ∈ Finset.range c.res.pieces, q.bodyPayment c.a c.z (c.res.piece i)) := by
    refine Paid.congr ?_ c.body_source
    refine Paid.sum nb fun i hi => ?_
    obtain ⟨_, h⟩ := c.pieces hi
    exact h.paid label
  have ht : Paid q w (6*q.inc+q.run) (cash c.z (c.res.terminal q.C s.B))
      (∑ i ∈ Finset.range c.res.stops, s.endPayment c.z (c.res.stop i)) := by
    simp only [Solution.terminal, map_sum, ← cash_mul]
    refine Paid.sum nt fun i hi => ?_
    obtain ⟨⟨e⟩, he⟩ := c.stops hi
    exact e.stop he
  apply ((hb.add ht).grow (by price -lex only [q.run_le])).diff
  refine (cash_null (d := q.here) c.cost c.residual_after c.residual_bd _).congr ?_
  evt []
  rw [← map_add, ← map_sub, add_sub_right_comm]
  rfl

end Coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path
