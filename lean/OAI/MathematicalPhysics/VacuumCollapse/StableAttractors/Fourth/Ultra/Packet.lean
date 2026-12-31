module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Mixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Rules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# EXUltra: Retarded reduction of short forcing packets

Goal: `Packet.reduction` (see `Reduce`). Given a unit periodic forcing,
on the required side of the inlet, produce a periodic approximate solution
with the same support constraint; split the residual into a band part and
a small part. We can do this under the hypotheses of the tiles estimate
with net decay for retained products, allowing some perturbation as there.

Core construction: one short forcing **packet**. We run out a finite
number of seams, long enough to discard the last retained data in the small
error. All propagation across seams uses the retention operator `R`;
we prove estimates via the homogeneous retained product (`Codec.send`).
We blend waves in short transitions to get an actual smooth field.
The key to its equation near each seam is to locally replace the jump by a
wave from the codec repair `D` (plus that final discard).
This works because the seam data to which `R` and `D` are applied have
enough inlet buffer, from outflow (first seam: forcing expired in time).
Thus we have representatives of the residual, and they split as required
using `D`'s tail bound.

Organization:
* Ordinary constructions with exact support (packet definitions, `Packet.Law`
  for seam geometry and wave properties). `Reply` specifies the desired
  output minus estimates; `Law.reply` checks the packet satisfies it.
* Mixed and band estimates (`Packet.Good`, in particular `Good.bounds`).
* Assembly (`Kit.packet`, `Kit.cover`, `fromKit`): a `Kit` yields a reply
  for each packet satisfying the estimates; sum these then wrap in time.
  Finally check all costs and required `Kit` assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive FastFinite

@[expose] public section
noncomputable section
open scoped Price

section

open Slab Slab.SM
open Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {K : ℝ}

/-- Response contract respected by summation. Initial problem `op P _ = f`;
respond with a field on the required side of the inlet and a split residual,
both within a given time set. -/
structure Reply (K : ℝ) (S : Setup ι) (P : Medium ι) (T : Set ℝ)
    (f u g e : Fld ι) : Prop where
  support (y : X 4) : S.inlet y < 0 ∨ y 0 ∉ T → u y = 0
  collar (y : X 4) : S.inlet y < K ^ (-10:ℝ) ∨ y 0 ∉ T → g y = 0 ∧ e y = 0
  equation (y : X 4) : S.outlet y ≤ -margin K → op P u y = f y + g y + e y

theorem Reply.sum {S : Setup ι} {P : Medium ι} {T : Set ℝ}
    {I : Type*} (s : Finset I) {f u g e : I → Fld ι}
    (h : ∀ i ∈ s, Reply K S P T (f i) (u i) (g i) (e i)) :
    Reply K S P T (∑ i ∈ s, f i) (∑ i ∈ s, u i) (∑ i ∈ s, g i) (∑ i ∈ s, e i) where
  support y hy := by
    rw [SM.sum_apply]
    exact Finset.sum_eq_zero fun i hi => (h i hi).support y hy
  collar y hy := by
    rw [SM.sum_apply, SM.sum_apply]
    exact ⟨Finset.sum_eq_zero fun i hi => ((h i hi).collar y hy).1,
      Finset.sum_eq_zero fun i hi => ((h i hi).collar y hy).2⟩
  equation y hy := by
    rw [← applyOp_apply, map_sum]
    simp only [SM.sum_apply, applyOp_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h i hi).equation y hy

/-- Internal parameters for the rollout of a packet. -/
structure Packet (K : ℝ) (ι : Type) [Fintype ι] where
  S : Setup ι
  P : Medium ι
  c : Codec ι
  f : Fld ι
  start : ℝ
  τ : ℕ → ℝ
  N : ℕ

namespace Packet

private theorem cut_nonzero {a b : ℝ} (hK : 0 < K) (hab : a ≤ b) {u : Fld ι} {y : X 4}
    (h : mult (riseTime K a - riseTime K b) u y ≠ 0) :
    y 0 ∈ Ioo a (b + 1/K) ∧ u y ≠ 0 := by
  rw [mult_apply, SM.sub_apply] at h
  obtain ⟨hne, hu⟩ := smul_ne_zero_iff.mp h
  rw [sub_ne_zero] at hne
  refine ⟨⟨?_, ?_⟩, hu⟩ <;> by_contra! n <;> apply hne
  · rw [(rise_left hK n).self_of_nhds, (rise_left hK (n.trans hab)).self_of_nhds]
  · have na : a + 1/K ≤ y 0 := by price only [n, hab]
    rw [(rise_right hK na).self_of_nhds, (rise_right hK n).self_of_nhds]

section
variable (r : Packet K ι)

/-- Wave ending at seam j (also evaluated a little past it).
The last seam is taken as usual but its retained data are
discarded, for a zero outgoing wave. -/
def wave : ℕ → Fld ι
  | 0 => solve r.P r.start (0, r.f)
  | j+1 =>
    carry r.P (r.τ j)
      (if j = r.N then 0 else r.c.R (r.τ j) (data (r.τ j) (wave j)))

-- j ranges from 0 to N; τ j the seam, joining waves j and j+1.
-- p: incident data, q: retained by codec, kept: actually passed on, d: codec repair.
-- Under Law, p ≡ q + d up to the outlet; discard is zero except possibly at final seam.

def p (j : ℕ) := data (r.τ j) (r.wave j)
def q (j : ℕ) := r.c.R (r.τ j) (r.p j)
def kept (j : ℕ) := if j = r.N then 0 else r.q j
def discard (j : ℕ) := r.q j - r.kept j
def d (j : ℕ) := r.c.D (r.τ j) (r.p j)

theorem wave_next (j : ℕ) : r.wave (j+1) = carry r.P (r.τ j) (r.kept j) := rfl

def left : ℕ → ℝ
  | 0 => r.start
  | j+1 => r.τ j

def switch (j : ℕ) := riseTime K (r.left j)
def window (j : ℕ) := r.switch j - r.switch (j+1)
/-- Piece of output field, using wave j from left edge up to and a
little beyond seam j. -/
def chunk (j : ℕ) := mult (r.window j) (r.wave j)

/-- Wave carrying the datum (d + discard) at seam j. The actual seam
difference has this datum on the inner domain.
`lo` uses just the low part of d and the reference operator. -/
def full (j : ℕ) := carry r.P (r.τ j) (r.d j + r.discard j)
def lo (j : ℕ) := carry r.S.base (r.τ j) (low (K ^ tileCost) (r.d j))

/-- Pieces of the seam residual. Band plus error add up to minus the full
commutator, under our hypotheses (`Law.balance`).
Both defined with gate for inlet support. -/
def band (j : ℕ) := mult (-gate K r.S.inlet) (comm r.S.base (r.switch (j+1)) (r.lo j))
def error (j : ℕ) := mult (-gate K r.S.inlet)
  (comm r.P (r.switch (j+1)) (r.full j) - comm r.S.base (r.switch (j+1)) (r.lo j))

def u := ∑ j ∈ Finset.range (r.N+1), r.chunk j
def g := ∑ j ∈ Finset.range (r.N+1), r.band j
def e := ∑ j ∈ Finset.range (r.N+1), r.error j

/-- Upper bound for time support. -/
def stop := r.τ r.N + 1/K

theorem q_send {j : ℕ} (hj : j ≤ r.N) :
    r.q j = r.c.send r.P r.τ 0 j (r.p 0) := by
  refine r.c.hom r.P r.τ j r.p fun i hi => ?_
  rw [p, wave_next, kept, ite_eq_right (by omega)]
  rfl

/-- Internal conditions. The forcing starts one step after start and
is gone after four steps; the first seam is at five steps. -/
structure Law : Prop where
  wide : Wide K
  sixth : K ^ (-6:ℝ) ≤ margin K
  stage : Stage r.P univ
  inlet : Exit K r.P univ r.S.inlet
  outlet : Slow K r.P univ r.S.outlet
  gateGood : GateGood K r.S.inlet
  support : ∀ t p, Supported r.S t (K ^ (-6:ℝ)) (r.c.R t p)
  repair : ∀ t p, Supported r.S t (K ^ (-3:ℝ)) p →
    Supported r.S t (K ^ (-6:ℝ)) (r.c.D t p) ∧
      Beyond r.S t (K ^ (-5:ℝ)) (p - r.c.R t p - r.c.D t p)
  grid : Grid K r.τ 0 r.N
  init : r.τ 0 = r.start + 5/K
  live : ∀ y, r.f y ≠ 0 →
    0 ≤ r.S.inlet y ∧ r.start + 1/K < y 0 ∧ y 0 < r.τ 0 - 1/K

end

namespace Law
variable {r : Packet K ι} (h : r.Law) {j : ℕ} {t : ℝ}
include h

theorem pos : 0 < K := zero_lt_one.trans h.wide.big

theorem gap (hj : j ≤ r.N) :
    r.τ j - r.left j ∈ Icc (1/K) (5/K) := by
  cases j with
  | zero => rw [h.init, left]; constructor <;> price only [h.pos]
  | succ i =>
    obtain ⟨lo, hi⟩ := h.grid.step i (Nat.zero_le _) hj
    exact ⟨lo, hi.trans (by price only [h.pos])⟩

theorem seam_mem (hj : j ≤ r.N) : r.τ j ∈ Icc (r.start + 5/K) (r.τ r.N) :=
  ⟨h.init ▸ h.grid.mono h.pos le_rfl (Nat.zero_le _) hj,
    h.grid.mono h.pos (Nat.zero_le _) hj le_rfl⟩

theorem piece_step (hj : j ≤ r.N) (ht : t ∈ Icc (r.left j) (r.τ j + 1/K)) :
    Step K univ (r.left j) t := by
  refine ⟨⟨sub_nonneg.mpr ht.1, ?_⟩, subset_univ _⟩
  price only [h.pos, ht.2, (h.gap hj).2]

theorem seam_time (hj : j ≤ r.N) : r.τ j ∈ Icc (r.left j) (r.τ j + 1/K) := by
  constructor <;> price only [h.pos, (h.gap hj).1]

theorem transition_step (ht : t ∈ Icc (r.τ j) (r.τ j + 1/K)) :
    Step K univ (r.τ j) t :=
  ⟨⟨sub_nonneg.mpr ht.1, by price only [ht.2, h.pos]⟩, subset_univ _⟩

theorem data_zero : data r.start (r.wave 0) = 0 :=
  (solve_spec h.stage.wave ..).1

private theorem op_wave (j : ℕ) (y : X 4) :
    op r.P (r.wave j) y = if j = 0 then r.f y else 0 := by
  cases j with
  | zero => exact congrFun (solve_spec h.stage.wave ..).2 _
  | succ i =>
    rw [ite_eq_right (by omega)]
    exact congrFun (carry_spec h.stage.wave ..).2 _

theorem data_next (j) : data (r.τ j) (r.wave (j+1)) = r.kept j :=
  (carry_spec h.stage.wave ..).1

private theorem active {y : X 4} (hy : op r.P (r.wave j) y ≠ 0) :
    0 ≤ r.S.inlet y ∧ r.left j + 1/K < y 0 ∧ y 0 < r.τ j - 1/K := by
  rw [h.op_wave] at hy
  split at hy
  · subst j; exact h.live y hy
  · exact (hy rfl).elim

private theorem quiet_start (y : X 4) (hy : y 0 ∈ Icc r.start (r.start + 1/K)) :
    r.wave 0 y = 0 := by
  let A : Wall := ⟨0, 1, 0⟩
  have hz : atPt y.tail (data (y 0) (r.wave 0)) = 0 := by
    refine h.stage.zero_one hy.1 (subset_univ _) (A := A) ?_ ?_ ?_ _ ?_
    · intro _ _ he
      simp [A, Wall.line] at he
    · intro z hz _
      exact not_ne_iff.mp fun a => (h.active a).2.1.not_ge (hz.2.trans hy.2)
    · rw [h.data_zero]; exact fun _ _ => map_zero _
    · simp [A, Wall.line]
  have : r.wave 0 (X.cons (y 0) y.tail) = 0 := congrArg Prod.fst hz
  rwa [X.cons_tail] at this

theorem kept_support (j) :
    Supported r.S (r.τ j) (K ^ (-6:ℝ)) (r.kept j) := by
  rw [kept]
  split
  · exact fun _ _ => map_zero _
  exact h.support _ _

/-- Through the window of chunk j: on correct side of inlet. -/
theorem wave_support (hj : j ≤ r.N)
    (ht : t ∈ Icc (r.left j) (r.τ j + 1/K)) :
    Supported r.S t 0 (data t (r.wave j)) := by
  refine h.stage.stay h.wide (h.piece_step hj ht) h.inlet (m := 0)
    (by price only [h.wide.buf]) ?_ ?_
  · intro y _ hi
    exact not_ne_iff.mp fun a => hi.not_ge (h.active a).1
  · intro x hx
    cases j with
    | zero => rw [left, h.data_zero, map_zero]
    | succ i =>
      rw [left, h.data_next]
      exact h.kept_support i x (hx.trans (by price only [h.pos]))

/-- At the seam: strict separation. -/
theorem p_support (hj : j ≤ r.N) :
    Supported r.S (r.τ j) (K ^ (-3:ℝ)) (r.p j) := by
  let a := r.τ j - 1/K
  have ha : a ∈ Icc (r.left j) (r.τ j + 1/K) := by
    unfold a; constructor <;> price only [h.pos, (h.gap hj).1]
  have dt : r.τ j - a = 1/K := by unfold a; price only
  have s : Step K univ a (r.τ j) :=
    ⟨by constructor <;> price only [dt, h.pos], subset_univ _⟩
  intro x hx
  change r.S.inlet (X.cons (r.τ j) x) < K ^ (-3:ℝ) at hx
  refine h.stage.gain h.wide s h.inlet dt.ge ?_ (h.wave_support hj ha)
    x (by price only [hx, h.wide.three, h.pos])
  intro y hy
  exact not_ne_iff.mp fun a => (h.active a).2.2.not_ge hy.1

omit h in
private theorem value {y : X 4} {v : Fld ι} {m : ℝ}
    (hs : Supported r.S (y 0) m (data (y 0) v))
    (hy : r.S.inlet y < m) : v y = 0 := by
  have hi : r.S.inlet (X.cons (y 0) y.tail) < m := by simpa
  have : v (X.cons (y 0) y.tail) = 0 := congrArg Prod.fst (hs _ hi)
  rwa [X.cons_tail] at this

private theorem full_support (hj : j ≤ r.N)
    (ht : t ∈ Icc (r.τ j) (r.τ j + 1/K)) :
    Supported r.S t (K ^ (-6:ℝ)) (data t (r.full j)) := by
  obtain ⟨vd, ve⟩ := carry_spec h.stage.wave (r.τ j) (r.d j + r.discard j)
  unfold full
  refine h.stage.stay h.wide (h.transition_step ht) h.inlet
    (by price only [h.pos, h.sixth]) (fun y _ _ => congrFun ve y) ?_
  rw [vd]
  have hd := (h.repair _ _ (h.p_support hj)).1
  intro x hx
  rw [discard, map_add, map_sub, h.kept_support j x hx, d, hd x hx,
    q, h.support _ _ x hx, sub_zero, add_zero]

/-- Key local identity: on transition after seam, near the domain,
the difference of fields equals the wave `full`. Apply finite speed
(`retreat`: crude domain loss even if outlet has no outflow). -/
private theorem replace (hj : j ≤ r.N) {y : X 4}
    (hy : y 0 ∈ Icc (r.τ j) (r.τ j + 1/K))
    (ho : r.S.outlet y < -margin K/2) :
    (r.wave j - r.wave (j+1)) y = r.full j y := by
  let v := r.wave j - r.wave (j+1) - r.full j
  suffices hz : atPt y.tail (data (y 0) v) = 0 by
    have e : v (X.cons (y 0) y.tail) = 0 := congrArg Prod.fst hz
    rw [X.cons_tail] at e
    exact sub_eq_zero.mp e
  obtain ⟨vd, ve⟩ := carry_spec h.stage.wave (r.τ j) (r.d j + r.discard j)
  refine h.stage.retreat h.wide (h.transition_step hy) h.outlet (m := 0) ?_ ?_ _ ?_
  · intro z hz _
    unfold v
    rw [op_sub, op_sub, full, ve, sub_zero, Pi.sub_apply, h.op_wave (j+1), ite_eq_right (by omega), sub_zero]
    exact not_ne_iff.mp fun a => (h.active a).2.2.not_ge (by price only [hz.1, h.pos])
  · have d0 : data (r.τ j) v = r.p j - r.q j - r.d j := by
      unfold v p
      rw [map_sub, map_sub, h.data_next, full, vd, discard]
      abel
    rw [d0]
    exact fun x hx => (h.repair _ _ (h.p_support hj)).2 x
      (hx.trans (by price only [h.pos]))
  rw [X.cons_tail]
  price only [ho, h.wide.buf]

private lemma comm_at (P : Medium ι) (v : Fld ι) (j : ℕ) (y : X 4)
    (hy : y 0 ∉ Ioo (r.left j) (r.left j + 1/K)) :
    comm P (r.switch j) v y = 0 := by
  rcases not_and_or.mp hy with l | g
  · exact comm_off _ (rise_left h.pos (not_lt.mp l))
  · exact comm_off _ (rise_right h.pos (not_lt.mp g))

private lemma comm_null {v : Fld ι} {y : X 4}
    (hv : ∀ᶠ z in 𝓝 y, z 0 ∈ Icc (r.left j) (r.left j + 1/K) → v z = 0) :
    comm r.P (r.switch j) v y = 0 := by
  by_cases hy : y 0 ∈ Ioo (r.left j) (r.left j + 1/K)
  · have e : v.val =ᶠ[𝓝 y] (0 : Fld ι).val := by
      filter_upwards [hv, (continuous_apply 0).continuousAt.eventually
        (isOpen_Ioo.mem_nhds hy)] with z hz ht
      exact hz (Ioo_subset_Icc_self ht)
    rw [comm_congr _ (EventuallyEq.refl ..) e, map_zero]; rfl
  exact h.comm_at _ _ _ _ hy

/-- Thus we may use the commutator on `full` instead. -/
private lemma charge (hj : j ≤ r.N) {y : X 4}
    (hy : r.S.outlet y ≤ -margin K) :
    comm r.P (r.switch (j+1)) (r.wave j - r.wave (j+1)) y =
    comm r.P (r.switch (j+1)) (r.full j) y := by
  apply sub_eq_zero.mp
  rw [← SM.sub_apply, ← map_sub]
  apply h.comm_null
  have ho : r.S.outlet y < -margin K/2 := by price only [h.wide.buf, hy]
  filter_upwards [r.S.outlet.smooth.continuous.continuousAt.eventually
    (gt_mem_nhds ho)] with z ho hz
  rw [SM.sub_apply, h.replace hj hz ho, sub_self]

private lemma fullComm_vanish (hj : j ≤ r.N) (y : X 4)
    (hy : r.S.inlet y < K ^ (-6:ℝ)) : comm r.P (r.switch (j+1)) (r.full j) y = 0 := by
  apply h.comm_null
  filter_upwards [r.S.inlet.smooth.continuous.continuousAt.eventually
    (gt_mem_nhds hy)] with z hi hz
  exact value (h.full_support hj hz) hi

theorem vanish (j : ℕ) (y : X 4)
    (hy : r.S.inlet y < K ^ (-10:ℝ)) : r.band j y = 0 ∧ r.error j y = 0 := by
  simp [band, error, h.gateGood.1 y hy]

theorem balance (hj : j ≤ r.N) (y : X 4) :
    r.band j y + r.error j y = -comm r.P (r.switch (j+1)) (r.full j) y := by
  rw [← SM.add_apply, band, error, ← map_add, add_sub_cancel, mult_apply, SM.neg_apply, neg_smul]
  rcases lt_or_ge (r.S.inlet y) (K ^ (-6:ℝ)) with hy | hy
  · rw [h.fullComm_vanish hj y hy, smul_zero]
  · rw [h.gateGood.2 y hy, one_smul]

private theorem source (j : ℕ) (y : X 4) :
    mult (r.window j) (applyOp r.P (r.wave j)) y =
      if j = 0 then r.f y else 0 := by
  rw [mult_apply, applyOp_apply, ← h.op_wave]
  by_cases a : op r.P (r.wave j) y = 0
  · rw [a, smul_zero]
  obtain ⟨_, l, t⟩ := h.active a
  have hi : y 0 ≤ r.left (j+1) := show y 0 ≤ r.τ j by price only [t, h.pos]
  rw [window, SM.sub_apply, switch, switch, (rise_right h.pos l.le).self_of_nhds,
    (rise_left h.pos hi).self_of_nhds, sub_zero, one_smul]

theorem chunk_off (hj : j ≤ r.N) (y : X 4)
    (hy : y 0 ∉ Icc (r.left j) (r.τ j + 1/K)) :
    r.chunk j y = 0 := by
  by_contra a
  exact hy (Ioo_subset_Icc_self (cut_nonzero h.pos (h.seam_time hj).1 a).1)

theorem residual_off (j : ℕ) (y : X 4)
    (hy : y 0 ∉ Icc (r.τ j) (r.τ j + 1/K)) :
    r.band j y = 0 ∧ r.error j y = 0 := by
  have hy' : y 0 ∉ Ioo (r.left (j+1)) (r.left (j+1) + 1/K) :=
    fun h => hy ⟨h.1.le, h.2.le⟩
  simp only [band, error, mult_apply, SM.sub_apply,
    h.comm_at _ _ _ _ hy', sub_self, smul_zero, and_self]

theorem reply {T : Set ℝ} (hs : Icc r.start r.stop ⊆ T) :
    Reply K r.S r.P T r.f r.u r.g r.e := by
  -- In applying Reply.sum to chunks, adjust their source terms by a
  -- telescoping commutator difference to account for switches.
  let link j := comm r.P (r.switch j) (r.wave j)
  let raw j := mult (r.window j) (applyOp r.P (r.wave j))
  have first : link 0 = 0 := SM.ext fun _ => h.comm_null (Eventually.of_forall h.quiet_start)
  have last : link (r.N+1) = 0 := by
    unfold link; rw [wave_next, kept, ite_eq_left rfl, map_zero, map_zero]
  have sum : ∑ j ∈ Finset.range (r.N+1), (raw j - (link (j+1) - link j)) = r.f := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, first, last, sub_zero, sub_zero]
    apply SM.ext; intro y; simp [SM.sum_apply, raw, h.source]
  rw [← sum]
  refine Reply.sum _ fun j hj => ?_
  have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have times : Icc (r.left j) (r.τ j + 1/K) ⊆ T := by
    obtain ⟨lo, hi⟩ := h.seam_mem hj
    exact (Icc_subset_Icc (by price only [lo, (h.gap hj).2])
      (add_le_add_left hi _)).trans hs
  constructor
  · intro y hy
    by_cases ht : y 0 ∈ Icc (r.left j) (r.τ j + 1/K)
    · have hi := hy.resolve_right (not_not.mpr (times ht))
      rw [chunk, mult_apply, value (h.wave_support hj ht) hi, smul_zero]
    exact h.chunk_off hj y ht
  · rintro y (hi | ht)
    · exact h.vanish j y hi
    · exact h.residual_off j y fun hz =>
        ht (times ⟨(h.seam_time hj).1.trans hz.1, hz.2⟩)
  intro y hy
  rw [← applyOp_apply, chunk, ← sub_add_cancel (applyOp _ _) (raw j)]
  unfold raw link
  rw [← comm_eq, add_assoc _ (r.band j y), h.balance hj, ← h.charge hj hy]
  simp only [window, map_sub, LinearMap.sub_apply, SM.add_apply, SM.sub_apply]
  abel

end Law
end Packet

/-- Wrap a compact reply for one-period forcing to a periodic reply. -/
theorem Reply.periodize {S : Setup ι} {P : Medium ι}
    {T : ℝ} {M : ℕ} {f u g e : Fld ι}
    (h : Reply K S P (Icc (-1) M) (mult (riseTime K 0 - riseTime K T) f) u g e)
    (hT : 1 ≤ T) (hK : 1 ≤ K)
    (pi : Periodic T S.inlet) (po : Periodic T S.outlet)
    (pp : Periodic T P) (pf : Periodic T f) :
    ∃ u' g' e', Wrapped T M u u' ∧ Wrapped T M g g' ∧ Wrapped T M e e' ∧
      (Periodic T u' ∧ Starts S u') ∧
      (Periodic T g' ∧ Starts S g') ∧
      (Periodic T e' ∧ Starts S e') ∧
      (∀ y, S.outlet y ≤ -margin K → op P u' y = f y + g' y + e' y) ∧
      (∀ y, S.inlet y < K ^ (-10:ℝ) → g' y = 0) := by
  obtain ⟨u', wu⟩ := wrap hT (fun y hy => h.support y (.inr hy))
  obtain ⟨g', wg⟩ := wrap hT (fun y hy => (h.collar y (.inr hy)).1)
  obtain ⟨e', we⟩ := wrap hT (fun y hy => (h.collar y (.inr hy)).2)
  have collar := wg.vanish pi fun y hy => (h.collar y (.inl hy)).1
  have pos : 0 < K ^ (-10:ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hK) _
  refine ⟨u', g', e', wu, wg, we,
    ⟨wu.periodic, wu.vanish pi fun y hy => h.support y (.inl hy)⟩,
    ⟨wg.periodic, fun y hy => collar y (hy.trans pos)⟩,
    ⟨we.periodic, we.vanish pi fun y hy => (h.collar y (.inl (hy.trans pos))).2⟩, ?_, collar⟩
  intro y hy
  rw [wu.operator pp, ← unfold_partition hT M hK pf y, wg.eval, we.eval]
  simp only [unfoldLaps, SM.sum_apply, shift_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h.equation _ (by rw [po.lap]; exact hy)

end

/-! ## Estimates on packets -/

open Slab Slab.SM
open Set Filter
open scoped Topology

namespace Packet

variable {ι : Type} [Fintype ι]
variable {k : Scale} {n : ℕ} {l : Lane} {W A B : ℝ}

/-- Band slope for packet output residual's band component. -/
def pitch := tileCost + 10
theorem pitch_big : 10 ≤ pitch := by unfold pitch; price only [tileCost_pos]

/-- B is a convenient cost unit, large enough for losses
from the energy, band slope, codec, and send estimates respectively. -/
structure Funds (n : ℕ) (l : Lane) (B : ℝ) : Prop where
  base : 100*(n+1:ℝ) ≤ B
  pitch : Packet.pitch*(n+4:ℝ) ≤ B
  tile : tileCost*(n+1:ℝ) ≤ B
  cost : l.cost tileCost n ≤ B

/-- Requirements for reduction. A the perturbation tolerance exponent, B
our cost unit (`Funds`). Allowing for the forcing cutoffs to be used in
assembling the packets, we'll allow source bound B. Choose W long enough
that the final discard has cost ≤ -A; both this and the perturbation error
will then be small as long as A stays dominant after spending 15 units. -/
structure Kit (k : Scale) (n : ℕ) (l : Lane) (W A B : ℝ)
    (S : ℋ (Setup ι)) (P : ℋ (Medium ι)) (c : ℋ (Codec ι)) : Prop where
  level : 10 ≤ n
  mild : Mild k 0.000001 S
  inlet : Ev (Barrier k.val S.base S.inlet)
  adm : Admissible k n (n-4) A S.base univ P
  good : GoodCodec k S n tileCost c
  sb : SendBound k n l univ P tileCost W c
  rate : l.rate n < 0
  high : 10 ≤ A
  funds : Funds n l B
  window : 0 < W
  long : 2*B + l.cost tileCost n + l.rate n * W ≤ -A

variable {S : ℋ (Setup ι)} {P : ℋ (Medium ι)} {c : ℋ (Codec ι)}

theorem Kit.ready (h : Kit k n l W A B S P c) : Ready k P n :=
  h.mild.gentle.ready h.level h.adm h.high

structure Good (k : Scale) (n : ℕ) (l : Lane) (W A B : ℝ) (r : ℋ (Packet k.val ι))
    : Prop extends Kit k n l W A B r.S r.P r.c where
  law : Ev r.Law
  duration : Ev (r.τ r.N - r.τ 0 = W * Real.log k.val)
  source : ∀ t : ℋ ℝ, AB k t n B r.f

namespace Good

variable {r : ℋ (Packet k.val ι)} (h : Good k n l W A B r)
    {j : ℋ ℕ} {t : ℋ ℝ}

include h

theorem track : Track k univ W r.τ 0 r.N :=
  ⟨h.law.mono (·.grid), h.duration.mono Eq.le, Ev.all (fun _ => trivial)⟩

theorem span (hj : Ev (j ≤ r.N))
    (ht : Ev (t ∈ Icc (r.left j) (r.τ j + 1/k.val))) :
    Span k univ (r.left j) t := by
  evt [h.law, hj, ht] with law hj ht
  exact ⟨ht.1, (law.piece_step hj ht).dur.2, subset_univ _⟩

theorem seam_time (hj : Ev (j ≤ r.N)) :
    Ev (r.τ j ∈ Icc (r.left j) (r.τ j + 1/k.val)) := by
  evt [h.law, hj] with law hj
  exact law.seam_time hj

theorem first
    (ht : Ev (t ∈ Icc (r.left 0) (r.τ 0 + 1/k.val))) :
    UB k t n (2*B) (r.wave 0) :=
  (h.ready.solve_step (h.span (Ev.all (Nat.zero_le _)) ht)
    PowerBall.Bd.zero (fun t _ => h.source t)).mono
    (by price only [h.funds.base])

theorem init : YB k n (2*B) (r.p 0) :=
  (h.first (h.seam_time (Ev.all (Nat.zero_le _)))).spatial

theorem q_bound (hj : Ev (j ≤ r.N)) :
    YB k n (3*B) (r.q j) :=
  ((h.sb.slow (h.track.prefix hj) h.rate h.init).mono
    (by price only [h.funds.cost])).congr (hj.mono fun hj => (r.q_send hj).symm)

theorem discard_small (j : ℋ ℕ) : YB k n (-A) (r.discard j) := by
  by_cases last : Ev (j = r.N)
  · refine ((h.sb.full h.track h.duration h.init).mono h.long).congr ?_
    evt [last]
    rw [discard, last, kept, ite_eq_left rfl, sub_zero, r.q_send le_rfl]
  refine PowerBall.Bd.zero.congr ?_
  evt [Ev.not_iff.mpr last] with he
  rw [discard, kept, ite_eq_right he, sub_self]

theorem next (hj : Ev (j < r.N))
    (ht : Ev (t ∈ Icc (r.left (j+1)) (r.τ (j+1) + 1/k.val))) :
    UB k t n (4*B) (r.wave (j+1)) := by
  have qj : YB k n (3*B) (r.kept j) :=
    (h.q_bound (hj.mono Nat.le_of_lt)).congr (hj.mono fun hj => by rw [kept, ite_eq_right hj.ne])
  exact (h.ready.carry_step (h.span hj ht) qj).mono (by price only [h.funds.base])

theorem wave_bound (hj : Ev (j ≤ r.N))
    (ht : Ev (t ∈ Icc (r.left j) (r.τ j + 1/k.val))) :
    UB k t n (4*B) (r.wave j) := by
  rcases seam_cases hj with z | ⟨i, hi, e⟩
  · refine ((h.first (t := t) ?_).mono (by price only [h.funds.base])).congr
      (z.mono fun e => by rw [e])
    evt [z, ht]; rwa [← z]
  refine (h.next hi ?_).congr (e.mono fun h => by rw [h])
  evt [e, ht]; rwa [e]

theorem p_bound (hj : Ev (j ≤ r.N)) :
    YB k n (4*B) (r.p j) :=
  (h.wave_bound hj (h.seam_time hj)).spatial

theorem p_support (hj : Ev (j ≤ r.N)) :
    Ev (Supported r.S (r.τ j) (k.val ^ (-3:ℝ)) (r.p j)) := by
  evt [h.law, hj] with law hj; exact law.p_support hj

theorem d_bound (hj : Ev (j ≤ r.N)) :
    YB k n (5*B) (r.d j) :=
  (h.good.discrepancy (h.p_support hj) (h.p_bound hj).modt
    ((h.p_bound hj).lower (by price only [h.level]))).mono
    (by price only [h.funds.tile])

/-- Tail above tileCost negligible, plus the terminal discard small. -/
theorem d_small (hj : Ev (j ≤ r.N)) :
    YB k n (-A) (r.d j + r.discard j - low (k.val ^ tileCost) (r.d j)) := by
  have tail : YB k n (-A) (r.d j - low (k.val ^ tileCost) (r.d j)) :=
    h.good.discrepancy_tail (h.p_support hj) (h.p_bound hj).modt (-A)
  exact (tail.add (h.discard_small j)).congr (Ev.all (by intro; abel))

theorem lo_bound (hj : Ev (j ≤ r.N))
    (hst : Span k univ (r.τ j) t) :
    Strip k t pitch (7*B) (r.lo j) := by
  have hz : 1 ≤ pitch - 1 := by price only [pitch_big]
  refine (h.mild.gentle.carry_strip hst hz
    (((h.d_bound hj).low_band tileCost).mono (by unfold pitch; price only) le_rfl)).grow
      (by price only) ?_
  price only [pitch_big, h.funds.pitch]

theorem lo_high (hj : Ev (j ≤ r.N))
    (hst : Span k univ (r.τ j) t) :
    JB k t (n+1) (8*B) (r.lo j) :=
  (h.lo_bound hj hst _).mono (by price only [pitch_big, h.funds.pitch])

/-- On transition, the two waves are very close by short-time
perturbation theory. Reference wave has extra derivatives. -/
theorem full_diff (hj : Ev (j ≤ r.N))
    (hst : Span k univ (r.τ j) t) :
    UB k t n (-A + 9*B) (r.full j - r.lo j) :=
  (h.ready.vs_ref hst h.adm h.mild.hyper.wave
    ((h.d_small hj).mono (show -A ≤ -A + 8*B by price only [h.funds.base]))
    (fun _ hr => h.lo_high hj (hst.init hr))).mono (by price only [h.funds.base])

omit h in
theorem switch_strip (k : Scale) (a t : ℋ ℝ) :
    Strip k t 1 0 (riseTime k.val a) :=
  rise_strip k ((k.pow_mag 1).bd.congr (Ev.all (Real.rpow_one ..))) a

omit h in
private lemma outside {a b t : ℝ} {u : Fld ι} (ht : t ∉ Icc a b)
    (hz : ∀ y, y 0 ∉ Icc a b → u y = 0) :
    Around t 0 u := by
  intro z
  filter_upwards [((isClosed_Icc.isOpen_compl).preimage (continuous_apply _)).mem_nhds
    (show X.cons t z ∈ (fun y : X 4 => y 0) ⁻¹' (Icc a b)ᶜ from ht)] with y hy
  exact (hz y hy).symm

theorem switch_jet (j : ℋ ℕ) (t : ℋ ℝ) :
    JB k t (n+1) B (r.switch j) :=
  (switch_strip k _ _ _).mono (by price only [h.funds.base])

theorem chunk_bound (hj : Ev (j ≤ r.N)) (t : ℋ ℝ) :
    UB k t n (5*B) (r.chunk j) := by
  by_cases ht : Ev (t ∈ Icc (r.left j) (r.τ j + 1/k.val))
  · have hw : JB k t n B (r.window j) :=
      ((h.switch_jet j t).sub (h.switch_jet (j+1) t)).lower (by omega)
    have := h.level
    exact ((hw.toUB (by omega)).mult (h.wave_bound hj ht) (by omega)).mono (by price only)
  refine UB.zero.germ ?_
  evt [Ev.not_iff.mpr ht, h.law, hj] with ht law hj
  exact outside ht (law.chunk_off hj)

theorem band_bound (hj : Ev (j ≤ r.N))
    (hst : Span k univ (r.τ j) t) :
    Strip k t pitch (9*B) (r.band j) := by
  have hx : 0 ≤ pitch := by price only [pitch_big]
  have hp : Strip k t pitch 1 r.S.base :=
    (h.mild.quiet.strip (by price only)).grow (by price only [pitch_big]) (by price only)
  have hc : Strip k t pitch 0 (r.switch (j+1)) :=
    (switch_strip k _ _).grow (by price only [pitch_big]) le_rfl
  have hg : Strip k t pitch 0 (gate k.val r.S.inlet) :=
    (gate_strip h.mild.inlet).grow (by price only [pitch_big]) le_rfl
  exact (hg.neg.mult (hp.comm_bd hc (h.lo_bound hj hst) hx (by price only)) hx).mono
    (by price only [pitch_big, h.funds.pitch])

/-- The commutator errors come from the change of wave and
change of operator. -/
theorem error_bound (hj : Ev (j ≤ r.N))
    (hst : Span k univ (r.τ j) t) :
    AB k t n (-A + 12*B) (r.error j) := by
  have hn := h.level
  have hc := h.switch_jet (j+1) t
  have move := ab_comm (by omega) (by price only [hn]) (h.ready.coeff t) hc (h.full_diff hj hst)
  have op_change := ab_comm_change (by omega) (h.adm.coeff t) hc (h.lo_high hj hst)
  have diff : AB k t n (-A + 11*B)
      (comm r.P (r.switch (j+1)) (r.full j) - comm r.S.base (r.switch (j+1)) (r.lo j)) := by
    simp only [map_sub] at move
    exact ((move.mono (by price only [h.funds.base])).add
      (op_change.mono (by price only [h.funds.base]))).congr (Ev.all (sub_add_sub_cancel ..))
  have gate : AB k t n B (gate k.val r.S.inlet) :=
    (gate_strip h.mild.inlet _).toAB.mono (by price only [h.funds.base])
  exact (gate.neg.mult diff (by omega)).mono (by price only)

theorem residual_bound (hj : Ev (j ≤ r.N)) (t : ℋ ℝ) :
    Strip k t pitch (9*B) (r.band j) ∧ AB k t n (-A + 12*B) (r.error j) := by
  by_cases ht : Ev (t ∈ Icc (r.τ j) (r.τ j + 1/k.val))
  · have hs : Span k univ (r.τ j) t := by
      evt [ht, h.law] with ht law
      exact ⟨ht.1, (law.transition_step ht).dur.2, subset_univ _⟩
    exact ⟨h.band_bound hj hs, h.error_bound hj hs⟩
  refine ⟨Strip.zero.germ ?_, AB.zero.germ ?_⟩
  · evt [Ev.not_iff.mpr ht, h.law] with ht law
    exact outside ht fun y hy => (law.residual_off j y hy).1
  · evt [Ev.not_iff.mpr ht, h.law] with ht law
    exact outside ht fun y hy => (law.residual_off j y hy).2

theorem bounds (t : ℋ ℝ) :
    UB k t n (13*B) r.u ∧
    Strip k t pitch (13*B) r.g ∧
    AB k t n (-A + 13*B) r.e := by
  have card : k.Bd 3 ((Finset.range (r.N+1)).card : ℋ ℝ) := by
    simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
    exact h.track.size.add ((k.const_bd 1).mono (by price only))
  have leN (j : ℋ ℕ) (hj : Ev (j ∈ Finset.range (r.N+1))) : Ev (j ≤ r.N) :=
    hj.mono fun hj => Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact ⟨(UB.hsum card (fun j hj => h.chunk_bound (leN j hj) t)).mono
      (by price only [h.funds.base]),
    (Strip.hsum card (fun j hj => (h.residual_bound (leN j hj) t).1)).mono
      (by price only [h.funds.base]),
    (AB.hsum card (fun j hj => (h.residual_bound (leN j hj) t).2)).mono
      (by price only [h.funds.base])⟩

end Good

/-! ## Assembly from short source patches -/

/-- Packet from a forcing patch, localized by switches near `a`, `b`,
with translated seam schedule. -/
def fromPatch (K : ℝ) (S : Setup ι) (P : Medium ι) (c : Codec ι)
    (f : Fld ι) (τ : ℕ → ℝ) (N : ℕ) (a b : ℝ) : Packet K ι where
  S := S
  P := P
  c := c
  f := mult (riseTime K a - riseTime K b) f
  start := a - 1/K
  τ j := a + 4/K + τ j
  N := N

theorem Kit.packet (h : Kit k n l W A B S P c)
    {f : ℋ (Fld ι)} (hs : Ev (Starts S f)) (hf : SourceBd k n 0 f)
    {τ : ℋ (ℕ → ℝ)} {N : ℋ ℕ}
    (grid : Ev (Grid k.val τ 0 N))
    (left : Ev (τ 0 = 0)) (right : Ev (τ N = W * Real.log k.val))
    {a b : ℋ ℝ} (hab : Ev (b-a ∈ Icc (1/k.val) (2/k.val))) :
    Good k n l W A B (fromPatch k.val S P c f τ N a b) := by
  refine ⟨h, ?_, ?_, ?_⟩
  · have he : Ev (Exit k.val P univ S.inlet) :=
      to_exit (h.adm.mono le_rfl h.high) (Ev.all le_rfl) h.mild.calm
        h.ready.budget.toCalm (h.mild.inlet.soft (by price only)) h.inlet
    have ho := h.ready.budget.toCalm.slow (h.mild.outlet.soft (by price only))
    evt [wide k, h.ready.budget.toCalm.stage, he, ho, gate_good k S.inlet,
      h.good.support, h.good.repair, grid, left, hs, hab]
      with w stage he ho gate supp repair grid left hs hab
    refine ⟨w, ?_, stage, he, ho, gate, supp, repair, ?_, ?_, ?_⟩
    · unfold margin; exact Real.rpow_le_rpow_of_exponent_le w.big.le (by price only)
    · refine ⟨grid.order, fun i l r => ?_⟩
      simpa [fromPatch] using grid.step i l r
    · simp only [fromPatch]
      price only [left]
    · simp only [fromPatch]
      intro y hy
      obtain ⟨⟨lo, hi⟩, ne⟩ := cut_nonzero k.pos (by price only [hab.1, k.pos]) hy
      exact ⟨le_of_not_gt (fun h => ne (hs y h)), by price only [lo],
        by price only [hi, left, hab.2]⟩
  · evt [left, right]; simp [fromPatch, left, right]
  intro t
  have cut := (Good.switch_strip k a t).sub (Good.switch_strip k b t)
  exact ((cut _).toAB.mult (AB.all.mp hf t) (by price only [h.level])).mono
    (by price only [h.funds.base])

private def horizon (K : ℝ) : ℕ := ⌈10*K^2⌉₊

private theorem horizon_bound (k : Scale) :
    k.Bd 3 ((Finset.range (horizon k.val + 8)).card : ℋ ℝ) := by
  simp only [Finset.card_range, Nat.cast_add, Nat.cast_ofNat, horizon]
  refine .of_le ?_
  evt [k.large 100] with hk
  rw [Real.rpow_ofNat]
  price only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*k.val^2), hk]

variable {T : ℋ ℝ} {f : ℋ (Fld ι)}

private theorem Kit.cover (h : Kit k n l W A B S P c)
    (hT : Ev (T ∈ Icc 1 k.val))
    (hs : Ev (Starts S f)) (hf : SourceBd k n 0 f) :
    ∃ u g e : ℋ (Fld ι),
      Ev (Reply k.val S P (Icc (-1) (horizon k.val))
        (mult (riseTime k.val 0 - riseTime k.val T) f) u g e) ∧
      ∀ t : ℋ ℝ,
        UB k t n (14*B) u ∧ Strip k t pitch (14*B) g ∧ AB k t n (-A + 14*B) e := by
  -- First choose the common seam schedule, then the source partition.
  obtain ⟨τ, N, left, right, tr⟩ := track_exists (k := k) (T := univ) (W := W)
    0 (W * Real.log k.val)
    ((log_window k h.window).mono fun hw => by rw [sub_zero]; exact ⟨hw, le_rfl⟩)
    (Ev.all fun _ => trivial)
  have sched := hT.mono fun ht =>
    grid_exists k.val k.pos 0 T (by price only [ht.1, k.one_lt])
  simp only [Ev.exists_iff, Ev.and_iff] at sched
  obtain ⟨σ, J, s0, sT, sched⟩ := sched
  let r : ℋ (ℕ → Packet k.val ι) := fun i =>
    fromPatch k.val S P c f τ N (σ i) (σ (i+1))
  have good (i : ℋ ℕ) (hi : Ev (i ∈ Finset.range J)) :
      Good k n l W A B (r i) :=
    h.packet hs hf tr.grid left right (by
      evt [sched, hi]; exact sched.step i (Nat.zero_le _) (Finset.mem_range.mp hi))
  have law : Ev (∀ i ∈ Finset.range J, (r i).Law) :=
    Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => (good i hi).law
  refine ⟨∑ i ∈ Finset.range J, (r i).u,
    ∑ i ∈ Finset.range J, (r i).g,
    ∑ i ∈ Finset.range J, (r i).e,
    ?_, ?_⟩
  · evt [law, s0, sT, sched, hT, right, window_le k W] with law s0 sT sch hT right hw
    have src : ∑ i ∈ Finset.range J, (r i).f =
        mult (riseTime k.val 0 - riseTime k.val T) f := by
      simp only [r, fromPatch, map_sub, LinearMap.sub_apply]
      rw [Finset.sum_range_sub' (fun i => mult (riseTime k.val (σ i)) f), s0, sT]
    rw [← src]
    refine Reply.sum _ fun i hi => (law i hi).reply (Icc_subset_Icc ?_ ?_)
    · have hlo := sch.mono k.pos le_rfl (Nat.zero_le i) (Finset.mem_range.mp hi).le
      change -1 ≤ σ i - 1/k.val
      price only [hlo, s0, k.one_lt]
    · have hi' := sch.mono k.pos (Nat.zero_le i) (Finset.mem_range.mp hi).le le_rfl
      change σ i + 4/k.val + τ N + 1/k.val ≤ (horizon k.val : ℝ)
      refine le_trans ?_ (Nat.le_ceil (10*k.val^2))
      price only [hi', sT, hT.2, right, hw, k.one_lt]
  intro t
  have card : k.Bd 3 ((Finset.range J).card : ℋ ℝ) := by
    simp only [Finset.card_range]
    refine grid_size sched ?_
    evt [s0, sT, hT]
    price only [s0, sT, hT.2, k.one_lt]
  exact ⟨(UB.hsum (f := fun i => (r i).u) card (fun i hi => ((good i hi).bounds t).1)).mono
      (by price only [h.funds.base]),
    (Strip.hsum (f := fun i => (r i).g) card (fun i hi => ((good i hi).bounds t).2.1)).mono
      (by price only [h.funds.base]),
    (AB.hsum (f := fun i => (r i).e) card (fun i hi => ((good i hi).bounds t).2.2)).mono
      (by price only [h.funds.base])⟩

private theorem fromKit {L : ℝ} (ha : L + 15*B ≤ A)
    (kit : ∀ P' : ℋ (Medium ι), Admissible k n (n-4) A S.base univ P' →
      Kit k n l W A B S P' c) :
    Reduce ℂ k S n (15*B) L A := by
  intro T ht P pp ad f pf hf
  have h := kit P ad
  obtain ⟨u, g, e, rep, bounds⟩ := h.cover (ht.mono And.left) (pf.mono And.right) hf
  have wr := (((rep.and ht).and pp).and pf).mono fun ⟨⟨⟨r, t⟩, p⟩, f⟩ =>
    r.periodize t.1.1 k.one_lt.le t.2.2.1 t.2.2.2 p f.1
  simp only [Ev.exists_iff, Ev.and_iff] at wr
  obtain ⟨u', g', e', wu, wg, we, pu, pg, pe, eqn, collar⟩ := wr
  refine ⟨u', g', e', Ev.and_iff.mpr pu, Ev.and_iff.mpr pg, Ev.and_iff.mpr pe,
    eqn, collar, UB.all.mpr ?_, ?_, AB.all.mpr ?_⟩
  · intro t
    exact (UB.wrap wu (horizon_bound k) (fun s => (bounds s).1)).mono
      (by price only [h.funds.base])
  · refine (band_all (by price only [h.funds.base])).mpr fun t => ?_
    exact (Strip.wrap wg (horizon_bound k) (fun s => (bounds s).2.1)).grow
      (by price only [h.funds.pitch, pitch_big])
      (by price only [h.funds.base])
  · intro t
    exact (AB.wrap we (horizon_bound k) (fun s => (bounds s).2.2)).mono
      (by price only [ha, h.funds.base])

def unit (n : ℕ) (l : Lane) :=
  100*(n+1:ℝ) + pitch*(n+4:ℝ) + l.cost tileCost n

theorem funded (n l) : Funds n l (unit n l) := by
  constructor <;> unfold unit Lane.cost <;>
    price only [pitch_big, tileCost_pos, l.nonneg]

def overhead (n : ℕ) (l : Lane) := 15 * unit n l

theorem overhead_ge : 1 ≤ overhead n l := by
  unfold overhead; price only [(funded n l).base]

def precision (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (l : Lane) (L : ℝ) :=
  max (L + overhead n l) (tileA ι n l)

theorem reduction [DecidableEq ι] {L : ℝ} {flag : Bool}
    (mild : Mild k smallSlope S)
    (inlet : Ev (Barrier k.val S.base S.inlet))
    (rays : Rays k S l flag)
    (hn : depth + 4 ≤ n)
    (rate : l.rate n < 0) (hL : 0 < L) :
    Reduce ℂ k S n (overhead n l) L (precision ι n l L) := by
  unfold depth at hn
  obtain ⟨c, good, get, _⟩ := tiles (by omega : 2 ≤ n) (mild.mono (min_le_left ..)) rays
  obtain ⟨W, hw, long⟩ := long_enough rate (2 * unit n l + l.cost tileCost n) (-precision ι n l L)
  exact fromKit (le_max_left ..) fun _ ad =>
    ⟨by omega, mild.core, inlet, ad, good,
      get _ _ (ad.mono (by omega) (le_max_right ..)) W hw, rate,
      by unfold precision overhead; price only [hL, (funded n l).base],
      funded n l, hw, long⟩

end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
