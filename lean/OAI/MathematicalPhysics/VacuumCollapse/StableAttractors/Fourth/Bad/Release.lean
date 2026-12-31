module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.ReleaseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Rails -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeatherAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Sweep.SweepAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Weather -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI

-- internal

/-!
# Release along a macro ruling

EBad.5; also used in EXBand.

We solve through a ruling arc [s,e] by marching through pieces
(each needing at most one corridor). We produce a smooth field
solving at target points in the same-time halo, i.e. points p

* with cylinder time in [s,e],
* power-close to the corresponding ruling point,
* and meeting a given target condition.

As we accumulate the solution, these equalities are maintained on
the already-processed portion. For each new piece (unless skipped) we make a correction
by applying one corridor solve to the **residual**, with localisation.
The solution retains the support constraint and has Band control
(both it and its image under the operator), with polynomial losses.
Per-step overhead can be controlled even many steps in, because
the slope increase doesn't depend on the slope itself.

* `march` is about stepping along an arc, using loft availability theorems.
* `Task` sets up the data. `Mark` is the invariant.
* The key step is `Task.step`. Iterate it (via `march`) in `half`,
  and cover the two parts of the route in `finish`.
* This leads to `release`. See `ReleaseDefs` for its spec.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

set_option autoImplicit false

noncomputable section

open scoped Price Tactic.Generic

-- begin internal

open Set Rough
open Ep (K H)

/-! ### Marching along ruling arcs with good lofts

Use `Opt.Sweep.Access`: in compact range (includes the X case)
we have subdivision into single-loft pieces (a Chain). On an
interior tail arc (infinitely far before the bend time i.t), one
piece suffices. Saturate to handle an arc running from one
regime to the other. We do not do any PDE at this stage. -/

section
open scoped Sat.Tactic
variable [Epoch]

variable {R : Region} {l : ℋ Ruling} {s e a b δ : ℋ ℝ} {T : ℋ (X 4 → ℝ)}

omit [Epoch] in
lemma tube_sub {l : Ruling} {s e a b δ r : ℝ}
    (sub : Icc a b ⊆ Icc s e) (le : r ≤ δ) : tube l a b r ⊆ tube l s e δ :=
  fun _ ⟨t, ht, d⟩ => ⟨t, sub ht, d.trans le⟩

lemma Dial.sub (h : Dial R l s e δ T) (sub : Ev (Icc a b ⊆ Icc s e)) :
    Dial R l a b δ T := by
  rcases h with h | ⟨ne, h⟩
  · exact .inl h
  have tube : Ev (tube l a b δ ⊆ tube l s e δ) := sub.mono fun i => tube_sub i le_rfl
  refine .inr ⟨ne, ?_, fun p hp => h.low p ((tube.and hp).mono fun i => i.1 i.2),
      fun p hp => h.high p ((tube.and hp).mono fun i => i.1 i.2), ?_⟩
  · evt [h.smooth, tube] with sm t
    exact fun p hp => sm p (t hp)
  obtain ⟨c, pos, f⟩ := h.forward
  refine ⟨c, pos, ?_⟩
  evt [f, sub] with f sub
  exact fun t ht => f t (sub ht)

/-- Split a safe arc into a controlled number of chart pieces, bridging
from the tail to compact range by saturation. We take the pieces one
at a time, keeping a step counter. -/
theorem march (access : Opt.Sweep.Access)
    (i : ℋ Kit.Lens) (hi : Ev i.Ok) (hl : Ev (l = i.ruling R))
    (le : Ev (s ≤ e)) (times : Ev (Icc s e ⊆ l.times))
    (room : Room δ) (safe : Ev (tube l s e δ ⊆ R.safe)) (dial : Dial R l s e δ T)
    (P : (ℋ ℝ) → ℕ → Prop)
    (congr : ∀ {a b : ℋ ℝ} {j}, Ev (a = b) → P a j → P b j)
    (step : ∀ {a b : ℋ ℝ} {j}, Ev (a ≤ b) → Ev (Icc a b ⊆ Icc s e) →
      Opt.Sweep.Single R l T a b probes budget → P a j → P b (j+1))
    {m : ℕ} (start : P s m) :
    ∃ n, m < n ∧ n ≤ m + Ep.nStar + 3 ∧ P e n := by
  -- Move through one chain.
  have chain (a : ℋ ℝ) (sa : Ev (s ≤ a)) (k : ℕ)
      (h : Opt.Sweep.Chain R l T a e probes budget) (st : P a k) :
      P e (k + (Ep.nStar+2)) := by
    obtain ⟨t, arc, chart⟩ := h
    refine congr (arc.mono fun i => i.2.2) ?_
    suffices ∀ j, j ≤ Ep.nStar+2 → P (t j) (k+j) from this _ le_rfl
    intro j hj
    induction j with
    | zero => exact congr (arc.mono fun i => i.2.1.symm) st
    | succ j ih =>
      refine step (arc.mono fun i => i.1 (Nat.le_succ j)) ?_ (chart j hj) (ih (by omega))
      evt [arc, sa] with h sa
      exact Icc_subset_Icc (sa.trans (h.2.1 ▸ h.1 (Nat.zero_le _)))
        ((h.1 hj).trans h.2.2.le)
  have piece := fun (a b : ℋ ℝ) (ab : Ev (a ≤ b)) (sub : Ev (Icc a b ⊆ Icc s e)) =>
    access R i l T a b δ probes budget hi hl ab ((sub.and times).mono fun i => i.1.trans i.2)
      room ((sub.and safe).mono fun i => (tube_sub i.1 le_rfl).trans i.2) (dial.sub sub)
  have id : Ev (Icc s e ⊆ Icc s e) := Ev.all fun h => h
  -- If wholly in one regime, proceed directly.
  by_cases compact : R = .interior → ∃ c : ℝ, Ev (i.t - c ≤ s)
  · exact ⟨m + (Ep.nStar+2), by omega, by omega,
      chain _ (Ev.all le_rfl) _ ((piece s e le id).2 compact) start⟩
  push Not at compact
  obtain ⟨eq, far⟩ := compact
  by_cases tail : ∀ c : ℝ, Ev (e < i.t - c)
  · exact ⟨m+1, by omega, by omega, step le id ((piece s e le id).1 eq tail) start⟩
  push Not at tail
  obtain ⟨c, hc⟩ := tail
  -- Interior, from tail to compact range. Chains can start as far before
  -- bend as we like. Saturate to start a chain already in tail.
  let Q (n : ℕ) (a : ℋ ℝ) :=
    Ev (a ∈ Icc s e ∧ a ≤ i.t - n) ∧ Opt.Sweep.Chain R l T a e probes budget
  have sat (n : ℕ) : Sat (Q n) := by
    unfold Q Opt.Sweep.Chain Opt.Sweep.Single
    sati
  have fin (n : ℕ) : ∃ a : ℋ ℝ, ∀ j ≤ n, Q j a := by
    let d := max c (n : ℝ)
    have sa := (Ev.not_iff.mpr (far d)).mono fun h => le_of_not_ge h
    have ae : Ev (i.t - d ≤ e) := by
      evt [Ev.not_iff.mpr hc] with h
      exact (sub_le_sub_left (le_max_left ..) _).trans (le_of_not_gt h)
    refine ⟨_, fun j hj => ⟨?_, (piece _ _ ae
      (sa.mono fun h => Icc_subset_Icc h le_rfl)).2 (fun _ => ⟨d, Ev.all le_rfl⟩)⟩⟩
    evt [sa, ae] with sa ae
    exact ⟨⟨sa, ae⟩, sub_le_sub_left ((Nat.cast_le.mpr hj).trans (le_max_right ..)) _⟩
  obtain ⟨a, h⟩ := Sat.compact_nat sat fin
  have sa := (h 0).1.mono fun i => i.1.1
  have sub := (h 0).1.mono fun i => Icc_subset_Icc (le_refl s) i.1.2
  -- Use one tail step up to a, then chain through.
  refine ⟨m+1 + (Ep.nStar+2), by omega, by omega, chain _ sa _ (h 0).2
    (step sa sub ((piece _ _ sa sub).1 eq ?_) start)⟩
  intro c
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact (h n).1.mono fun i => lt_of_le_of_lt i.2 (sub_lt_sub_left hn _)

end

/-! ### Setup -/

namespace Dispatch
open ER Rails

variable [Epoch]

/-- The fixed data for a release, including estimates for the actual
operator in a slightly narrower tube. -/
structure Task where
  R : Region
  i : ℋ Kit.Lens
  l : ℋ Ruling
  Z : ℋ (Set (X 4))
  target : (ℋ (X 4)) → Prop
  s : ℋ ℝ
  e : ℋ ℝ
  δ : ℋ ℝ
  k : Shape
  n : ℕ
  x : ℝ
  b : ℝ
  f : ℋ (Bad.Field k)
  access : Opt.Sweep.Access
  small : (budget : ℝ) ≤ Epoch.big 10_000
  ok : Ev i.Ok
  line : Ev (l = i.ruling R)
  lip (t u : ℋ ℝ) : Tiny (t-u) → Tiny (l.pt t - l.pt u)
  smooth : Ep.Fill.Smooth R.actual
  weather (p : ℋ (X 4)) : Ev (p ∈ tube l s e (δ/2)) → Weather R K p
  route : Route R l target Z s e δ
  hx : 0 ≤ x
  hf : Bound k Z n x b f

namespace Task
variable (t : Task)

/-- Permitted support: intersect Z with a narrower tube (where we have estimates). -/
def zone : ℋ (Set (X 4)) := t.Z ∩ tube t.l t.s t.e (t.δ/2)

/-- Maximum number of corridor steps. -/
def count := 2 * (Ep.nStar + 3)

def size := t.x + (t.n + 1 : ℝ) * Ep.a

-- Prices: linear overhead on both exponents. Budget two payments per
-- segment (first for applying the operator, then for the solve).

def inc := Ep.a * Epoch.big 600_000
def cap (m : ℕ) := t.x + (m + 1 : ℝ) * inc

def toll := Epoch.big 1_510_000 * t.size
def fee (m : ℕ) := t.b + 2 * m * t.toll

/-- Sweep invariant: after m segments, solve through cylinder time a;
initially (m=0) need only strictly before a. We keep this invariant
conditional on being within step count budget. -/
def Mark (a : ℋ ℝ) (m : ℕ) : Prop :=
  m ≤ count →
    ∃ u : ℋ (Bad.Field t.k),
      Bound t.k t.zone t.n (t.cap m) (t.fee m) u ∧
      ∀ p : ℋ (X 4), Ev (p 0 ∈ Icc t.s t.e) → Touch p (t.l.pt (p 0)) → t.target p →
        Ev (p 0 ≤ a ∧ (m = 0 → p 0 < a)) → Ev (op t.R t.k u p = t.f p)

lemma chron : Ev (Chron t.R.actual) := by
  evt [t.smooth.smooth, t.smooth.temporal] with s g
  exact chron_of s g

lemma temp : Ev (∀ p, Temp t.R.actual cyl H.val⁻¹ p) := by
  obtain ⟨C, size⟩ := t.smooth.size
  obtain ⟨B, pos, bd⟩ := temporal_norm_le 3 C
  evt [t.smooth.temporal, size, H.large B] with g size big
  intro p v hv
  have le := bd _ (g p) (size p) v hv
  change _ ≤ fderiv ℝ (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ) p v
  rw [ContinuousLinearMap.fderiv]
  exact le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ pos big) (norm_nonneg v))
    ((inv_mul_le_iff₀ pos).mpr le)

lemma congr {a b : ℋ ℝ} {m} (eq : Ev (a = b)) (h : t.Mark a m) : t.Mark b m := by
  intro le
  obtain ⟨u, bd, sol⟩ := h le
  refine ⟨u, bd, fun p hp ht ht' h => sol p hp ht ht' ?_⟩
  evt [eq, h] with eq h
  rwa [eq]

lemma start : t.Mark t.s 0 := by
  intro _
  refine ⟨0, ⟨Ev.all (fun _ _ => contDiffAt_const), Ev.all ?_, .zero⟩,
    fun p hp _ _ h => ?_⟩
  · simp
  evt [hp, h] with hp h
  exact (not_lt.mpr hp.1 (h.2 rfl)).elim

/-! ### Prices

* The slope increase from one solve is (`budget` + 10) · `cost`,
  where `budget` is the Rough budget (fixed before ladder parameters)
  and `cost` is a · big 500000 (a here the small parameter `Ep.a`).
* So we can allow increase `inc` each step, and the resulting slope
  `cap m` stays controlled through `count` steps (`cap_bound`).
* We can then estimate any single-step loss in terms of
  `size` = x + (n+1) · a; `toll` covers each charge (`payment`).
* `price_next` is to advance one step: pay `toll` to form the residual,
  then for the solution pay as per `Armed.sweep`.
* `price_end` checks our prices for any step within count against the
  final output specs (with a last payment).
-/

variable [Ladder] {m : ℕ}

lemma size_nn : 0 ≤ t.size := by unfold size; price only [t.hx]
lemma toll_nn : 0 ≤ t.toll := mul_nonneg (by price only) t.size_nn

lemma coarse_le : coarse ≤ t.cap m := by
  unfold cap inc
  price only [t.hx]

lemma cap_nn : 0 ≤ t.cap m := le_trans (by price only) t.coarse_le

omit [Ladder] in
lemma climb (hm : m ≤ count) :
    (m : ℝ) ≤ 2 * (Epoch.big 1_500_000 + 3) := by
  unfold Epoch.big
  exact_mod_cast hm

lemma cap_bound (hm : m ≤ count) :
    t.cap m ≤ t.x + Epoch.big 1_501_000 * Ep.a := by
  apply add_le_add (le_refl _)
  unfold inc
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add_left (climb hm) 1) (by price only))
  price only

-- A charge of this form on the basic exponent fits in one payment.

lemma payment (hm : m ≤ count) (q : ℝ) (hq : q ≤ Epoch.big 11_000) :
    q * (t.cap m + (t.n + 1 : ℝ) * cost) ≤ t.toll := by
  have work : t.cap m + (t.n + 1 : ℝ) * cost ≤ Epoch.big 1_505_000 * t.size := by
    unfold size
    have gap : cost ≤ Epoch.big 1_505_000 * Ep.a := by price only
    have xl : t.x ≤ Epoch.big 1_505_000 * t.x := le_mul_of_one_le_left t.hx (by price only)
    price only [t.cap_bound hm, xl, mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg t.n)]
  calc
    _ ≤ Epoch.big 11_000 * (Epoch.big 1_505_000 * t.size) :=
      mul_le_mul hq work (add_nonneg t.cap_nn (by price only)) (by price only)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by price only) t.size_nn

lemma price_next (hm : m ≤ count) :
    t.cap m + (budget + 10 : ℝ) * cost ≤ t.cap (m+1) ∧
    t.fee m + t.toll +
      (10 * (budget : ℝ) + 60) * (t.cap m + (t.n + 1 : ℝ) * cost) ≤ t.fee (m+1) := by
  constructor
  · apply le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (add_le_add_left t.small _) (by price only)))
    unfold cap inc
    price only
  · apply le_trans (add_le_add (le_refl _) (t.payment hm _ (by price only [t.small])))
    unfold fee
    price only

lemma price_end (hm : m ≤ count) :
    t.cap m ≤ t.x + rate * Ep.a ∧ t.fee m + t.toll ≤ t.b + rate * t.size := by
  constructor
  · unfold rate; price only [t.cap_bound hm]
  · rw [fee, add_assoc, ← add_one_mul, toll, ← mul_assoc]
    refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_right ?_ t.size_nn)
    unfold rate
    apply le_trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_left (climb hm) (by norm_num)) 1) (by price only))
    price only

lemma widen {u : ℋ (Bad.Field t.k)}
    (bd : Bound t.k t.zone t.n (t.cap m) (t.fee m) u) :
    Bound t.k t.zone t.n (t.cap (m+1)) (t.fee (m+1)) u :=
  bd.weaken (by unfold cap inc; price only) (by unfold fee; price only [t.toll_nn])

/-! ### Forming the residual -/

/-- Applying the operator costs one payment without raising slope:
coefficient band bounds (on support) with slope `coarse` suffice. -/
lemma charge (hm : m ≤ count) {u : ℋ (Bad.Field t.k)}
    (bd : Bound t.k t.zone t.n (t.cap m) (t.fee m) u) :
    Bound t.k t.zone t.n (t.cap m) (t.fee m + t.toll) (op t.R t.k u) := by
  have tame (p : ℋ (X 4)) (hp : Ev (p ∈ t.zone)) :=
    (t.weather p (hp.mono fun h => h.2)).wave_actual t.k
  refine Bound.of_local (U := t.zone) (Ev.all fun x => x) ?_ ?_ ?_
  · refine Ev.forall_imp.mpr fun p hp => ?_
    evt [(tame p hp).smooth, bd.smooth] with s sm
    exact s.single (sm p trivial)
  · evt [bd.supp] with h
    exact (Twin.tsupport_single ..).trans h
  · have band := (View.band_zero_of (by price only : 0 ≤ coarse)).mpr (fun p hp => (tame p hp).sym)
    apply ((bd.band.restrict View.of_sub_all).single
      ((band.trade t.n).widen t.coarse_le)).grow
    rw [max_eq_left t.cap_nn, max_eq_left (show 0 ≤ coarse by price only),
      Nat.sub_zero, max_eq_left (by price only)]
    -- (100+n) * coarse + 2 * cap fits in a payment.
    price only [t.payment hm 2 (by price only)]

lemma residual (hm : m ≤ count) {u : ℋ (Bad.Field t.k)}
    (bd : Bound t.k t.zone t.n (t.cap m) (t.fee m) u) :
    Bound t.k t.Z t.n (t.cap m) (t.fee m + t.toll) (t.f - op t.R t.k u) := by
  simp only [sub_eq_add_neg]
  refine (t.hf.weaken (by unfold cap inc; price only)
    (by unfold fee; price only [t.toll_nn])).add ?_
  have g := t.charge hm bd
  refine ⟨g.smooth.mono fun sm p hp => (sm p hp).neg, ?_, g.band.neg⟩
  evt [g.supp] with h
  rw [tsupport_neg]
  exact fun _ hp => (h hp).1

/-! ### One step -/

variable {a b : ℋ ℝ}

/-- Effect of a segment, geometrically: either skip (no targets)
or find an armed Cut that covers all target hits. -/
def Grant (a b : ℋ ℝ) : Prop :=
  (∃ p : ℋ (X 4), Hits t.l a b p ∧ t.target p) →
    ∃ c : ℋ Cut, Armed t.R J cost c ∧
      Ev (c.pts ⊆ tube t.l t.s t.e (t.δ/2)) ∧
      Ev (Stable t.R.actual c.pts t.Z) ∧
      ∀ p : ℋ (X 4), Hits t.l a b p → t.target p → Ev (p ∈ c.seed J.val)

/-- From a loft on a subsegment, use the safeguards of Policy and fit a corridor. -/
lemma grant {s e : ℋ ℝ} (sub : Ev (Icc s e ⊆ Icc t.s t.e))
    {T : ℋ (X 4 → ℝ)} {z : ℋ ℝ}
    (pol : Policy t.R t.l t.target t.Z s e t.δ T z)
    (le : Ev (a ≤ b)) (seg : Ev (Icc a b ⊆ Icc s e))
    (single : Opt.Sweep.Single t.R t.l T a b probes budget) :
    t.Grant a b := by
  intro ne
  obtain ⟨d, loft⟩ := single
  have before (p : ℋ (X 4)) (hit : Hits t.l a b p) :=
    pol.before p <| by
      obtain ⟨u, hu, ht⟩ := hit
      exact ⟨u, (seg.and hu).mono fun i => i.1 i.2, ht⟩
  let D : ℋ (Set (X 4)) := clip T z (tube t.l a b (t.δ/2))
  have narrow : Ev (D ⊆ tube t.l t.s t.e (t.δ/2)) := by
    evt [seg, sub] with seg sub
    exact fun _ hp => tube_sub (seg.trans sub) le_rfl hp.1
  have policy : Ev (D ⊆ clip T z (tube t.l s e t.δ)) := by
    evt [seg, t.route.room.1] with seg p
    exact fun _ hp => ⟨tube_sub seg (half_le_self p.le) hp.1, hp.2⟩
  have sm : Ev (COn ⊤ T D) := by
    rcases pol.dial with eq | ⟨_, tilt⟩
    · evt [eq] with eq
      intro p _
      rw [eq]
      exact (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ).contDiff.contDiffAt
    evt [tilt.smooth, policy] with sm sub
    exact fun p hp => sm p (sub hp).1
  have temp : Ev (∀ p ∈ D, Temp t.R.actual T H.val⁻¹ p) := by
    rcases pol.spacelike with eq | g
    · evt [eq, t.temp] with eq g
      intro p _
      rw [eq]
      exact g p
    evt [g, policy] with g sub
    exact fun p hp => g p (sub hp)
  have vac : Accurate t.R D := by
    intro p hp
    by_cases eq : t.R = .interior
    · have w := t.weather p ((narrow.and hp).mono fun h => h.1 h.2)
      have g : K.Powers Ep.a H := ⟨Ep.a_pos, rfl⟩
      exact ⟨g.negl.mpr (w.vacC [] eq) _, g.negl.mpr (w.vacF [] eq) _⟩
    exact pol.vacuum eq p ((policy.and hp).mono fun h => h.1 h.2)
  obtain ⟨c, h, pts, cov⟩ := fit t.small (t.route.room.div_const (by norm_num))
    le loft t.chron t.smooth.size before ne sm temp vac
  refine ⟨c, h, (pts.and narrow).mono fun h => h.1.trans h.2, ?_, cov⟩
  evt [pts, policy, pol.stable] with p q g
  exact g.restrict (p.trans q)

/-- Advance over a segment. Add a corridor correction solving on the
new part, gating the solve at cylinder time a. Check previous target
equalities are not spoiled: thanks to seed coverage of all targets hit
by the segment (even just before time a!), there is no trouble even in
the softened gate region. -/
lemma step (le : Ev (a ≤ b)) (g : t.Grant a b) (h : t.Mark a m) :
    t.Mark b (m+1) := by
  intro le'
  have hm : m ≤ count := Nat.le_of_succ_le le'
  obtain ⟨u, bd, sol⟩ := h hm
  -- Skip if no targets.
  by_cases ne : ∃ p : ℋ (X 4), Hits t.l a b p ∧ t.target p
  swap
  · refine ⟨u, t.widen bd, fun p hp ht tgt w => sol p hp ht tgt ?_⟩
    have not : ¬ Ev (p 0 ∈ Icc a b) := fun h => ne ⟨p, ⟨_, h, ht⟩, tgt⟩
    evt [Ev.not_iff.mpr not, w] with n w
    have old : p 0 < a := lt_of_not_ge fun l => n ⟨l, w.1⟩
    exact ⟨old.le, fun _ => old⟩
  -- Correction v.
  obtain ⟨c, arm, sub, st, cov⟩ := g ne
  obtain ⟨v, bv, eq⟩ := arm.sweep t.cap_nn a
    (t.residual hm bd) t.route.closed st
  obtain ⟨cx, cb⟩ := t.price_next hm
  refine ⟨u+v, (t.widen bd).add ((bv.weaken cx cb).enlarge ?_), ?_⟩
  · evt [sub] with sub
    exact fun _ p => ⟨p.2.1, sub p.1⟩
  intro p hp ht tgt w
  suffices Ev (op t.R t.k v p = t.f p - op t.R t.k u p) by
    evt [this, bd.smooth, bv.smooth] with h su sv
    apply (Twin.single_add _ ((su p trivial).of_le (WithTop.coe_le_coe.mpr le_top))
      ((sv p trivial).of_le (WithTop.coe_le_coe.mpr le_top))).trans
    unfold op at h
    rw [h, add_sub_cancel]
  by_cases new : Ev (a ≤ p 0)
  · have hit : Hits t.l a b p := ⟨_, (new.and w).mono fun h => ⟨h.1, h.2.1⟩, ht⟩
    evt [eq, cov p hit tgt, new] with eq c l
    exact eq p c (.inl l)
  -- Old time. If in the softened range we are power-close
  -- to the left endpoint, hence also covered!
  have old := (Ev.not_iff.mpr new).mono fun h => lt_of_not_ge h
  have done := sol p hp ht tgt (old.mono fun h => ⟨h.le, fun _ => h⟩)
  by_cases soft : Ev (a - J.val⁻¹ ≤ p 0)
  · have near : Tiny (p 0 - a) := by
      refine tiny_inv.mono ?_
      evt [soft, old]
      price only [soft, old]
    have hit : Hits t.l a b p := ⟨a, le.mono fun h => left_mem_Icc.mpr h,
      Tiny.trans ht (t.lip _ _ near)⟩
    evt [eq, cov p hit tgt, done] with eq c h
    exact eq p c (.inr (sub_eq_zero.mpr h.symm))
  -- Too early; outside support.
  evt [Ev.not_iff.mpr soft, done, bv.supp] with early h supp
  rw [h, sub_self]
  exact image_eq_zero_of_notMem_tsupport
    (fun hp => early (supp (Twin.tsupport_single _ _ hp)).2.2)

/-! ### Iterate -/

lemma half (le : Ev (a ≤ b)) (sub : Ev (Icc a b ⊆ Icc t.s t.e))
    (pol : CanSweep t.R t.l t.target t.Z a b t.δ) (h : t.Mark a m) :
    ∃ n, m < n ∧ n ≤ m + Ep.nStar + 3 ∧ t.Mark b n := by
  obtain ⟨T, z, p⟩ := pol
  exact march t.access t.i t.ok t.line le ((sub.and t.route.times).mono fun i => i.1.trans i.2)
    t.route.room ((sub.and t.route.safe).mono fun i => (tube_sub i.1 le_rfl).trans i.2)
    p.dial t.Mark (fun eq g => t.congr eq g)
    (fun le seg single => t.step le (t.grant sub p le seg single)) h

lemma finish : ∃ m, 0 < m ∧ m ≤ count ∧ t.Mark t.e m := by
  obtain ⟨a, l, p, q⟩ := t.route.plan
  obtain ⟨k, _, le, h⟩ := t.half (l.mono fun i => i.1)
    (l.mono fun i => Icc_subset_Icc le_rfl i.2) p t.start
  obtain ⟨m, pos, ll, h⟩ := t.half (l.mono fun i => i.2)
    (l.mono fun i => Icc_subset_Icc i.1 le_rfl) q h
  exact ⟨m, by omega, by unfold count; omega, h⟩

end Task
end Dispatch

-- end internal

/-- Release along a ruling with good route. The route allows a policy
switch; either part may be degenerate (even then we count at least one
step and achieve the endpoint). -/
public theorem release : Usually
    (∀ (R : Region) (l : ℋ Ruling) (target : (ℋ (X 4)) → Prop)
      (Z : ℋ (Set (X 4))) (s e δ : ℋ ℝ),
      Ev (l ∈ R.rulings) → Route R l target Z s e δ → Release R l target Z s e δ) := /-impl-/ by
  generic ep =>
    let := demand% ladder
    have spacing := demand% Kit.spacing
    have access := demand% Opt.Sweep.access
    have climate := demand% Ep.Fill.climate
    have forecast := demand% Ep.Fill.localForecast
    have small := demand% (Early.const 10_000 (budget : ℝ)).lt_big
    intro R l target Z s e δ mem route k n x b hx f hf
    -- Gather the data. Use Fill for estimates in the narrower tube.
    obtain ⟨i, eq⟩ := Ev.exists_iff.mp (mem.mono fun h => Region.mem_rulings.mp h)
    have lip (t u : ℋ ℝ) (h : Tiny (t-u)) : Tiny (l.pt t - l.pt u) := by
      obtain ⟨C, atlas⟩ := spacing.atlas
      apply h.pt l C
      evt [atlas, eq] with a hi
      rw [hi.2]
      exact (le_max_left _ _).trans (((a.lens hi.1).trace R.rulingSide).lip u t)
    have w (p : ℋ (X 4)) (hp : Ev (p ∈ tube l s e (δ/2))) : Weather R K p := by
      have r := (route.room.div_const (show (0 : ℝ) < 2 by norm_num)).min (Room.const zero_lt_one)
      refine (forecast R _ ⟨r.1.mono fun h => ⟨h, min_le_right ..⟩, r.2⟩ p ?_).weather
      evt [hp, route.safe] with hp safe
      obtain ⟨t, ht, d⟩ := hp
      intro q hq
      exact safe ⟨t, ht, (dist_triangle _ p _).trans (by
        rw [Metric.mem_closedBall, le_min_iff] at hq; price only [hq.1, d])⟩
    let t : Dispatch.Task := ⟨R, i, l, Z, target, s, e, δ, k, n, x, b, f, access, small.le,
      eq.mono (fun i => i.1), eq.mono (fun i => i.2), lip,
      (climate.temper R).actual, w, route, hx, hf⟩
    -- March and finish.
    let D : ℋ (Set (X 4)) := Z ∩ tube l s e δ
    obtain ⟨m, pos, le, h⟩ := t.finish
    obtain ⟨u, bd, sol⟩ := h le
    have sub : Ev (t.zone ⊆ D) := by
      evt [t.route.room.1] with p
      exact fun _ hp => ⟨hp.1, tube_sub Subset.rfl (half_le_self p.le) hp.2⟩
    obtain ⟨cx, cb⟩ := t.price_end le
    have gap := le_add_of_nonneg_right (a := t.fee m) t.toll_nn
    exact ⟨u, (bd.weaken cx (gap.trans cb)).enlarge sub,
      ((t.charge le bd).weaken cx cb).enlarge sub,
      fun p hp ht tgt => sol p hp ht tgt (hp.mono fun i => ⟨i.2, fun e => (pos.ne' e).elim⟩)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
