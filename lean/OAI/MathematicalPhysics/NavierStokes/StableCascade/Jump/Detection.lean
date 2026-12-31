module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Jump.Evolution
import OAI.Analysis.NormEstimates.Absorption

/-!
# Detection and comparison

Compare Paper IV `prop:jumpcompare` and `prop:loc-event`. Work at the L∞ level.

1. `short`: using mild evolution even across jumps, rule out a too-short
   lifespan and control differences on short steps.
2. Given histories with event envelopes, detect the first singularity
   by a pointwise sample. Bound the separation of two events, relative
   to remaining time, if velocities agree well enough: if close to
   breakdown, a *single* sample detects both events.
3. Take geometric steps towards the first of the two breakdown times.
   Fixed loss per step for difference cost (`ratio`).
   `amplify`: pay for it by a small exponent to get a power bound
   for the separation.

The resulting comparison is `Late`: with total jump cost at most one
and localized breakdown, we compare starting at a shared incoming
trace (or at zero), and use L∞ including for jump cost. Not targeting
full auxiliary results or estimates in terms of discounted heat tests.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.BoundedMild

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set _root_.MeasureTheory Filter Topology
open scoped Real

namespace StableCascade.Jump

open scoped FastNormed FastVector FastLp

/-! ## Costs -/

namespace History

variable {ν : ℝ} (p q : History ν)

lemma diffCost_later {s t} (le : s ≤ t) :
    p.diffCost q t ≤ ‖p.u t - q.u t‖ + p.diffCost q s :=
  add_le_add le_rfl (le_add_of_nonneg_of_le (norm_nonneg _)
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun _ _ h => le.trans h)
      (fun _ _ _ => norm_nonneg _)))

lemma dist_le_diffCost (s : ℝ) : ‖p.u s - q.u s‖ ≤ p.diffCost q s :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

lemma diffCost_nonneg (s : ℝ) : 0 ≤ p.diffCost q s :=
  (norm_nonneg _).trans (p.dist_le_diffCost q s)

/-- Enlarge the summation schedule by zero terms. -/
lemma sum_eq {ι : Type*} [AddCommMonoid ι]
    (F : ℝ → Leb ⊤ R3 → ι) (hF : ∀ r, F r 0 = 0)
    (S : Finset ℝ) (h : p.times ⊆ S) :
    ∑ r ∈ p.times, F r (p.jump r) = ∑ r ∈ S, F r (p.jump r) :=
  Finset.sum_subset h fun r _ hr => by rw [p.off _ hr, hF]

/-- Simple bound by adding the two jump costs. -/
public lemma diffCost_le (s : ℝ) :
    p.diffCost q s ≤ ‖p.u s - q.u s‖ + (p.cost + q.cost) := by
  rw [diffCost, add_le_add_iff_left, cost, cost,
    p.sum_eq (fun _ => (‖·‖)) (fun _ => norm_zero) (p.times ∪ q.times)
      Finset.subset_union_left,
    q.sum_eq (fun _ => (‖·‖)) (fun _ => norm_zero) (p.times ∪ q.times)
      Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun _ _ _ => norm_nonneg _)).trans (Finset.sum_le_sum fun _ _ => norm_sub_le ..)

lemma diffCost_symm (s : ℝ) : p.diffCost q s = q.diffCost p s := by
  rw [diffCost, diffCost, Finset.union_comm, norm_sub_rev]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => norm_sub_rev ..)

variable {s t : ℝ}

lemma launch_eq (p : History ν) (s t : ℝ) {S} (h : p.times ⊆ S) :
    launch p s t = BoundedMild.free ν (p.u s) (t - s) +
      ∑ r ∈ S with s ≤ r ∧ r < t, BoundedMild.free ν (p.jump r) (t - r) := by
  simp only [launch, impulses, Finset.sum_filter]
  exact congrArg _ (p.sum_eq (fun r x => if s ≤ r ∧ r < t then
    BoundedMild.free ν x (t - r) else 0) (fun _ => by simp [BoundedMild.free]) _ h)

lemma heat_cost (hν : 0 < ν) (x y : Leb ⊤ R3) (ht : 0 ≤ t) :
    ‖BoundedMild.free ν x t - BoundedMild.free ν y t‖ ≤ ‖x - y‖ := by
  rw [BoundedMild.free, BoundedMild.free, ← map_sub]
  exact BoundedMild.free_bound hν _ ⟨ht, le_rfl⟩

/-- Difference in the initial term of Duhamel (including impulses). -/
lemma launch_bound (hν : 0 < ν) (hst : s ≤ t) :
    ‖launch p s t - launch q s t‖ ≤ p.diffCost q s := by
  rw [launch_eq p s t (Finset.subset_union_left (s₂ := q.times)),
    launch_eq q s t (Finset.subset_union_right (s₁ := p.times)), add_sub_add_comm,
    ← Finset.sum_sub_distrib]
  refine (norm_add_le ..).trans (add_le_add (heat_cost hν _ _ (sub_nonneg.mpr hst)) ?_)
  apply (norm_sum_le_of_le _ (n := fun r => ‖p.jump r - q.jump r‖) (fun _ h =>
    heat_cost hν _ _ (sub_nonneg.mpr (Finset.mem_filter.mp h).2.2.le))).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ h => h.1)
    (fun _ _ _ => norm_nonneg _)

/-- Reaching the endpoint with a speed bound on $(s,t]$. -/
public structure Through (s t B : ℝ) : Prop where
  reached : t < p.life
  speed : ∀ r ∈ Ioc s t, ‖p.u r‖ ≤ B

/-- Transfer a bound on the representative to one on the state. -/
public lemma speed_le (hν : 0 < ν) (ht : 0 < t) (hl : t < p.life) {B}
    (h : ∀ x, ‖p.vel t x‖ ≤ B) : ‖p.u t‖ ≤ B := by
  apply norm_lpTop_le ((norm_nonneg _).trans (h 0))
  filter_upwards [p.vel_ae hν ht hl] with x hx
  exact hx ▸ h x

end History

public lemma plain_cost {ν : ℝ} (hν : 0 < ν) (f : Leb ⊤ R3) :
    (plain hν f).cost = 0 := Finset.sum_empty

namespace Comparison

/-! ## The short-time threshold -/

variable {ν s t B : ℝ}

/-- Properties of a good short-time threshold at this viscosity. -/
public structure Short (ν κ : ℝ) : Prop where
  visc : 0 < ν
  pos : 0 < κ
  single (f : Leb ⊤ R3) {t : ℝ} (ht : 0 ≤ t) (small : √t * ‖f‖ ≤ κ) :
    t < BoundedMild.lifespan ν f ∧ ‖BoundedMild.solution ν f t‖ ≤ 2 * ‖f‖
  diff (p q : History ν) {s t B : ℝ} (hs : 0 ≤ s) (le : s ≤ t)
      (hp : p.Through s t B) (hq : q.Through s t B)
      (hB : 0 ≤ B) (small : √(t - s) * B ≤ κ) :
    ‖p.u t - q.u t‖ ≤ 2 * p.diffCost q s

open Analysis.Volterra in
/-- There is a uniform such threshold. -/
public lemma short (hν : 0 < ν) : ∃ κ, Short ν κ := by
  obtain ⟨a, ha, single⟩ := BoundedMild.short hν
  obtain ⟨M, hM⟩ := BoundedMild.kernelOn hν
  let P := outerLp ⊤ ⊤ ⊤ ℝ
  obtain ⟨b, hb, low⟩ := exists_small_cost (‖P‖ * 2) M (-1 / 2)
  refine ⟨min a b, hν, lt_min ha hb,
    fun f _ ht sm => single f ht (sm.trans (min_le_left ..)), ?_⟩
  -- Volterra estimate on differences, applied to the two mild
  -- identities on [s,t] (including impulses in the initial term).
  intro p q s t B hs le hp hq hB sm
  have hK := hM t
  have hN := quadraticBall s t P hB
  let L := ‖P‖ * (2 * B)
  have small : cost M (-1 / 2) (t - s) * L ≤ 1 / 2 := by
    unfold L
    rw [← mul_assoc ‖P‖]
    exact (low (sub_nonneg.mpr le) hB
      (by rw [BoundedMild.sqrt_id]; exact sm.trans (min_le_right ..))).trans (by norm_num)
  suffices up : Bound s t (2 * p.diffCost q s) (p.u - q.u) from up (right_mem_Icc.mpr le)
  have price : AbsorptionTest (fun r => Bound s t r (p.u - q.u)) :=
    AbsorptionTest.boundsOn _ _
  apply price.absorb_half
  · obtain ⟨C, hc⟩ := p.bdd hν (hs.trans le) hp.reached
    obtain ⟨D, hd⟩ := q.bdd hν (hs.trans le) hq.reached
    exact ⟨C + D, fun _ h => (norm_sub_le ..).trans
      (add_le_add (hc _ ⟨hs.trans h.1, h.2⟩) (hd _ ⟨hs.trans h.1, h.2⟩))⟩
  intro r _ up
  have hr := up.nonneg le
  have improve : cost M (-1 / 2) (t - s) * (L * r) ≤ r / 2 := by
    linarith only [mul_le_mul_of_nonneg_right small hr]
  intro x hx
  obtain ⟨pi, e⟩ := p.mild hν hs hx.1 (p.before hx.2 hp.reached)
  obtain ⟨qi, f⟩ := q.mild hν hs hx.1 (q.before hx.2 hq.reached)
  rw [Pi.sub_apply, e, f, add_sub_add_comm, ← intervalIntegral.integral_sub pi qi]
  refine (norm_add_le ..).trans (add_le_add (p.launch_bound q hν hx.1) (le_trans ?_ improve))
  refine norm_integral_le_cost_of_mem hK.order hx hK.nonneg (mul_nonneg hN.nonneg hr) ?_
  intro y hy
  rw [History.source, History.source, ← map_sub]
  have here : y ∈ Ioc s t := ⟨hy.1, hy.2.le.trans hx.2⟩
  have hy' := Ioc_subset_Icc_self here
  exact hK.le (hs.trans hy.1.le) hy.2 hx.2
    ((hN.lip hy' (hp.speed y here) (hq.speed y here)).trans
      (mul_le_mul_of_nonneg_left (up hy') hN.nonneg))

namespace Short

variable {κ : ℝ} (h : Short ν κ)
include h

lemma zero (t : ℝ) (ht : 0 ≤ t) :
    let q := plain h.visc 0
    t < q.life ∧ q.u t = 0 := by
  have k := h.single 0 ht (by rw [norm_zero, mul_zero]; exact h.pos.le)
  rw [norm_zero, mul_zero, norm_le_zero_iff] at k
  exact k

/-- Speed bound and lifespan. Propagate across gaps: using single-piece theory,
we have a speed bound on the entire gap. Use the full short-time comparison from
the original start (against zero) to sharpen this. No loss per jump. -/
public lemma speed (p : History ν) (hs : 0 ≤ s) (hl : s < p.life) (le : s ≤ t)
    (hb : ‖p.u s‖ + p.cost ≤ B)
    (small : √(t - s) * (6 * B) ≤ κ) :
    p.Through s t (6 * B) := by
  have cost : p.cost ≤ B := (le_add_of_nonneg_left (norm_nonneg _)).trans hb
  have hB := (norm_nonneg _).trans ((p.cost_at s).trans cost)
  refine stages p.times le (fun t => p.Through s t (6 * B)) ⟨hl, by simp⟩ ?_
  intro a b sa lt bt clear ih
  have at' := lt.le.trans bt
  have ha := hs.trans sa
  have sharp : ‖p.u a‖ ≤ 2 * B := by
    let q := plain h.visc 0
    have hq : q.Through s a (6 * B) :=
      ⟨(h.zero a ha).1, fun r hr => by
        rw [(h.zero r (hs.trans hr.1.le)).2, norm_zero]; positivity⟩
    have cheap : p.diffCost q s ≤ B := (p.diffCost_le q s).trans (by
      rw [(h.zero s hs).2, plain_cost, sub_zero, add_zero]; exact hb)
    have cmp := h.diff p q hs sa ih hq (by positivity)
      ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_sub at' le_rfl)) (by positivity)).trans
        small)
    rw [(h.zero a ha).2, sub_zero] at cmp
    exact cmp.trans (mul_le_mul_of_nonneg_left cheap zero_le_two)
  have init : ‖p.out a‖ ≤ 3 * B :=
    (norm_add_le ..).trans (by linarith only [sharp, (p.cost_at a).trans cost])
  have next {r} (hr : r ∈ Ioc a b) : r < p.life ∧ ‖p.u r‖ ≤ 6 * B := by
    have step := p.restart a r ha ih.reached hr.1
      (fun _ h => clear _ ⟨h.1, h.2.trans_le hr.2⟩)
    have sm : √(r - a) * ‖p.out a‖ ≤ κ :=
      (mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub (hr.2.trans bt) sa))
        (init.trans (by linarith only [hB])) (norm_nonneg _) (Real.sqrt_nonneg _)).trans small
    obtain ⟨live, bound⟩ := h.single _ (sub_nonneg.mpr hr.1.le) sm
    have reached := step.1.mpr live
    rw [step.2 reached]
    exact ⟨reached, bound.trans (by linarith only [init])⟩
  refine ⟨(next ⟨lt, le_rfl⟩).1, fun r hr => ?_⟩
  exact (le_or_gt r a).elim (fun l => ih.speed _ ⟨hr.1, l⟩) (fun l => (next ⟨l, hr.2⟩).2)

/-- Type-I lower bound even with future jumps. -/
public lemma lower (p : History ν) {T : ℝ} (life : p.life = T) (ht : t ∈ Ico 0 T)
    {B : ℝ} (hb : ‖p.u t‖ + p.cost ≤ B) :
    κ / 6 < √(T - t) * B := by
  by_contra! le
  have hl : t < p.life := life.symm ▸ EReal.coe_lt_coe ht.2
  have ok := h.speed p ht.1 hl ht.2.le hb (by linarith only [le])
  exact ok.reached.ne life.symm

end Short

/-- Extend on bounded velocity. -/
public lemma extend (p : History ν) (hν : 0 < ν)
    (hs : 0 ≤ s) (hl : s < p.life)
    (bound : ∀ r ∈ Ico s t, r < p.life → ‖p.u r‖ ≤ B) :
    t < p.life := by
  by_contra! le
  let T := p.life.toReal
  have life : p.life = T :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (by simp) le) (ne_bot_of_gt p.pos)).symm
  rw [life, EReal.coe_le_coe_iff] at le
  rw [life, EReal.coe_lt_coe_iff] at hl
  obtain ⟨κ, h⟩ := short hν
  have c : Continuous (fun r => √(T - r) * (B + p.cost)) := by fun_prop
  obtain ⟨r, hr, sm⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT hl)).and
    (c.continuousWithinAt.eventually (gt_mem_nhds (show _ < κ / 6 by simpa using h.pos)))).exists
  apply sm.not_ge
  refine (h.lower p life ⟨hs.trans hr.1, hr.2⟩ (add_le_add ?_ le_rfl)).le
  exact bound _ ⟨hr.1, hr.2.trans_le le⟩ (life.symm ▸ EReal.coe_lt_coe hr.2)

/-! ## Growth per geometric step -/

section Envelope

variable {C T : ℝ}

lemma alive {p : History ν} {e} (h : p.Around C e) (ht : t < e.1) : t < p.life := by
  rw [h.1]
  exact EReal.coe_lt_coe_iff.mpr ht

/-- Speed bound with a fixed denominator for the whole short step.
`T` is an earlier event time. -/
lemma type_I_bound (hν : 0 < ν) {p : History ν} {e} (h : p.Around C e)
    (le : T ≤ e.1) {a} (ha : 0 ≤ a) (ht : t < T) :
    p.Through a t ((C * (√C + 1)) / √(T - t)) := by
  have reach := alive h (ht.trans_le le)
  have hC := h.2.pos
  have rem := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  refine ⟨reach, ?_⟩
  rintro s ⟨lt, hst⟩
  have hs := ha.trans_lt lt
  have early := (hst.trans_lt ht).trans_le le
  apply p.speed_le hν hs (alive h early)
  intro x
  refine (h.2.speed s ⟨hs, early⟩ x).trans ?_
  rw [mul_div_assoc, add_div _ 1]
  refine mul_le_mul_of_nonneg_left (add_le_add ((one_le_div rem).mpr ?_)
    (one_div_le_one_div_of_le rem ?_)) hC.le
  · exact Real.sqrt_le_sqrt ((sub_le_self _ (hs.le.trans hst)).trans
      (le.trans h.2.upper))
  · exact (Real.sqrt_le_sqrt (sub_le_sub le hst)).trans
      (le_add_of_nonneg_right (norm_nonneg _))

/-- Fixed geometric step in remaining time: both speeds are
controlled, so the difference cost grows by at most a factor three. -/
lemma ratio (hν : 0 < ν) (hc : 0 < C) :
    ∃ a > 1, ∀ (p q : History ν) {e e' : Event},
      p.Around C e → q.Around C e' → e.1 ≤ e'.1 →
      ∀ s ∈ Ico 0 e.1, ∃ t ∈ Ico 0 e.1, e.1 - s = a * (e.1 - t) ∧
        √(e.1 - t) * p.diffCost q t ≤ 3 * (√(e.1 - s) * p.diffCost q s) := by
  obtain ⟨κ, h⟩ := short hν
  have hk := h.pos
  let B := C * (√C + 1)
  have hB : 0 < B := by unfold B; positivity
  let a := 1 + (κ / B) ^ 2
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  refine ⟨a, ha, ?_⟩
  rintro p q e e' hp hq le s ⟨hs, end_lt⟩
  let t := e.1 - (e.1 - s) / a
  have rem := sub_pos.mpr end_lt
  have ht : t < e.1 := sub_lt_self _ (div_pos rem (zero_lt_one.trans ha))
  have pos := sub_pos.mpr ht
  have growth : a * (e.1 - t) = e.1 - s := by
    unfold t
    rw [sub_sub_cancel, mul_div_cancel₀ _ (zero_lt_one.trans ha).ne']
  have gap : t - s = (κ / B) ^ 2 * (e.1 - t) := by
    unfold a at growth
    linarith only [growth]
  have st : s ≤ t := sub_nonneg.mp (gap.symm ▸ by positivity)
  have cmp : ‖p.u t - q.u t‖ ≤ 2 * p.diffCost q s := by
    apply h.diff p q hs st (type_I_bound hν hp le_rfl hs ht)
      (type_I_bound hν hq le hs ht) (by positivity)
    rw [gap, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    change κ / B * _ * (B / _) ≤ κ
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity), div_mul_cancel₀ _ hB.ne']
  refine ⟨t, ⟨hs.trans st, ht⟩, growth.symm, ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_left st _))
    ((p.diffCost_later q st).trans (by linarith only [cmp]))
    (p.diffCost_nonneg q t) (Real.sqrt_nonneg _)

end Envelope
end Comparison

/-! ## Detecting the event -/

namespace Comparison

variable {ν C b t : ℝ} {p q : History ν} {e e' : Event}

/-- Test: near enough the event, find a sample detecting the singularity. -/
def Finds (ν b : ℝ) : Prop :=
  ∀ {p : History ν} {C e}, p.Around C e → p.cost ≤ 1 →
  ∀ {t r}, t ∈ Ioo 0 e.1 → r = √(e.1 - t) → r ≤ b →
  ∃ x, 4 * b ≤ r * ‖p.vel t x‖

lemma detector (hν : 0 < ν) : ∃ b > 0, Finds ν b := by
  obtain ⟨k, h⟩ := short hν
  have hk := h.pos
  refine ⟨k / 40, by positivity, ?_⟩
  intro p C e hp cp t r ht hr small
  by_contra! notLarge
  have large := h.lower p hp.1 (Ioo_subset_Ico_self ht) (add_le_add le_rfl cp)
  rw [← hr] at large
  have pos : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have le : ‖p.u t‖ ≤ 4 * (k / 40) / r := by
    apply p.speed_le hν ht.1 (alive hp ht.2)
    intro x
    rw [le_div_iff₀' pos]
    exact (notLarge x).le
  linarith only [(le_div_iff₀' pos).mp le, small, large, hk]

lemma locate (hp : p.Around C e) (hb : 0 < b) {r} (hr : 0 < r)
    (small : r * C ≤ b) (ht : t ∈ Ioo 0 e.1)
    {x} (large : 2 * b ≤ r * ‖p.vel t x‖) :
    √(e.1 - t) ≤ (C / b) * r ∧ ‖x - e.2‖ ≤ (C / b) * r := by
  have hC := hp.2.pos
  refine Envelope.locate hC (by positivity) ht.2 (le_trans ?_ (hp.2.speed t ht x))
  refine (mul_le_mul_iff_right₀ hr).mp (le_trans ?_ large)
  rw [← mul_assoc, mul_add, mul_one]
  have : r * C * (1 / (C / b * r)) = b := by field_simp
  rw [this, two_mul]
  exact add_le_add small le_rfl

/-- Simple small-gap helper. -/
public lemma tiny (A : ℝ) {B : ℝ} (h : 0 < B) : ∀ᶠ x in 𝓝[>] (0 : ℝ), √x * A < B :=
  (continuousWithinAt_id.sqrt.mul continuousWithinAt_const).eventually (gt_mem_nhds (by simpa))

/-- Squared parabolic separation. -/
def sep (e e' : Event) : ℝ := |e.1 - e'.1| + ‖e.2 - e'.2‖ ^ 2

/-- Detecting both events by the same sample. -/
lemma sample (hν : 0 < ν) (hb : 0 < b) (det : Finds ν b)
    (hp : p.Around C e) (hq : q.Around C e') (cp : p.cost ≤ 1)
    (le : e.1 ≤ e'.1) (ht : t ∈ Ioo 0 e.1)
    {r} (hr : r = √(e.1 - t)) (small : r ≤ b) (small' : r * C ≤ b)
    (diff : r * ‖p.u t - q.u t‖ ≤ b) :
    sep e e' ≤ (5 * (C / b) ^ 2) * r ^ 2 := by
  have pos : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have ht' : t ∈ Ioo 0 e'.1 := ⟨ht.1, ht.2.trans_le le⟩
  obtain ⟨x, large⟩ := det hp cp ht hr small
  have close := (mul_le_mul_of_nonneg_left
    (p.vel_gap hν q ht.1 (alive hp ht.2) (alive hq ht'.2) x) pos.le).trans diff
  have large' : 2 * b ≤ r * ‖q.vel t x‖ := by
    have delta := (mul_le_mul_of_nonneg_left (norm_sub_norm_le ..) pos.le).trans close
    linarith only [delta, hb, large]
  have loc := (locate hp hb pos small' ht (x := x) (by linarith only [large, hb])).2
  obtain ⟨time, loc'⟩ := locate hq hb pos small' ht' large'
  have timeSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) time 2
  rw [Real.sq_sqrt (sub_nonneg.mpr ht'.2.le)] at timeSq
  rw [norm_sub_rev] at loc
  have space := (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add loc loc')
  rw [sep, abs_of_nonpos (sub_nonpos.mpr le)]
  linarith only [timeSq, pow_le_pow_left₀ (norm_nonneg _) space 2, ht.2]

lemma gap (hp : p.Around C e) (hq : q.Around C e') : |e.1 - e'.1| ≤ C :=
  abs_sub_le_iff.mpr
    ⟨(sub_le_self _ hq.2.time_pos.le).trans hp.2.upper,
      (sub_le_self _ hp.2.time_pos.le).trans hq.2.upper⟩

lemma crude (hp : p.Around C e) (hq : q.Around C e') :
    sep e e' ≤ C + (2 * C) ^ 2 := by
  apply add_le_add
  · exact gap hp hq
  · rw [two_mul]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le ..).trans (add_le_add hp.2.loc hq.2.loc)) _

def aligned (p q : History ν) (b T : ℝ) :=
  {s ∈ Ico 0 T | s = 0 ∨ √(T - s) * ‖p.u s - q.u s‖ ≤ b}

/-- At any aligned time the separation score is uniformly bounded.
Use the detecting sample if late enough; otherwise this is trivial
from bounded spacetime locations. -/
lemma score_bound (hν : 0 < ν) (hb : 0 < b) (det : Finds ν b) (hc : 0 < C) :
    ∃ M > 0, ∀ (p q : History ν) {e e' : Event},
      p.Around C e → q.Around C e' → p.cost ≤ 1 → e.1 ≤ e'.1 →
      ∀ s ∈ aligned p q b e.1, sep e e' / (e.1 - s) ≤ M := by
  obtain ⟨d, hd, small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tiny 1 hb).and ((tiny C hb).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT (inv_pos.mpr hc)))))
  refine ⟨max (5 * (C / b) ^ 2) ((C + (2 * C) ^ 2) / d), by positivity, ?_⟩
  rintro p q e e' hp hq cp le s ⟨hs, either⟩
  have rem := sub_pos.mpr hs.2
  rcases le_or_gt d (e.1 - s) with far | late
  · exact le_max_of_le_right (div_le_div₀ (by positivity) (crude hp hq) hd far)
  obtain ⟨r, r', early⟩ := small ⟨rem, late⟩
  have pos : 0 < s := by simpa using early.2.trans_le hp.2.lower
  apply le_max_of_le_left
  rw [div_le_iff₀ rem]
  simpa only [Real.sq_sqrt rem.le] using
    sample hν hb det hp hq cp le ⟨pos, hs.2⟩ rfl (by simpa using r.le)
      r'.le (either.resolve_left pos.ne')

/-! ## Hölder dependence -/

/-- Geometric amplification. There's a bounded score f (here, event
separation divided by remaining time) and an error x (here, the scaled
difference cost). Whenever the error is small, we can take another step:
boost the score, losing at most a factor three in the error. Thus f is
bounded by a power of x. Choose a small exponent so the score multiplier
can pay for the error multiplier. -/
lemma amplify {C D a : ℝ} (hc : 0 < C) (hd : 0 < D) (ha : 1 < a) :
    ∃ K > 0, ∃ γ > (0 : ℝ), ∀ (S : Set ℝ) (f x : ℝ → ℝ),
      (∀ s ∈ S, f s ≤ C ∧ 0 ≤ x s) →
      (∀ s ∈ S, x s < D → ∃ t ∈ S, a * f s ≤ f t ∧ x t ≤ 3 * x s) →
      ∀ s ∈ S, f s ≤ K * x s ^ γ := by
  have r : ContinuousWithinAt (fun z : ℝ => (3 : ℝ) ^ z) (Ioi 0) 0 :=
    continuousWithinAt_const.rpow continuousWithinAt_id (.inl (by norm_num))
  obtain ⟨γ, loss, hg⟩ := ((r.eventually (gt_mem_nhds (by simpa using ha))).and
    self_mem_nhdsWithin).exists
  change (3 : ℝ) ^ γ < a at loss
  change 0 < γ at hg
  let K := C / D ^ γ
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, γ, hg, ?_⟩
  intro S f x bound step
  -- Absorb the excess: it's bounded, and if positive would
  -- have to grow in the next step.
  let P r := ∀ s ∈ S, f s - K * x s ^ γ ≤ r
  have test : AbsorptionTest P := .boundsOn _ _
  suffices P 0 from fun _ hs => sub_nonpos.mp (this _ hs)
  have nn s hs := Real.rpow_nonneg (bound s hs).2 γ
  have a0 := zero_lt_one.trans ha
  apply test.absorb_zero (inv_lt_one_of_one_lt₀ ha)
  · exact ⟨C, fun s hs =>
      sub_le_self _ (mul_nonneg hK.le (nn s hs)) |>.trans (bound s hs).1⟩
  intro B hB excess s hs
  rcases le_or_gt D (x s) with le | lt
  · have ok : C ≤ K * x s ^ γ := calc
      _ = K * D ^ γ := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le le hg.le) hK.le
    exact (sub_nonpos.mpr ((bound s hs).1.trans ok)).trans (by positivity)
  obtain ⟨t, ht, boost, leak⟩ := step s hs lt
  have cost : x t ^ γ ≤ a * x s ^ γ := by
    apply (Real.rpow_le_rpow (bound t ht).2 leak hg.le).trans
    rw [Real.mul_rpow (by norm_num) (bound s hs).2]
    exact mul_le_mul_of_nonneg_right loss.le (nn s hs)
  rw [le_inv_mul_iff₀ a0, mul_sub, mul_left_comm a K]
  exact (sub_le_sub boost (mul_le_mul_of_nonneg_left cost hK.le)).trans (excess t ht)

lemma ordered (hν : 0 < ν) (hc : 0 < C) :
    ∃ K > 0, ∃ γ > 0, ∀ (p q : History ν) {e e' : Event},
      p.Around C e → q.Around C e' → p.cost ≤ 1 →
      e.1 ≤ e'.1 → p.Late q K γ e e' := by
  obtain ⟨b, hb, det⟩ := detector hν
  obtain ⟨M, hM, bound⟩ := score_bound hν hb det hc
  obtain ⟨a, ha, advance⟩ := ratio hν hc
  obtain ⟨K, hk, γ, hg, gain⟩ := amplify hM (show 0 < b / 3 by positivity) ha
  refine ⟨K, hk, γ, hg, ?_⟩
  intro p q e e' hp hq cp le
  rw [History.Late, min_eq_left le]
  intro s hs matchAt H
  rw [mul_right_comm, ← div_le_iff₀ (show 0 < H from sub_pos.mpr hs.2)]
  let S := aligned p q b e.1
  have start : s ∈ S :=
    ⟨hs, matchAt.imp_right fun eq => by rw [eq, sub_self, norm_zero, mul_zero]; exact hb.le⟩
  refine gain S (fun s => sep e e' / (e.1 - s))
    (fun s => √(e.1 - s) * p.diffCost q s)
    (fun _ hr => ⟨bound p q hp hq cp le _ hr,
      mul_nonneg (Real.sqrt_nonneg _) (p.diffCost_nonneg q _)⟩) ?_ s start
  intro r hr small
  obtain ⟨t, ht, ratio_eq, cost⟩ := advance p q hp hq le r hr.1
  have near : √(e.1 - t) * ‖p.u t - q.u t‖ ≤ b :=
    (mul_le_mul_of_nonneg_left (p.dist_le_diffCost q t) (Real.sqrt_nonneg _)).trans
      (cost.trans ((lt_div_iff₀' (by norm_num)).mp small).le)
  refine ⟨t, ⟨ht, .inr near⟩, ?_, cost⟩
  rw [ratio_eq, ← mul_div_assoc, mul_div_mul_left _ _ (zero_lt_one.trans ha).ne']

end Comparison

open Comparison

lemma History.Late.symm {ν K γ : ℝ} {p q : History ν} {e e'}
    (h : p.Late q K γ e e') : q.Late p K γ e' e := by
  rw [History.Late, min_comm]
  intro s hs matchAt H
  rw [abs_sub_comm, norm_sub_rev, q.diffCost_symm]
  exact h _ hs (matchAt.imp_right Eq.symm)

namespace Comparison

/-- First singular site, given the envelope. -/
public theorem unique_site {ν C : ℝ} (hν : 0 < ν) (p : History ν) {e : Event}
    (hp : p.Around C e) :
    ∀ x, SingularSite e.1 x p.vel ↔ x = e.2 := by
  refine hp.2.unique_site fun B => ?_
  by_contra! bound
  obtain ⟨s, hs, lt⟩ := exists_between hp.2.time_pos
  exact (extend p hν hs.le (alive hp lt)
    (fun r hr hl => p.speed_le hν (hs.trans_le hr.1) hl
      (bound _ ⟨hs.trans_le hr.1, hr.2⟩))).ne hp.1.symm

/-- Hölder dependence on velocity and jump differences, with relative scaling.
Uniform constants given viscosity and envelope data. -/
public theorem late (ν C : ℝ) (hν : 0 < ν) (hc : 0 < C) :
    ∃ K > 0, ∃ γ > 0, ∀ (p q : History ν) (e e' : Event),
      p.Around C e → q.Around C e' → p.cost ≤ 1 → q.cost ≤ 1 →
      p.Late q K γ e e' := by
  obtain ⟨K, hK, γ, hg, cmp⟩ := ordered hν hc
  refine ⟨K, hK, γ, hg, ?_⟩
  intro p q e e' hp hq cp cq
  rcases le_total e.1 e'.1 with le | le
  · exact cmp p q hp hq cp le
  · exact (cmp q p hq hp cq le).symm

/-! ## Plain (no jumps) -/

variable {ν C : ℝ}

lemma dist_sq_le {p q : History ν} {e e'} (hc : 1 ≤ C)
    (hp : p.Around C e) (hq : q.Around C e') :
    dist e e' ^ 2 ≤ C * sep e e' := by
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, sep, mul_add]
  rcases max_choice |e.1 - e'.1| ‖e.2 - e'.2‖ with h | h
  · rw [h, sq]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (gap hp hq) (abs_nonneg _))
      (by positivity)
  · rw [h]
    exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hc)

end Comparison

lemma History.Late.relax {ν K γ : ℝ} {p q : History ν} {e d}
    (h : p.Late q K γ e d) (hK : 0 < K) (hγ : 0 < γ)
    {s T C δ} (hs : s ∈ Ico 0 (min e.1 d.1)) (same : s = 0 ∨ p.u s = q.u s)
    (time : e.1 - s ≤ T) (upper : e.1 ≤ C)
    (cost : ‖p.u s - q.u s‖ + (p.cost + q.cost) ≤ δ) :
    sep e d ≤ K * T * (√C * δ) ^ γ := by
  have early := (sub_le_sub_right (min_le_left _ d.1) _).trans time
  have hT := (sub_pos.mpr hs.2).trans_le early
  have pos := p.diffCost_nonneg q s
  apply (h s hs same).trans
  refine mul_le_mul (mul_le_mul_of_nonneg_left early hK.le)
    (Real.rpow_le_rpow (by positivity) ?_ hγ.le) (by positivity) (by positivity)
  exact mul_le_mul
    (Real.sqrt_le_sqrt ((sub_le_self _ hs.1).trans ((min_le_left ..).trans upper)))
    ((p.diffCost_le q s).trans cost) pos (Real.sqrt_nonneg _)

public theorem proveEvent : EventTheory where
  unique_site {ν C T} hν f life {z} env x := by
    exact unique_site hν (plain hν f) (e := (T, z)) ⟨life, env⟩ x
  event_holder ν C hν := by
    let A := max C 1
    have a1 : 1 ≤ A := le_max_right ..
    have a0 : 0 < A := zero_lt_one.trans_le a1
    have ac : C ≤ A := le_max_left ..
    obtain ⟨K, hK, γ, hg, late⟩ := Comparison.late ν A hν a0
    refine ⟨γ / 2, by positivity, √(A * (K * A * (√A) ^ γ)), by positivity, ?_⟩
    intro f g e d lf ef lg eg
    let p := plain hν f
    let q := plain hν g
    have hp : p.Around A e := ⟨lf, ef.mono ac⟩
    have hq : q.Around A d := ⟨lg, eg.mono ac⟩
    have sep_le : sep e d ≤ K * A * (√A * ‖f - g‖) ^ γ :=
      (late p q e d hp hq ((plain_cost ..).le.trans zero_le_one)
        ((plain_cost ..).le.trans zero_le_one)).relax hK hg
          ⟨le_rfl, lt_min hp.2.time_pos hq.2.time_pos⟩ (.inl rfl)
          (by simpa using hp.2.upper) hp.2.upper
          (by rw [plain_start, plain_start, plain_cost, plain_cost, add_zero, add_zero])
    rw [show γ / 2 = γ * (1 / 2) by ring, Real.rpow_mul (norm_nonneg _),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
      mul_assoc A, mul_assoc (K * A), ← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
    exact Real.le_sqrt_of_sq_le ((dist_sq_le a1 hp hq).trans
      (mul_le_mul_of_nonneg_left sep_le a0.le))


public theorem History.Late.coarse {ν K γ C δ : ℝ} {p q : History ν} {e d}
    (h : p.Late q K γ e d) (hK : 0 < K) (hγ : 0 < γ)
    (hp : p.Both C e) (hq : q.Both C d) (cp : p.cost ≤ δ) (cq : q.cost ≤ δ)
    (start : p.u 0 = q.u 0) {s} (hs : s ∈ Ico 0 e.1) (same : EqOn p.jump q.jump (Ico 0 s)) :
    s < d.1 ∧
    d.1 - s + ‖e.2 - d.2‖ ^ 2 ≤ (1 + K * (√C * (δ + δ)) ^ γ) * (e.1 - s) := by
  obtain ⟨sd, eq⟩ := p.agree q start same hs.1 (by
    rw [hp.1.lifespan]; exact EReal.coe_lt_coe hs.2)
  rw [hq.1.lifespan, EReal.coe_lt_coe_iff] at sd
  refine ⟨sd, ?_⟩
  have sep := h.relax hK hγ ⟨hs.1, lt_min hs.2 sd⟩ (.inr eq) le_rfl hp.1.envelope.upper
    (δ := δ + δ) (by rw [eq, sub_self, norm_zero, zero_add]; exact add_le_add cp cq)
  unfold Comparison.sep at sep
  linarith only [sep, neg_le_abs (e.1 - d.1)]

end StableCascade.Jump

end

end OAI.MathematicalPhysics.NavierStokes
