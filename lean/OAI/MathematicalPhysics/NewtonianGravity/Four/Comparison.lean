module

public import OAI.MathematicalPhysics.NewtonianGravity.EndLawDefs
public import OAI.MathematicalPhysics.NewtonianGravity.One.Specs
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Four.Measure
import OAI.MathematicalPhysics.NewtonianGravity.Normalization
import OAI.MathematicalPhysics.NewtonianGravity.MainBasic
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Four.Threshold
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic

/-!
# Exact lists and membership (Paper IV §11)

`Lists` is the theorem on constant- and log-factor estimates.
Use a `Request` with one or both ends (positive number of designations,
injective `index`). Choose the anomalous kinds `.super` or `.expl`, available
in the sense that the interior intervals in §1 are nonempty (we state
this as nonemptiness of their product, the target region). With
`logs = false`, `Growth` is (11.1); with `logs = true`, (11.2).
See `growth_iff_factors`, `growth_iff_law`, `Growth.powers`.

As elsewhere in this paper we assume `Setup`, in particular normalized
masses; the volume settings are given by `Level`. Computability is in
the volume oracle, on vectors of reals with sup metric; `EffS o 1` here
is ∃ index with a co-c.e. condition. The result mentioned in §1 uses
one designation in the unconditioned lab experiment, so the oracle
is just the mass oracle; see `Lists.for_experiment`.

`lists` proves `Lists` using finite-time effectiveness, Paper I exclusions
and realization, and the normalization and effective-chart results.
We start with the abstract list argument. It follows the manuscript,
except that we look for majorities without using tape cylinders
(details below). Then we build the closed tests, using a variant with
hypothetical deadlines instead of lagged diameters. Finally apply the
list argument to these tests after normalization, noting invariance.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Comparison

open Set Filter MeasureTheory Asymptotics
open scoped ENNReal Topology

@[expose] public section

/-- The conclusions of "Exact lists and membership". `A` is the set in `I`
of the targets meeting our positive-volume requirement. -/
structure Exact (o : Oracle) {Y : Type} [Rep Y] [TopologicalSpace Y] (I A : Set Y) : Prop where
  /-- Exact list, repetitions allowed. -/
  lists : ∃ z : ℕ → Y, Comp o z ∧ range z = A
  /-- Computable omissions in every open. -/
  omission : ∀ U ⊆ I, IsOpen U → U.Nonempty → ∃ y ∈ U, Comp o y ∧ y ∉ A
  /-- Membership along computable sequences is Σ⁰₂. -/
  mem : ∀ y : ℕ → Y, Comp o y → EffS o 1 (fun i => y i ∈ A)
  /-- Every Σ⁰₂ set occurs, in every open set. -/
  encode : ∀ U ⊆ I, IsOpen U → U.Nonempty → ∀ p : ℕ → Prop, EffS o 1 p →
    ∃ y : ℕ → Y, Comp o y ∧ (∀ i, y i ∈ U) ∧ ∀ i, y i ∈ A ↔ p i

variable {N d : ℕ} (m : Mass (Fin N)) (s : Side)

def factor (logs : Bool) (w : ℝ) : ℝ :=
  if logs then Real.log w else 1

/-- Bound on the error in log D. With `logs = false` the error is `O(1)`
(comparison to the power law on both sides); with `logs = true` we allow
`O(log (log r))`. Here `r` is the end scale: time or inverse remaining time. -/
def Growth (logs : Bool) (x : ℝ) (z : Phase (Fin N) d) : Prop :=
  (fun t => Real.log (m.endDiam s z t) - x * Real.log (m.endScale s z t))
    =O[(m.vf d).endFilter s z]
    (fun t => factor logs (Real.log (m.endScale s z t)))

def event (k : Kind) (logs : Bool) (x : ℝ) : Set (Phase (Fin N) d) :=
  {z | k.Has m s z ∧ Growth m s logs x z}

/-- Request the comparison on one or both ends (`index` injective). -/
structure Request (n : ℕ) where
  index : Fin n → Side
  kind : Fin n → Kind
  logs : Bool

variable {n : ℕ}

def Request.region (p : Request n) (N d : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ (p.kind i).interior N d}

def Request.outcome (p : Request n) (x : Fin n → ℝ) : Set (Phase (Fin N) d) :=
  {z | ∀ i, z ∈ event m (p.index i) (p.kind i) p.logs (x i)}

def Lists : Prop :=
  ∀ {N d n : ℕ} {m : Mass (Fin N)}, Setup m d →
    ∀ (l : Level d) (p : Request n), 0 < n → Function.Injective p.index →
    (p.region N d).Nonempty →
    (∀ x ∈ p.region N d, MeasurableSet (p.outcome (d := d) m x)) ∧
    Exact (volumeOracle m l) (p.region N d)
      {x ∈ p.region N d | 0 < m.vol l (p.outcome m x)}

end

/-!
## Generic exact lists via closed tests

Suppose we have a uniform family of tests: passing is effectively closed
in the candidate (a point in an effectively open set `I`) and the experimental input.
Each pair of distinct candidates cannot both pass the same test except on a null set.
We want to list the attainable candidates: those with positive probability on at
least one test; we assume they include the points in `I` of a given dense family,
in our application the rational vectors.

With a computable probability law on inputs, the probability of admitting
a candidate in a given compact box (here a closed ball) is upper semicomputable.
Following §11, use this to find candidates that pass on a majority; detect
refutations and substitute nearby rational candidates. We look for majorities
*among the inputs admitting a candidate in the box*, avoiding tape cylinders.
Every attainable candidate passes on one such majority for sufficiently
small boxes around it, so we get everything. See `exact_of_tests`, which gives
also the membership results (diagonalizing against the list to encode
Σ⁰₂ sets as in §11).
-/

section Generic
open Metric

variable {o : Oracle} {Y : Type}

/-! ### Nested boxes -/

variable {D : Type}

/-- A box specified by a center code and index of radius. -/
abbrev Box (D : Type) := D × ℕ
abbrev r (b : Box D) : ℝ := 1 / (b.2 + 1)
lemma pos (b : Box D) : 0 < r b := by unfold r; positivity

variable [MetricSpace Y] {c : D → Y}

abbrev box (c : D → Y) (b : Box D) := closedBall (c b.1) (r b)

def Step (c : D → Y) (a b : Box D) :=
  r b + dist (c b.1) (c a.1) < r a

lemma stay (c : D → Y) (a : Box D) : ∃ b, Step c a b ∧ b.1 = a.1 := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (pos a)
  exact ⟨(a.1, k), by simpa [Step, r] using hk, rfl⟩

lemma choose_box (dense : DenseRange c) (x : Y) {S : Set (Y × ℝ)} (h : S ∈ 𝓝 (x, 0)) :
    ∃ b, (c b.1, r b) ∈ S ∧ dist x (c b.1) < r b / 2 := by
  obtain ⟨ε, he, hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
  obtain ⟨d, hd⟩ := dense.exists_dist_lt x (by positivity : 0 < (1 / ((k : ℝ) + 1)) / 2)
  let b := (d, k)
  refine ⟨b, hs ?_, hd⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · rw [dist_comm]
    exact hd.trans ((half_lt_self (pos b)).trans hk)
  · rwa [dist_zero_right, Real.norm_of_nonneg (pos b).le]

lemma step_nhds (a : Box D) (x : Y) (hx : dist x (c a.1) < r a) :
    {w : Y × ℝ | w.2 + dist w.1 (c a.1) < r a} ∈ 𝓝 (x, 0) :=
  (isOpen_lt (continuous_snd.add (continuous_fst.dist continuous_const))
    continuous_const).mem_nhds ((zero_add _).trans_lt hx)

lemma avoid [∀ x : Y, (𝓝[≠] x).NeBot]
    (dense : DenseRange c) (a : Box D) (z : Y) :
    ∃ b, Step c a b ∧ r b < dist z (c b.1) := by
  obtain ⟨x, hx, ne⟩ : ∃ x, dist x (c a.1) < r a ∧ x ≠ z := by
    rcases eq_or_ne (c a.1) z with rfl | h
    · exact (show ∀ᶠ x in 𝓝[≠] (c a.1), _ from
        inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (pos a)))
          self_mem_nhdsWithin).exists
    · exact ⟨_, mem_ball_self (pos a), h⟩
  have nh : {w : Y × ℝ | w.2 < dist z w.1} ∈ 𝓝 (x, 0) :=
    (isOpen_lt continuous_snd (continuous_const.dist continuous_fst)).mem_nhds
      (dist_pos.mpr ne.symm)
  obtain ⟨b, ⟨hs, he⟩, -⟩ := choose_box dense x (inter_mem (step_nhds a x hx) nh)
  exact ⟨b, hs, he⟩

variable [Rep D]

@[local effective]
lemma comp_r : Comp o (r (D := D)) := by
  unfold r
  effective
  exact fun _ => by positivity

variable [Disc D] [Rep Y] [EffMetric Y] [ProperSpace Y]

/-- Compute points in nested boxes by a semidecidable rule. Assume the rule
always allows a move to a smaller box inside the current one.
This works uniformly (parameter `i`). -/
lemma chain
    (hc : Comp o c) {B : ℕ → Box D} (cb : Comp o B)
    (play : ℕ → ℕ → Box D → Box D → Prop)
    (cp : Comp o play)
    (hp : ∀ i n a, ∃ b, Step c a b ∧ play i n a b) :
    ∃ y : ℕ → Y, Comp o y ∧
      ∀ i, ∃ s : ℕ → Box D, s 0 = B i ∧
        (∀ n, play i n (s n) (s (n + 1))) ∧
        (∀ x, (∀ n, x ∈ box c (s n)) ↔ x = y i) ∧
        ((∀ᶠ n in atTop, (s (n + 1)).1 = (s n).1) → y i ∈ range c) := by
  have t : Comp o (fun (w : ℕ × ℕ × Box D) b =>
      Step c w.2.2 b ∧ play w.1 w.2.1 w.2.2 b) := by
    unfold Step; effective
  obtain ⟨f, cf, hf⟩ := t.search (fun _ => hp ..)
  let s (i : ℕ) := Nat.rec (motive := fun _ => Box D) (B i) (fun n a => f (i, n, a))
  have cs : Comp o s := by unfold s; effective
  have h i n : Step c (s i n) (s i (n + 1)) := (hf _).1
  have shrink i : Tendsto (fun n => r (s i n)) atTop (𝓝 0) := by
    have : StrictMono (fun n => (s i n).2) := by
      refine strictMono_nat_of_lt_succ (fun n => lt_of_not_ge fun hn => (h i n).not_ge ?_)
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans (le_add_of_nonneg_right dist_nonneg)
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp this.tendsto_atTop
  have sol i : ∃ y, ∀ n, y ∈ box c (s i n) := by
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => box c (s i n)) (fun n => closedBall_subset_closedBall' (h i n).le)
      (fun n => ⟨_, mem_closedBall_self (pos _).le⟩) (isCompact_closedBall ..)
      (fun _ => isClosed_closedBall)
    exact ⟨y, mem_iInter.mp hy⟩
  choose y hy using sol
  have limit i x (hx : ∀ n, x ∈ box c (s i n)) :
      Tendsto (fun n => c (s i n).1) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm ..).trans_le (hx n)) (shrink i)
  refine ⟨y, ?_, fun i => ⟨s i, rfl, fun n => (hf (i, n, s i n)).2, fun x => ⟨fun hx =>
    tendsto_nhds_unique (limit _ _ hx) (limit _ _ (hy i)), by rintro rfl; exact hy i⟩, ?_⟩⟩
  · exact Comp.of_approx (s := fun i n => c (s i n).1) (e := fun i n => r (s i n))
      (by effective) (by effective) hy fun i _ he =>
        ((shrink i).eventually (gt_mem_nhds he)).exists
  · rw [eventually_atTop]
    rintro ⟨k, hk⟩
    refine ⟨(s i k).1, tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (limit _ _ (hy i))⟩
    filter_upwards [eventually_ge_atTop k] with n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rwa [hk n hn]

/-- Compute a singleton from negative information, defaulting to a point
of the dense family if there's no such point. The singleton, if nonempty,
is assumed in a given box (even at half radius). -/
lemma select (hc : Comp o c) (dense : DenseRange c)
    {B : ℕ → Box D} (cb : Comp o B)
    (K : ℕ → Set Y)
    (ck : Comp o (fun i (p : Y → Prop) => ∀ x ∈ K i, p x))
    (small : ∀ i, K i ⊆ closedBall (c (B i).1) (r (B i) / 2))
    (hu : ∀ i, (K i).Subsingleton) :
    ∃ y : ℕ → Y, Comp o y ∧
      ∀ i, y i ∈ box c (B i) ∧ (∀ x ∈ K i, x = y i) ∧ (y i ∈ K i ∨ y i ∈ range c) := by
  let all i (p : Y → Prop) := ∀ x ∈ K i, p x
  change Comp o all at ck
  have empty : Comp o (fun i => all i (fun _ => False)) := by effective
  obtain ⟨t, ct, ht⟩ := empty.split
  -- Search for a refinement preserving the candidate. We only require
  -- this for candidates still in the half-radius ball, so the search
  -- is total. Freeze the center upon certifying emptiness.
  let play i n (a b : Box D) :=
    (b.1 = a.1 ∨ ∀ k < n, t i k = false) ∧
    all i (fun x => r a / 2 < dist x (c a.1) ∨ dist x (c b.1) < r b / 2)
  have cp : Comp o play := by
    unfold play
    effective <;> exact fun _ => two_ne_zero
  have hp i n a : ∃ b, Step c a b ∧ play i n a b := by
    by_cases h : ∀ x ∈ K i, r a / 2 < dist x (c a.1)
    · obtain ⟨b, hs, he⟩ := stay c a
      exact ⟨b, hs, Or.inl he, fun x hx => Or.inl (h x hx)⟩
    push Not at h
    obtain ⟨x, hx, hle⟩ := h
    obtain ⟨b, hs, hin⟩ := choose_box dense x
      (step_nhds a x (hle.trans_lt (half_lt_self (pos a))))
    refine ⟨b, hs, Or.inr (fun k _ => Bool.eq_false_iff.mpr fun hk =>
      (ht i).mpr ⟨k, hk⟩ x hx), fun z hz => ?_⟩
    obtain rfl := hu i hx hz
    exact Or.inr hin
  obtain ⟨y, cy, hy⟩ := chain hc cb play cp hp
  refine ⟨y, cy, fun i => ?_⟩
  obtain ⟨s, s0, step, out, fallback⟩ := hy i
  have hit x (hx : x ∈ K i) : x = y i := by
    refine (out x).mp fun n => le_trans ?_ (half_lt_self (pos _)).le
    induction n with
    | zero => rw [s0]; exact small i hx
    | succ n ih => exact ((step n).2 x hx |>.resolve_left ih.not_gt).le
  refine ⟨s0 ▸ (out _).mpr rfl 0, hit, ?_⟩
  by_cases h : (K i).Nonempty
  · obtain ⟨x, hx⟩ := h
    exact Or.inl (hit x hx ▸ hx)
  obtain ⟨k, hk⟩ := (ht i).mp fun x hx => h ⟨x, hx⟩
  refine Or.inr (fallback ((eventually_gt_atTop k).mono fun n hn => ?_))
  exact (step n).1.resolve_right fun h => Bool.eq_false_iff.mp (h k hn) hk

/-! ### Encoding via diagonalization -/

/-- The membership results follow from having an exact list. -/
lemma exact_of_lists [∀ x : Y, (𝓝[≠] x).NeBot]
    (hc : Comp o c) (dense : DenseRange c)
    {I A : Set Y} (rat : range c ∩ I ⊆ A)
    (lists : ∃ z : ℕ → Y, Comp o z ∧ range z = A) : Exact o I A := by
  obtain ⟨z, cz, rfl⟩ := lists
  -- Encode by diagonalizing against the list: avoiding a point z(j)
  -- when the enumeration of refuted prefixes first outputs j,
  -- keeping our center fixed in the other steps.
  have enc : ∀ U ⊆ I, IsOpen U → U.Nonempty → ∀ p : ℕ → Prop, EffS o 1 p →
      ∃ y : ℕ → Y, Comp o y ∧ (∀ i, y i ∈ U) ∧ ∀ i, y i ∈ range z ↔ p i := by
    intro U sub ho hn p hp
    obtain ⟨d, hd⟩ := dense.exists_mem_open ho hn
    obtain ⟨ε, he, hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hd)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
    -- Enumerate through list index j upon refuting every witness below j.
    obtain ⟨refute, cr, witness⟩ := effS_succ'.mp hp
    rw [effS_zero] at cr
    have ct : Comp o (fun i j => ∀ k < j, refute (i, k)) := by effective
    obtain ⟨f, cf, hf, surj⟩ := ct.enumerate fun _ => ⟨0, by simp⟩
    let old i n := ∃ m < n, f i m = f i n
    let play i n (a b : Box D) :=
      if old i n
      then b.1 = a.1
      else r b < dist (z (f i n)) (c b.1)
    have cp : Comp o play := by unfold play old; effective
    have legal i n a : ∃ b, Step c a b ∧ play i n a b := by
      by_cases h : old i n <;> simp only [play, h, ite_true, ite_false]
      · exact stay c a
      · exact avoid dense a _
    obtain ⟨y, cy, hy⟩ := chain hc (B := fun _ => (d, k)) (by effective) play cp legal
    have inU i : y i ∈ U := by
      obtain ⟨s, s0, -, out, -⟩ := hy i
      exact hs (closedBall_subset_ball hk ((s0 ▸ (out _).mpr rfl 0) : y i ∈ box c (d, k)))
    refine ⟨y, cy, inU, fun i => ?_⟩
    obtain ⟨s, -, step, out, fallback⟩ := hy i
    rw [witness]
    constructor
    · -- If the limit is listed we can't refute every witness,
      -- else we would have steered away from that entry.
      rintro ⟨j, eq⟩
      by_contra! h
      have e := surj i j (fun k _ => h k)
      have this := Nat.find_spec e
      have gap := step (Nat.find e)
      have new : ¬ old i (Nat.find e) := by
        unfold old
        rw [this]
        exact fun ⟨_, hm, h⟩ => Nat.find_min e hm h
      simp only [play, ite_eq_right new, this] at gap
      exact gap.not_ge ((out _).mpr eq _)
    · -- If there is a good witness j₀, the diagonalizing
      -- steps eventually cease.
      rintro ⟨j₀, h⟩
      have few : (range (f i)).Finite := (finite_Iic j₀).subset (by
        rintro _ ⟨n, rfl⟩
        exact le_of_not_gt fun gt => h (hf _ n _ gt))
      have early : ∀ᶠ n in atTop, ∀ j ∈ range (f i), ∃ m < n, f i m = j :=
        (eventually_all_finite few).mpr (by
          rintro _ ⟨m, rfl⟩
          exact (eventually_gt_atTop m).mono fun _ hn => ⟨m, hn, rfl⟩)
      refine rat ⟨fallback (early.mono fun n hn => ?_), sub (inU i)⟩
      have : old i n := hn _ ⟨_, rfl⟩
      simpa only [play, ite_eq_left this] using step n
  -- Omissions: encode the empty set. For the membership upper bound,
  -- use that being exactly a given list entry is Π⁰₁.
  refine ⟨⟨z, cz, rfl⟩, ?_, ?_, enc⟩
  · intro U hs ho hn
    obtain ⟨y, cy, hy, out⟩ := enc U hs ho hn (fun _ => False)
      ⟨fun _ => True, effS_zero.mpr (by effective), by simp⟩
    exact ⟨y 0, hy _, by effective, (out 0).mp⟩
  · intro y cy
    exact ⟨fun w => 0 < dist (z w.2) (y w.1),
      effS_zero.mpr (by effective), by simp [dist_pos]⟩

/-! ### Candidates from closed tests -/

variable {ι X : Type} [Rep ι] [Disc ι]

variable [∀ x : Y, (𝓝[≠] x).NeBot] [Based Y] [TopRep Y] [EffProper Y]
  {I A : Set Y}

/-- There is a co-c.e. candidate predicate per index,
and an effectively open collection per index of valid closed balls.
A valid ball is in `I`, and in it there is at most one candidate,
which must be in `A`. Each element of `A` is such a candidate
for a zero-radius valid ball, thus also for small balls. -/
lemma exact_of_requests
    (hc : Comp o c) (dense : DenseRange c)
    (rat : range c ∩ I ⊆ A) (hne : A.Nonempty)
    (candidate : ι → Set Y) (cc : Comp o (fun i x => x ∉ candidate i))
    (valid : ι → Y → ℝ → Prop) (cv : Comp o valid)
    (good : ∀ i y r, valid i y r →
      closedBall y r ⊆ I ∧
      (closedBall y r ∩ candidate i).Subsingleton ∧
      closedBall y r ∩ candidate i ⊆ A)
    (cover : ∀ x ∈ A, ∃ i, valid i x 0 ∧ x ∈ candidate i) :
    Exact o I A := by
  let P (w : ι × Box D) := valid w.1 (c w.2.1) (r w.2)
  let half (b : Box D) := closedBall (c b.1) (r b / 2)
  have capture x (hx : x ∈ A) : ∃ w, P w ∧ x ∈ half w.2 ∩ candidate w.1 := by
    obtain ⟨i, hv, h⟩ := cover x hx
    have : Comp o (fun p : Y × ℝ => valid i p.1 p.2) := by effective
    obtain ⟨b, hb, hx⟩ := choose_box dense x (this.isOpen_pred.mem_nhds hv)
    exact ⟨(i, b), hb, hx.le, h⟩
  obtain ⟨q, hq, -⟩ := capture _ hne.some_mem
  have cp : Comp o P := by unfold P; effective
  obtain ⟨w, cw, hw, surj⟩ := cp.enumerate' ⟨q, hq⟩
  have g n := good _ _ _ (hw n)
  let K n := half (w n).2 ∩ candidate (w n).1
  have sub n : K n ⊆ box c (w n).2 ∩ candidate (w n).1 :=
    inter_subset_inter_left _ (closedBall_subset_closedBall (half_lt_self (pos _)).le)
  have ck : Comp o (fun n (p : Y → Prop) => ∀ x ∈ K n, p x) := by
    simp only [K, half, mem_inter_iff, and_imp]
    have split x i (p : Y → Prop) : (x ∈ candidate i → p x) = (x ∉ candidate i ∨ p x) :=
      propext imp_iff_not_or
    simp_rw [split]
    effective
    exact fun _ => two_ne_zero
  obtain ⟨y, cy, hy⟩ := select hc dense (B := fun n => (w n).2)
    (by effective) K ck (fun _ => inter_subset_left) (fun n => (g n).2.1.anti (sub n))
  refine exact_of_lists hc dense rat ⟨y, cy, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨n, rfl⟩
    rcases (hy n).2.2 with h | h
    · exact (g n).2.2 (sub n h)
    · exact rat ⟨h, (g n).1 (hy n).1⟩
  · intro x hx
    obtain ⟨q, hq, h⟩ := capture x hx
    obtain ⟨n, rfl⟩ := surj q hq
    exact ⟨n, ((hy n).2.1 x h).symm⟩

variable [Rep X] [MeasurableSpace X] [TopologicalSpace X] [TopRep X]
  [OpensMeasurableSpace X] [Based X]
  {μ : Measure X} [IsProbabilityMeasure μ]

lemma exact_of_tests (cμ : Comp o μ) (cI : Comp o I) (hne : I.Nonempty)
    (hc : Comp o c) (dense : DenseRange c)
    (event : Y → Set X)
    (test : ι → Y → X → Prop) (ct : Comp o (fun i x z => ¬test i x z))
    {G : Set X} (mG : MeasurableSet G) (full : ∀ᵐ z ∂μ, z ∈ G)
    (hg : ∀ x ∈ I, ∀ z, z ∈ event x ↔ z ∈ G ∧ ∃ i, test i x z)
    (hu : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ event x, z ∈ event y → x = y)
    (rat : ∀ d, c d ∈ I → 0 < μ (event (c d))) :
    (∀ x ∈ I, MeasurableSet (event x)) ∧ Exact o I {x ∈ I | 0 < μ (event x)} := by
  let prob i x := μ.real {z | test i x z}
  have : Countable ι := Disc.encode_injective.countable
  have meas i x : MeasurableSet {z | test i x z} := by
    have c : Comp o (fun p : Y × X => ¬test i p.1 p.2) := by effective
    exact (isOpen_compl_iff.mp (c.isOpen_pred.preimage
      (continuous_const.prodMk continuous_id))).measurableSet
  constructor
  · intro x hx
    have e : event x = G ∩ ⋃ i, {z | test i x z} := Set.ext fun z =>
      (hg x hx z).trans (and_congr Iff.rfl mem_iUnion.symm)
    rw [e]
    exact mG.inter (MeasurableSet.iUnion fun i => meas i x)
  have ae x (hx : x ∈ I) : ∀ᵐ z ∂μ, z ∈ event x ↔ ∃ i, test i x z :=
    full.mono fun z hz => (hg _ hx z).trans (and_iff_right hz)
  have eq x (hx : x ∈ I) : (⋃ i, {z | test i x z}) =ᵐ[μ] event x := by
    filter_upwards [ae x hx] with z hz
    exact propext (mem_iUnion.trans hz.symm)
  have pos x (hx : x ∈ I) : 0 < μ (event x) ↔ ∃ i, 0 < prob i x := by
    rw [← measure_congr (eq x hx), pos_iff_ne_zero, Ne, measure_iUnion_null_iff, not_forall]
    exact exists_congr fun _ =>
      (measureReal_eq_zero_iff (measure_ne_top _ _)).not.symm.trans (lt_iff_le_and_ne'.trans
        (and_iff_right measureReal_nonneg)).symm
  -- Request a majority: probability ≥ q among total probability < 2q,
  -- counting inputs admitting some candidate in the box.
  let candidate (w : ι × ℚ) := {x | (w.2 : ℝ) ≤ prob w.1 x}
  let score i y r := μ.real {z | ∃ x ∈ closedBall y r, test i x z}
  let valid (w : ι × ℚ) y r :=
    (∀ x ∈ closedBall y r, x ∈ I) ∧ 0 < (w.2 : ℝ) ∧ score w.1 y r < 2 * w.2
  refine exact_of_requests hc dense ?_ ?_ candidate ?_ valid ?_ ?_ ?_
  · rintro _ ⟨⟨d, rfl⟩, h⟩
    exact ⟨h, rat _ h⟩
  · obtain ⟨d, h⟩ := dense.exists_mem_open cI.isOpen hne
    exact ⟨_, h, rat _ h⟩
  · have : Comp o (fun i x => upper (prob i x)) := by
      apply Comp.curry
      exact cμ.upper_measureReal ct.uncurry
    simp only [candidate, mem_ofPred_eq, not_le]
    effective
  · have : Comp o (fun i x r => upper (score i x r)) := by
      apply Comp.curry
      apply Comp.curry
      apply cμ.upper_measureReal
      change Comp o (fun (v : (ι × Y) × ℝ) z =>
        ¬∃ x ∈ closedBall v.1.2 v.2, test v.1.1 x z)
      push Not
      effective
    unfold valid
    effective
  · -- No two candidates can be majorities in this box.
    rintro ⟨i, q⟩ a b ⟨sub, hq, too⟩
    refine ⟨fun _ h => sub _ h, ?_, ?_⟩
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
      have xI := sub _ hx
      have yI := sub _ hy
      by_contra hn
      have hd : AEDisjoint μ {z | test i x z} {z | test i y z} := by
        rw [AEDisjoint, ← compl_mem_ae_iff]
        filter_upwards [ae x xI, ae y yI] with z hx hy
        exact fun h => hn (hu x xI y yI z (hx.mpr ⟨i, h.1⟩) (hy.mpr ⟨i, h.2⟩))
      apply too.not_ge
      rw [two_mul]
      refine (add_le_add (show (q : ℝ) ≤ prob i x from hx')
        (show (q : ℝ) ≤ prob i y from hy')).trans ?_
      unfold prob
      rw [← measureReal_union₀ (meas i y).nullMeasurableSet hd]
      exact measureReal_mono (union_subset (fun _ h => ⟨x, hx, h⟩) (fun _ h => ⟨y, hy, h⟩))
    · rintro x ⟨hx, hc⟩
      have h := sub _ hx
      exact ⟨h, (pos x h).mpr ⟨i, hq.trans_le hc⟩⟩
  · rintro x ⟨hx, hp⟩
    obtain ⟨i, hi⟩ := (pos x hx).mp hp
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (half_lt_self hi)
    have : score i x 0 = prob i x := by simp [score, prob]
    exact ⟨(i, q), ⟨by simpa, (half_pos hi).trans hq,
      this.trans_lt (by linarith only [hq])⟩, hq'.le⟩

end Generic

variable {N d : ℕ} {m : Mass (Fin N)} {σ : Side} {k : Kind} {logs : Bool} {x : ℝ}
  {z : Phase (Fin N) d}

/-! ## Basic implications -/

public lemma Growth.powers (h : Growth m σ logs x z) :
    m.lowerPower σ z = x ∧ m.upperPower σ z = x := by
  have he := Real.tendsto_log_atTop.comp (m.endScale_tendsto σ z)
  have little : factor logs =o[atTop] id := by
    cases logs
    · exact isLittleO_const_id_atTop 1
    · exact Real.isLittleO_log_id_atTop
  have t : Tendsto (m.power σ z) ((m.vf d).endFilter σ z) (𝓝 x) := by
    have h' := (IsBigO.trans_isLittleO h (little.comp_tendsto he)).tendsto_div_nhds_zero.add_const x
    rw [zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [he.eventually (eventually_gt_atTop 0)] with u hu
    rw [Function.comp_apply] at hu
    dsimp only [Function.comp_apply, id_eq, Mass.power]
    rw [sub_div, mul_div_cancel_right₀ x hu.ne', sub_add_cancel]
  have := EReal.tendsto_coe.mpr t
  exact ⟨this.liminf_eq, this.limsup_eq⟩

lemma factor_const (b : Bool) (c : ℝ) : (fun _ => c) =O[atTop] factor b := by
  cases b
  · exact isBigO_const_const _ one_ne_zero _
  · exact ((isLittleO_const_id_atTop c).comp_tendsto Real.tendsto_log_atTop).isBigO

public lemma Growth.weaken (h : Growth m σ false x z) (b : Bool) : Growth m σ b x z :=
  IsBigO.trans h ((factor_const b 1).comp_tendsto
    (Real.tendsto_log_atTop.comp (m.endScale_tendsto σ z)))

@[expose] public def allowance (logs : Bool) (C r : ℝ) : ℝ :=
  if logs then Real.log r ^ C else Real.exp C

/-- Equivalently the two positive quantities agree up to factors:
constants or fixed powers of the logarithm as in §1. -/
public lemma growth_iff_factors [Nontrivial (Fin N)] (hz : z ∈ ordinary) :
    Growth m σ logs x z ↔ ∃ C, ∀ᶠ t in (m.vf d).endFilter σ z,
      let r := m.endScale σ z t
      let f := allowance logs C r
      ‖m.endDiam σ z t‖ ≤ f * ‖r ^ x‖ ∧ ‖r ^ x‖ ≤ f * ‖m.endDiam σ z t‖ := by
  rw [Growth, isBigO_iff]
  refine exists_congr fun C => eventually_congr ?_
  have r := m.endScale_tendsto σ z
  filter_upwards [(m.vf d).eventually_time_mem_times σ hz,
    r.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp r).eventually (eventually_ge_atTop 1)]
    with t ht hr hlog
  rw [Function.comp_apply] at hlog
  have hd : 0 < m.endDiam σ z t := diameter_pos ((m.vf d).flow_mem ht.2)
  have hp := Real.rpow_pos_of_pos hr x
  have hl := zero_lt_one.trans_le hlog
  have pos : 0 < allowance logs C (m.endScale σ z t) := by
    unfold allowance
    split <;> positivity
  have value : Real.log (allowance logs C (m.endScale σ z t)) =
      C * ‖factor logs (Real.log (m.endScale σ z t))‖ := by
    unfold allowance factor
    split
    · rw [Real.log_rpow hl, Real.norm_of_nonneg (Real.log_nonneg hlog)]
    · simp
  dsimp only
  rw [Real.norm_eq_abs, abs_sub_le_iff, Real.norm_of_nonneg hd.le,
    Real.norm_of_nonneg hp.le, ← Real.log_le_log_iff hd (mul_pos pos hp),
    ← Real.log_le_log_iff hp (mul_pos pos hd),
    Real.log_mul pos.ne' hp.ne', Real.log_mul pos.ne' hd.ne', value, Real.log_rpow hr,
    sub_le_iff_le_add, sub_le_iff_le_add]

/-- Bridge to the formulation of comparable growth in `GoalLaw`. -/
public lemma growth_iff_law [Nontrivial (Fin N)] (hz : z ∈ ordinary) :
    Growth m σ false x z ↔ (One.Law.finite x x).Holds m σ z := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := (growth_iff_factors hz).mp h
    exact ⟨h.powers.1, h.powers.2, fun _ =>
      ⟨IsBigO.of_bound (Real.exp C) (hC.mono fun _ h => h.1),
       IsBigO.of_bound (Real.exp C) (hC.mono fun _ h => h.2)⟩⟩
  · intro h
    have ht := h.2.2 rfl
    obtain ⟨a, ha, hA⟩ := isBigO_iff'.mp ht.isBigO
    obtain ⟨b, -, hB⟩ := isBigO_iff'.mp ht.isBigO_symm
    refine (growth_iff_factors hz).mpr ⟨Real.log (max a b), ?_⟩
    filter_upwards [hA, hB] with t hA hB
    simp only [allowance, Bool.false_eq_true, ite_false,
      Real.exp_log (ha.trans_le (le_max_left a b))]
    exact ⟨hA.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)),
      hB.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩

/-!
## Tests on trajectories

Pass if the proposed bound holds using a hypothetical deadline,
to be varied in a compact set. A deadline earlier than the lifetime
can be falsified by observing existence, and one later than an explosion
will fail the bound eventually. Thus, on the conull set of classified
trajectories, passing forces an accurate deadline; a superhyperbolic
target is handled the same way with a deadline of infinity.
To avoid special treatment of an initial segment, specify a late
starting point with a certificate of survival.
-/

abbrev lifetime (m : Mass (Fin N)) (σ : Side) (z : Phase (Fin N) d) := (m.vf d).life σ z

/-- Hypothetical deadline (with the real parameter redundant in the complete case). -/
def deadline (k : Kind) (T : ℝ) : ℝ≥0∞ :=
  if k = .expl then ENNReal.ofReal T else ⊤

def scale (k : Kind) (T t : ℝ) : ℝ :=
  if k = .expl then (T - t)⁻¹ else t

def cost (logs : Bool) (w : ℝ) :=
  ‖factor logs (max 1 w)‖

/-- Test of the proposed bound with a hypothetical deadline. Used in conjunction
with a certification of survival at the chosen late starting point q. -/
def Test (m : Mass (Fin N)) (σ : Side) (k : Kind) (logs : Bool)
    (q : ℚ) (C : ℕ) (x : ℝ) (z : Phase (Fin N) d) (T : ℝ) :=
  lifetime m σ z ≤ deadline k T ∧
    ∀ t, ((q : ℝ) < t ∧ Live (lifetime m σ z) t ∧ Live (deadline k T) t) →
      ‖Real.log (m.endDiam σ z t) - x * Real.log (scale k T t)‖ ≤
        C * cost logs (Real.log (scale k T t))

variable {T t : ℝ} {q : ℚ} {C : ℕ}

lemma scale_pos (h : Live (deadline k T) t) : 0 < scale k T t := by
  unfold scale
  split
  · rename_i hk
    have ht : t < T := lt_of_not_ge fun hge =>
      h.2.not_ge (by simpa [deadline, hk] using ENNReal.ofReal_le_ofReal hge)
    exact inv_pos.mpr (sub_pos.mpr ht)
  · exact h.1

lemma delta_ne (h : Live (deadline .expl T) t) : T - t ≠ 0 :=
  (inv_pos.mp (scale_pos h)).ne'

lemma continuous_scale (h : Live (deadline k T) t) :
    ContinuousAt (scale k T) t := by
  cases k
  · exact (continuousAt_const.sub continuousAt_id).inv₀ (delta_ne h)
  · exact continuousAt_id

lemma continuous_cost : Continuous (cost logs) := by
  cases logs
  · exact (continuous_const : Continuous (fun _ : ℝ => ‖(1 : ℝ)‖))
  · exact ((continuous_const.max continuous_id').log
      fun w => (zero_lt_one.trans_le (le_max_left 1 w)).ne').norm

lemma scale_eq (he : lifetime m σ z = deadline k T) (hT : 0 ≤ T) :
    scale k T = m.endScale σ z := by
  funext t
  unfold Mass.endScale
  change _ = if lifetime m σ z = _ then _ else ((lifetime m σ z).toReal - _)⁻¹
  rw [he]
  cases k <;> simp [scale, deadline, ENNReal.toReal_ofReal hT]

lemma cost_eq : ∀ᶠ t in endFilter (lifetime m σ z),
    cost logs (Real.log (m.endScale σ z t))
      = ‖factor logs (Real.log (m.endScale σ z t))‖ := by
  filter_upwards [(Real.tendsto_log_atTop.comp (m.endScale_tendsto σ z)).eventually
    (eventually_ge_atTop 1)] with t ht
  rw [Function.comp_apply] at ht
  rw [cost, max_eq_right ht]

lemma test_of_mem (h : z ∈ event m σ k logs x) :
    ∃ q C T, Live (lifetime m σ z) (q : ℚ) ∧ 0 ≤ T ∧ Test m σ k logs q C x z T := by
  obtain ⟨hend, hg⟩ := h
  have hz : z ∈ ordinary := hend.ordinary
  let T := (lifetime m σ z).toReal
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have he : lifetime m σ z = deadline k T := by
    cases k
    · exact (ENNReal.ofReal_toReal hend.2.1).symm
    · exact hend.2.1
  obtain ⟨c, hc⟩ := isBigO_iff.mp hg
  obtain ⟨C, hC⟩ := exists_nat_ge c
  have h : ∀ᶠ t in endFilter (lifetime m σ z),
      ‖Real.log (m.endDiam σ z t) - x * Real.log (scale k T t)‖ ≤
        C * cost logs (Real.log (scale k T t)) := by
    filter_upwards [hc, cost_eq (m := m) (z := z) (logs := logs)] with t ht heq
    rw [scale_eq he hT, heq]
    exact ht.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  obtain ⟨q, hq, h⟩ := (end_basis ((m.vf d).life_pos _ hz)).eventually_iff.mp h
  exact ⟨q, C, T, hq, hT, he.le, fun _ ht => h ⟨ht.2.1, ht.1⟩⟩

lemma mem_of_test (hx : x ∈ k.interior N d) (hz : m.Classified σ z)
    (hq : Live (lifetime m σ z) q) (hT : 0 ≤ T) (h : Test m σ k logs q C x z T) :
    z ∈ event m σ k logs x := by
  have hpos := bot_le.trans_lt hq.2
  have bound : ∀ᶠ t in endFilter (lifetime m σ z),
      ‖Real.log (m.endDiam σ z t) - x * Real.log (scale k T t)‖ ≤
        C * cost logs (Real.log (scale k T t)) := by
    exact (end_basis hpos).eventually_iff.mpr ⟨q, hq, fun t ht =>
      h.2 t ⟨ht.2, ht.1, ht.1.1, ht.1.2.trans_le h.1⟩⟩
  have he : lifetime m σ z = deadline k T := by
    -- A deadline strictly later than an explosion cannot work.
    by_contra hn
    have lt := h.1.lt_of_ne hn
    have hfin := (lt.trans_le le_top).ne
    have hex : m.Explosive σ z := by
      rcases hz with hn | hs | he
      · exact (hfin hn.2.1).elim
      · exact (hfin hs.2.1).elim
      · exact he
    have diverge : Tendsto (fun t => Real.log (m.endDiam σ z t))
        (endFilter (lifetime m σ z)) atTop := Real.tendsto_log_atTop.comp hex.2.2
    let s := (lifetime m σ z).toReal
    have hs : Live (deadline k T) s :=
      ⟨ENNReal.toReal_pos hpos.ne' hfin, (ENNReal.ofReal_toReal hfin).trans_lt lt⟩
    let g (t : ℝ) := C * cost logs (Real.log (scale k T t)) + x * Real.log (scale k T t)
    have cg : ContinuousAt g s := by
      have hl := (continuous_scale hs).log (scale_pos hs).ne'
      exact ((continuous_cost.continuousAt.comp hl).const_mul _).add (hl.const_mul _)
    have tg : Tendsto g (endFilter (lifetime m σ z)) (𝓝 (g s)) := by
      rw [endFilter_of_ne_top hfin]
      exact cg.continuousWithinAt
    obtain ⟨a, ha⟩ := exists_gt (g s)
    obtain ⟨t, b, lo, hi⟩ := (bound.and ((diverge.eventually (eventually_ge_atTop a)).and
      (tg.eventually (gt_mem_nhds ha)))).exists
    exact hi.not_ge (lo.trans (sub_le_iff_le_add.mp ((le_abs_self _).trans b)))
  have hg : Growth m σ logs x z := by
    refine IsBigO.of_bound C ?_
    filter_upwards [bound, cost_eq (m := m) (z := z) (logs := logs)] with t ht heq
    rwa [scale_eq he hT, heq] at ht
  refine ⟨?_, hg⟩
  have hz' : z ∈ ordinary := (m.vf d).life_pos_iff.mp hpos
  have hlt : (k.floor : EReal) < m.lowerPower σ z :=
    (EReal.coe_lt_coe_iff.mpr (Kind.floor_lt hx)).trans_eq hg.powers.1.symm
  cases k
  · exact Mass.explosive_of_zero_lt_lowerPower hz' (he.trans_lt ENNReal.ofReal_lt_top).ne hlt
  · exact Mass.super_of_one_lt_lowerPower hz' he hlt

/-! ## Effective rejection -/

section

variable {o : Oracle} {α : Type} [Rep α]

@[local effective]
lemma comp_deadline (k : Kind) : Comp o (deadline k) := by
  cases k
  · change Comp o (fun T => ENNReal.ofReal T)
    effective
  · change Comp o (fun _ : ℝ => (⊤ : ℝ≥0∞))
    effective

@[local effective]
lemma comp_w (k : Kind) {T t : α → ℝ} (cT : Comp o T) (ct : Comp o t)
    (h : ∀ a, Live (deadline k (T a)) (t a)) :
    Comp o (fun a => Real.log (scale k (T a) (t a))) := by
  have cp : Comp o (fun a => scale k (T a) (t a)) := by
    cases k
    · change Comp o (fun a => (T a - t a)⁻¹)
      effective
      exact fun a => delta_ne (h a)
    · exact ct
  effective
  exact fun a => (scale_pos (h a)).ne'

@[local effective]
lemma comp_cost (logs : Bool) : Comp o (cost logs) := by
  cases logs
  · change Comp o (fun _ : ℝ => ‖(1 : ℝ)‖)
    effective
  · change Comp o (fun w : ℝ => ‖Real.log (max 1 w)‖)
    effective
    exact fun _ => (zero_lt_one.trans_le (le_max_left ..)).ne'

@[local effective]
lemma comp_logD [Nontrivial (Fin N)] {z : α → Phase (Fin N) d} {t : α → ℝ}
    (cm : Comp o m) (cz : Comp o z) (ct : Comp o t)
    (h : ∀ a, Live (lifetime m σ (z a)) (t a)) :
    Comp o (fun a => Real.log (m.endDiam σ (z a) (t a))) := by
  have hs a : σ.time (t a) ∈ (m.vf d).times (z a) :=
    ((m.vf d).time_mem_times _ (h a).1.le).mpr (h a).2
  unfold Mass.endDiam
  effective
  · exact hs
  · exact fun a => (diameter_pos ((m.vf d).flow_mem (hs a))).ne'

lemma comp_not_test [Nontrivial (Fin N)] (cm : Comp o m) (k : Kind) (logs : Bool) :
    Comp o (fun q C x (z : Phase (Fin N) d) T => ¬Test m σ k logs q C x z T) := by
  simp only [Test, not_and_or, not_le, not_forall]
  unfold Live lifetime
  effective
  · exact fun a => a.2.2.2
  · exact fun a => a.2.2.1

abbrev Index := ℚ × ℕ × ℕ × ℕ

/-- The scalar closed tests: combine a starting certificate with existence
of a deadline in a compact interval passing the test. -/
lemma closed_tests [Nontrivial (Fin N)] (cm : Comp o m) (k : Kind) (logs : Bool) :
    ∃ p : Index → ℝ → Phase (Fin N) d → Prop,
      Comp o (fun i x z => ¬p i x z) ∧
      ∀ x ∈ k.interior N d, ∀ z,
        (z ∈ event m σ k logs x ↔ m.Classified σ z ∧ ∃ i, p i x z) := by
  have c : Comp o (fun (q : ℚ) (z : Phase (Fin N) d) => Live (lifetime m σ z) q) := by
    unfold Live lifetime
    effective
  obtain ⟨r, cr, hr⟩ := c.shrink
  let p (i : Index) x z :=
    ¬r i.1 i.2.1 z ∧
      ∃ T ∈ Icc 0 (i.2.2.2 : ℝ), Test m σ k logs i.1 i.2.2.1 x z T
  refine ⟨p, ?_, fun x hx z => ⟨?_, ?_⟩⟩
  · have ct := comp_not_test (d := d) (σ := σ) cm k logs
    simp only [p, not_and_or, not_not]
    simp only [not_exists, not_and]
    effective
  · intro h
    obtain ⟨q, C, T, hq, hT, ht⟩ := test_of_mem h
    obtain ⟨n, hn⟩ := (hr _ _).mp hq
    obtain ⟨H, hH⟩ := exists_nat_ge T
    have hz : m.Classified σ z := by
      cases k
      · exact .inr (.inr h.1)
      · exact .inr (.inl h.1)
    exact ⟨hz, (q, n, C, H), hn, T, ⟨hT, hH⟩, ht⟩
  · rintro ⟨hz, i, hn, T, hT, ht⟩
    exact mem_of_test hx hz ((hr _ _).mpr ⟨i.2.1, hn⟩) hT.1 ht

end

/-! ## Application -/

lemma enough (hne : (k.interior N d).Nonempty) : 3 ≤ N := by
  by_contra! h
  apply hne.ne_empty
  cases k
  · exact ite_eq_left (by omega : N < 6)
  · exact ite_eq_left (by omega : N < 5)

lemma comp_I {o : Oracle} : Comp o (k.interior N d) := by
  change Comp o (fun x => x ∈ k.interior N d)
  cases k <;> simp only [Kind.interior, One.explInterior, One.superInterior] <;>
    split_ifs <;> simp only [mem_empty_iff_false, mem_Ioi, mem_Ioo] <;> effective
  exact fun _ => by norm_num

lemma rational [Nontrivial (Fin N)] (q : ℚ) (hq : (q : ℝ) ∈ k.interior N d) :
    ∃ p : One.Prescription, p.Valid N d ∧
      ∀ z : Phase (Fin N) d, p.Holds m σ z → z ∈ event m σ k logs q := by
  have alg : IsAlgebraic ℚ (q : ℝ) := isAlgebraic_algebraMap q
  cases k
  · refine ⟨.explosive (.finite q q) (Ioi 0), ?_, fun _ h =>
      ⟨h.1, ((growth_iff_law h.1.1).mpr h.2.1).weaken _⟩⟩
    exact ⟨⟨hq, hq, le_rfl, Or.inl ⟨alg, alg⟩⟩, Subset.rfl, measurableSet_Ioi, by simp⟩
  · exact ⟨.super (.finite q q), ⟨hq, hq, le_rfl, Or.inl ⟨alg, alg⟩⟩,
      fun _ h => ⟨h.1, ((growth_iff_law h.1.1).mpr h.2).weaken _⟩⟩

variable {l : Level d} {o : Oracle} {n : ℕ} {p : Request n}

lemma rational_pos [Nontrivial (Fin N)] (R : One.RealizationAt m l)
    (inj : Function.Injective p.index)
    (q : Fin n → ℚ) (hq : (fun i => (q i : ℝ)) ∈ p.region N d) :
    0 < m.vol l (p.outcome m (fun i => q i)) := by
  choose f valid ok using fun i =>
    rational (m := m) (σ := p.index i) (logs := p.logs) (q i) (hq i)
  let g := Function.extend p.index f fun _ => One.Prescription.normal
  have vg s : (g s).Valid N d := by
    unfold g Function.extend
    split
    · exact valid _
    · trivial
  refine (bot_lt_top.trans_eq (R _ _ (vg .past) (vg .future)).symm).trans_le (measure_mono ?_)
  intro z hz i
  have goals (s : Side) : (g s).Holds m s z := by
    cases s
    · exact hz.2
    · exact hz.1
  exact ok i z ((show g (p.index i) = _ from inj.extend_apply ..) ▸ goals (p.index i))

def Good (m : Mass (Fin N)) (p : Request n) (o : Oracle)
    (μ : Measure (Phase (Fin N) d)) : Prop :=
  (∀ x ∈ p.region N d, MeasurableSet (p.outcome (d := d) m x)) ∧
  Exact o (p.region N d) {x ∈ p.region N d | 0 < μ (p.outcome m x)}

variable {μ ν : Measure (Phase (Fin N) d)}

lemma Good.change_measure (g : Good m p o μ)
    (h : ∀ x, MeasurableSet (p.outcome (d := d) m x) →
      (0 < ν (p.outcome m x) ↔ 0 < μ (p.outcome m x))) :
    Good m p o ν := by
  have eq : {x ∈ p.region N d | 0 < ν (p.outcome m x)} =
      {x ∈ p.region N d | 0 < μ (p.outcome m x)} :=
    Set.ext fun x => and_congr_right fun hx => h x (g.1 x hx)
  exact ⟨g.1, eq.symm ▸ g.2⟩

lemma pos_of_ac (h : μ ≪ ν) {s} (hs : 0 < μ s) : 0 < ν s :=
  pos_iff_ne_zero.mpr fun hn => hs.ne' (h hn)

lemma Good.equiv (g : Good m p o μ) (h : μ ≪ ν) (h' : ν ≪ μ) : Good m p o ν :=
  g.change_measure fun _ _ => ⟨pos_of_ac h', pos_of_ac h⟩

lemma good_of_comp [Nontrivial (Fin N)] [Nonempty (Fin n)]
    (X : One.ExclusionsAt m l) (R : One.RealizationAt m l)
    (inj : Function.Injective p.index) (hne : (p.region N d).Nonempty)
    [IsProbabilityMeasure μ]
    (cm : Comp o m) (cμ : Comp o μ) (h : μ ≪ m.vol l) (h' : m.vol l ≪ μ) :
    Good m p o (m.vol l) := by
  choose t ct ht using fun i =>
    closed_tests (d := d) (σ := p.index i) cm (p.kind i) p.logs
  let test (w : Fin n → Index) (x : Fin n → ℝ) z := ∀ i, t i (w i) (x i) z
  let G := {z : Phase (Fin N) d | ∀ i, m.Classified (p.index i) z}
  refine Good.equiv ?_ h h'
  refine exact_of_tests cμ ?_ hne (c := fun (q : Fin n → ℚ) i => (q i : ℝ))
    (by effective) (DenseRange.piMap fun _ => Rat.denseRange_cast)
    (p.outcome m) test ?_ (G := G) ?_ ?_ ?_ ?_
    (fun q hq => pos_of_ac h' (rational_pos R inj q hq))
  · have : Comp o (fun i x => x ∈ (p.kind i).interior N d) :=
      Comp.pi_iff.mpr fun _ => comp_I
    unfold Request.region
    effective
  · have := Comp.pi_iff.mpr ct
    unfold test
    push Not
    effective
  · simp_rw [G, ofPred_forall]
    exact MeasurableSet.iInter fun i => m.measurableSet_classified _
  · exact h.ae_le (X.ae_classified.mono fun _ hz _ => hz _)
  · intro x hx z
    simp only [Request.outcome, mem_ofPred_eq]
    simp_rw [fun i => ht i (x i) (hx i) z, forall_and, Classical.skolem]
    rfl
  · intro x _ y _ z hx hy
    exact funext fun i => EReal.coe_eq_coe_iff.mp
      ((hx i).2.powers.1.symm.trans (hy i).2.powers.1)

/-- In particular we have the list theorem in probability terms, as
mentioned in the introduction after "Atoms of the powers". -/
public lemma Lists.for_experiment (h : Lists) (e : LevelExperiment m l μ)
    (hn : 0 < n) (inj : Function.Injective p.index) (hne : (p.region N d).Nonempty) :
    Exact (volumeOracle m l) (p.region N d)
      {x ∈ p.region N d | 0 < μ (p.outcome m x)} :=
  (Good.equiv (h e.toSetup l p hn inj hne)
    e.vol_ac e.density.ac).2

/-! ## Invariance under rescaling -/

lemma factor_shift (logs : Bool) (c : ℝ) :
    (fun w => factor logs (w - c)) =O[atTop] factor logs := by
  cases logs
  · exact isBigO_const_const _ one_ne_zero _
  refine IsBigO.of_bound 2 ?_
  change ∀ᶠ w in atTop, ‖Real.log (w - c)‖ ≤ 2 * ‖Real.log w‖
  filter_upwards [eventually_ge_atTop (1 + c), eventually_ge_atTop (-c),
    eventually_ge_atTop 2] with w hlo hhi h2
  have h := le_sub_iff_add_le.mpr hlo
  have h1 := le_trans one_le_two h2
  rw [Real.norm_of_nonneg (Real.log_nonneg h), Real.norm_of_nonneg (Real.log_nonneg h1)]
  have hw : w - c ≤ w ^ 2 := by
    linarith only [hhi, mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h1)]
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (zero_lt_one.trans_le h) hw

lemma event_rescale [Nontrivial (Fin N)] {y : Phase (Fin N) d}
    (hr : One.Dilation.Rescaled m σ y z)
    (hk : k.Has m σ y ↔ k.Has m σ z)
    (h : z ∈ event m σ k logs x) :
    y ∈ event m σ k logs x := by
  obtain ⟨hkz, h⟩ := h
  refine ⟨hk.mpr hkz, ?_⟩
  have hz : z ∈ ordinary := hkz.ordinary
  obtain ⟨u, a, b, ha, hb, hu', hd, hr⟩ := hr
  have hu : Tendsto u _ _ := hu'.le
  have weq : ∀ᶠ t in (m.vf d).endFilter σ y,
      Real.log (m.endScale σ y t) = Real.log b + Real.log (m.endScale σ z (u t)) := by
    filter_upwards [hr, ((m.endScale_tendsto σ z).comp hu).eventually
      (eventually_gt_atTop 0)] with t he hp
    rw [he]
    exact Real.log_mul hb.ne' hp.ne'
  have w := Real.tendsto_log_atTop.comp (m.endScale_tendsto σ y)
  have shift := (factor_shift logs (Real.log b)).comp_tendsto w
  have const := (factor_const logs (Real.log a - x * Real.log b)).comp_tendsto w
  have base := IsBigO.trans (IsBigO.comp_tendsto h hu)
    (shift.congr' (weq.mono fun t ht => by simp only [Function.comp_apply, ht, add_sub_cancel_left])
      .rfl)
  refine (base.add const).congr' ?_ .rfl
  filter_upwards [weq, hd, hu.eventually ((m.vf d).eventually_time_mem_times σ hz)]
    with t wt dt ht
  have hp : 0 < m.endDiam σ z (u t) := diameter_pos ((m.vf d).flow_mem ht.2)
  simp only [Function.comp_apply, wt, dt, Real.log_mul ha.ne' hp.ne']
  ring

/-! ## Putting it together -/

public theorem lists (X : One.Exclusions) (R : One.Realization) : Lists := by
  intro N d n m hm l p hn inj hne
  let j : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨j⟩
  have := hm.nontrivial
  have hN : 3 ≤ N := by
    obtain ⟨x, hx⟩ := hne
    exact enough ⟨x j, hx j⟩
  -- Normalize and run a computable experiment there.
  have ex := X hm.count hm.dim hm.pos hm.total
    (m.admissible_of_three_le l.alt (by simpa using hN))
  have re := R l.alt hN hm.dim hm.pos hm.total
  have eq := volumeOracle_alt m hm.dim l
  have ne : m.vol l.alt ≠ 0 := by
    intro h
    have := re .normal .normal trivial trivial
    simp [h] at this
  obtain ⟨μ, e⟩ := LevelExperiment.exists hm (eq.symm ▸ comp_alt_value m l) ne
  have := e.prob
  have g := good_of_comp ex re inj hne (Comp.volumeOracle_masses ..) e.comp
    e.density.ac e.vol_ac
  rw [eq] at g
  -- Positivity agrees.
  apply g.change_measure
  intro x hx
  apply vol_pos_alt hm _ hx
  intro y z h
  refine forall_congr' fun i => ?_
  obtain ⟨hr, he, hs⟩ := h (p.index i)
  have hk : (p.kind i).Has m (p.index i) y ↔ (p.kind i).Has m (p.index i) z := by
    cases p.kind i
    · exact he
    · exact hs
  exact ⟨event_rescale hr.symm hk.symm, event_rescale hr hk⟩

end OAI.MathematicalPhysics.NewtonianGravity.Four.Comparison
