module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Both
import OAI.MathematicalPhysics.NewtonianGravity.Carries
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import Mathlib.MeasureTheory.Measure.Real

/-!
# Surviving link flux

Paper I §§3, ZD, M. From per-transfer estimates on full links to two-sided
histories with nearly full flux at the center (for through schedules). As in the argument in §3, the
range deficit for a step on the past half is the domain deficit plus the
difference of full-link fluxes. We run the exclusion bound out from the center
in both directions.

The stopping application (IV,V) uses cumulative quotas and needs a flux lower
bound for landing in **any finite union of stop indices** with only one absolute loss.
We can charge each possible *non-target miss* on its own link
(full-link marginal estimate), then transport. Even for quota thresholds much
closer than our errors there's no need to resolve individual quota differences.

We use outer measure for trajectory sets. Arbitrary subsets of a through
transfer domain transport without loss since the through transfer is a
bimeasurable measure-preserving injection. To ask for an infinite continuation
(or successful future stop) it suffices to avoid the union of finite-time losses;
we don't even need continuity of measure from above.

On the past side we run this argument regardless of deterministic stops:
the path (`Survives`) uses virtual continuation on such steps.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Volume

section Survival
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-!
## Summable errors

We use two power tails: charge h⁻²⁰ for mass losses, geometry
and timing (reserve = toll), and h⁻⁴⁰ for dither drift
(reserve = tolerance). The reserves also have summable tails.
-/

def charge (n h : ℕ) : ℝ := ((h : ℝ) ^ (n + 2))⁻¹
def reserve (n h : ℕ) : ℝ := 2 * ((h : ℝ) ^ (n + 1))⁻¹

section
variable (n : ℕ) {c : ℕ}

private lemma reserve_nonneg (i : ℕ) : 0 ≤ reserve n i := by unfold reserve; positivity

private lemma reserve_anti {i} (hc : 0 < c) (h : c ≤ i) : reserve n i ≤ reserve n c := by
  unfold reserve
  gcongr

private lemma telescope (hc : 0 < c) : charge n c ≤ reserve n c - reserve n (c + 1) := by
  unfold charge reserve
  rw [Nat.cast_add_one]
  have hx := (Nat.one_le_cast (α := ℝ)).mpr hc
  generalize (c : ℝ) = x at *
  have xp := zero_lt_one.trans_le hx
  have hw : (x ^ 2)⁻¹ ≤ 2 * x⁻¹ - 2 * (x + 1)⁻¹ := by
    field_simp
    linear_combination hx
  rw [pow_add, pow_succ x n, pow_succ (x + 1)]
  simp only [mul_inv]
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  rw [mul_sub, mul_left_comm _ 2, mul_left_comm _ 2]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

private lemma charges (hc : 0 < c) :
    Summable (fun i => charge n (c + i)) ∧ ∑' i, charge n (c + i) ≤ reserve n c := by
  have h k : ∑ i ∈ Finset.range k, charge n (c + i) ≤ reserve n c := calc
    _ ≤ ∑ i ∈ Finset.range k, (reserve n (c + i) - reserve n (c + (i + 1))) :=
      Finset.sum_le_sum fun _ _ => telescope _ (Nat.add_pos_left hc _)
    _ = reserve n (c + 0) - reserve n (c + k) :=
      Finset.sum_range_sub' (fun i => reserve n (c + i)) k
    _ ≤ _ := sub_le_self _ (reserve_nonneg ..)
  have hs := summable_of_sum_range_le (fun _ => by unfold charge; positivity) h
  exact ⟨hs, hs.tsum_le_of_sum_range_le h⟩

/-- A single limiting proxy for the whole path. -/
lemma proxy (hc : 0 < c) {a b : ℝ} (z : ℕ → ℝ) (hz : ∀ i, z i ∈ Icc a b)
    (h : ∀ i, |z (i + 1) - z i| ≤ charge n (c + i)) :
    ∃ p ∈ Icc a b, ∀ i, |z i - p| ≤ reserve n (c + i) := by
  have hd i : dist (z i) (z (i + 1)) ≤ charge n (c + i) :=
    (dist_comm ..).trans_le (h i)
  have hs := (charges n hc).1
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hd hs)
  refine ⟨p, isClosed_Icc.mem_of_tendsto hp (.of_forall hz), fun i => ?_⟩
  refine (dist_le_tsum_of_dist_le_of_tendsto _ hd hs hp i).trans ?_
  simp only [← Nat.add_assoc]
  exact (charges n (Nat.add_pos_left hc i)).2

end

/-- Bounds the sum of `err` from positive index `h` onward. -/
def toll (h : ℕ) : ℝ := 2 * ((h : ℝ) ^ 19)⁻¹

lemma err_nonneg (h : ℕ) : 0 ≤ err h := by unfold err; positivity
lemma toll_nonneg (h : ℕ) : 0 ≤ toll h := reserve_nonneg 18 _

section
variable {c : ℕ}

lemma summable_err (hc : 0 < c) : Summable (fun i => err (c + i)) := (charges 18 hc).1

private lemma toll_succ (hc : 0 < c) : err c ≤ toll c - toll (c + 1) := telescope 18 hc

lemma err_le_toll (hc : 0 < c) : err c ≤ toll c :=
  (toll_succ hc).trans (sub_le_self _ (toll_nonneg _))

lemma toll_anti {i} (hc : 0 < c) (h : c ≤ i) : toll i ≤ toll c := reserve_anti 18 hc h

lemma summable_toll (hc : 0 < c) : Summable (fun i => toll (c + i)) :=
  (charges 17 hc).1.mul_left 2

lemma toll_tendsto : Tendsto toll atTop (𝓝 0) :=
  (summable_nat_add_iff 1).mp ((summable_toll Nat.one_pos).congr (fun i => by rw [Nat.add_comm]))
  |>.tendsto_atTop_zero

end

/-! ## Infinite paths -/

namespace System

variable {ι : Type} [Fintype ι] {d r : ℕ} {m : Mass ι} {past : ℕ → Bool}
  {tab : Table r} {g : Album r} {q : ℕ → ℝ} {ν : Measure (Phase ι d)}
  {α : Type} [MeasurableSpace α] (W : System m tab g q past ν α)

/-- Outer flux within a link. -/
def mass (k : ℤ) (s : Set α) : ℝ :=
  (W.link k).μ.real ((W.link k).cuts ∩ s)

lemma mass_mono {k : ℤ} {s t : Set α}
    (h : ∀ ⦃a⦄, a ∈ (W.link k).cuts → a ∈ s → a ∈ t) : W.mass k s ≤ W.mass k t :=
  measureReal_mono (fun _ ha => ⟨ha.1, h ha.1 ha.2⟩)
    (measure_ne_top_of_subset inter_subset_left (W.valid k).finite)

lemma mass_union (k : ℤ) (s t : Set α) :
    W.mass k (s ∪ t) ≤ W.mass k s + W.mass k t := by
  unfold mass
  rw [inter_union_distrib_left]
  exact measureReal_union_le _ _

/-- Charge via a two-set cover within the link. -/
private lemma charge_split {k : ℤ} {s t u : Set α} {b c : ℝ}
    (ht : W.mass k t ≤ b) (hu : W.mass k u ≤ c)
    (cover : ∀ ⦃a⦄, a ∈ (W.link k).cuts → a ∈ s → a ∈ t ∪ u) :
    W.mass k s ≤ b + c :=
  (W.mass_mono cover).trans ((W.mass_union ..).trans (add_le_add ht hu))

lemma mass_univ (k : ℤ) : |W.mass k univ - tab.flux| ≤ err (g.h k) := by
  rw [mass, inter_univ]
  exact (W.valid k).total

lemma ofReal_mass (k : ℤ) (s : Set α) :
    ENNReal.ofReal (W.mass k s) = (W.link k).μ ((W.link k).cuts ∩ s) :=
  ENNReal.ofReal_toReal (measure_ne_top_of_subset inter_subset_left (W.valid k).finite)

private lemma mass_iUnion {k : ℤ} {s : ℕ → Set α} {b : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (hs : Summable b) (h : ∀ n, W.mass k (s n) ≤ b n) :
    W.mass k (⋃ n, s n) ≤ ∑' n, b n := by
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hb)
  rw [inter_iUnion, ENNReal.ofReal_tsum_of_nonneg hb hs]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_)
  rw [← W.ofReal_mass]
  exact ENNReal.ofReal_le_ofReal (h n)

/-- Outward continuation relation (written with outward index). -/
def next (s : Side) (i : ℕ) (x y : α) : Prop :=
  let p := W.step ⟨s, i⟩
  match s with
  | .future => x ∈ p.through ∧ p.send x = y
  | .past => y ∈ p.through ∧ p.send y = x

/-- Charge without increasing cost, in either direction. -/
private lemma mass_back (s : Side) (i : ℕ) (A : Set α) :
    W.mass (s.enc i) {x | ∃ y, W.next s i x y ∧ y ∈ A} ≤ W.mass (s.enc (i + 1)) A := by
  have w := W.transfer ⟨s, i⟩
  unfold mass
  apply ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_left (W.valid _).finite)
  cases s with
  | future =>
    refine le_trans ?_ ((w.carries.measure_preimage _).le.trans (measure_mono inter_subset_right))
    refine measure_mono ?_
    rintro _ ⟨_, y, ⟨hx, rfl⟩, hy⟩
    exact ⟨hx, w.maps hx, hy⟩
  | past =>
    refine le_trans ?_ ((w.carries.measure_image_of_subset
      (t := _ ∩ A) inter_subset_left).le.trans
      (measure_mono (inter_subset_inter_left _ w.through_cuts)))
    refine measure_mono ?_
    rintro _ ⟨_, y, ⟨hy, e⟩, ha⟩
    exact ⟨y, ⟨hy, ha⟩, e⟩

private lemma no_miss {e : Edge} (h : threshold q e = 0) : (W.step e).miss = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hx =>
    not_lt_of_ge ((W.valid _).zeta_mem ((W.transfer e).miss_cuts hx)).1
      ((W.transfer e).miss_below hx |>.trans_eq h)

/-- With no future miss, the domain loss is small and so is the range loss. -/
private lemma range_loss {e : Edge} (h : threshold q e = 0) :
    W.mass e.dst ((W.step e).send '' (W.step e).through)ᶜ ≤
      err (g.c + e.i) + err (g.h e.src) + err (g.h e.dst) := by
  have w := W.transfer e
  have hl := w.loss
  rw [W.no_miss h, union_empty,
    measureReal_sdiff w.through_cuts w.carries.measurableSet (W.valid _).finite] at hl
  unfold mass
  change (W.link e.dst).μ.real (_ \ _) ≤ _
  rw [measureReal_sdiff w.maps.image_subset w.carries.measurableSet_image
      (W.valid _).finite]
  have hi : (W.link e.dst).μ.real ((W.step e).send '' (W.step e).through) =
      (W.link e.src).μ.real (W.step e).through :=
    congrArg ENNReal.toReal w.carries.measure_image
  rw [hi]
  linear_combination hl + (abs_le.mp (W.valid e.src).total).1 +
    (abs_le.mp (W.valid e.dst).total).2

/-- Infinite outward continuation from the center. Virtual through
requested past stops. -/
def Survives (s : Side) (a : α) : Prop :=
  ∃ x : ℕ → α, x 0 = a ∧ ∀ i, W.next s i (x i) (x (i + 1))

/-- Reach link `s.enc k` in `A` via `k` steps. -/
def reaches (s : Side) (k : ℕ) (A : Set α) : Set α :=
  {a | ∃ x : ℕ → α, x 0 = a ∧ (∀ i < k, W.next s i (x i) (x (i + 1))) ∧ x k ∈ A}

/-- Successfully stop at encounter `k+1`. -/
def stops (k : ℕ) : Set α :=
  W.reaches .future k (W.step ⟨.future, k⟩).miss

private lemma mass_reaches (s : Side) (k : ℕ) (A : Set α) :
    W.mass 0 (W.reaches s k A) ≤ W.mass (s.enc k) A := by
  induction k generalizing A with
  | zero =>
    rw [Side.enc_zero]
    exact W.mass_mono fun _ _ ⟨_, eq, _, hx⟩ => eq ▸ hx
  | succ k ih =>
    refine (W.mass_mono ?_).trans ((ih _).trans (W.mass_back s k A))
    rintro a _ ⟨x, rfl, h, hx⟩
    exact ⟨x, rfl, fun i hi => h i (Nat.lt_succ_of_lt hi), _, h k k.lt_succ_self, hx⟩

/-- Failure of step `i`, for a point on link `s.enc i`. -/
private def loss : Side → ℕ → Set α
  | .future, i => let u := W.step ⟨.future, i⟩; (u.through ∪ u.miss)ᶜ
  | .past, i => let u := W.step ⟨.past, i⟩; (u.send '' u.through)ᶜ

private lemma mass_loss (hc : 0 < g.c) (s : Side) (i : ℕ) :
    W.mass (s.enc i) (W.loss s i) ≤ 3 * err (g.c + i) := by
  cases s with
  | future =>
    exact (W.transfer ⟨.future, i⟩).loss.trans
      (le_mul_of_one_le_left (err_nonneg _) (by norm_num))
  | past =>
    refine (W.range_loss (e := ⟨.past, i⟩) rfl).trans ?_
    change err (g.c + i) + err (g.h (Side.past.enc (i + 1))) +
      err (g.h (Side.past.enc i)) ≤ _
    simp only [Album.h, Side.natAbs_enc]
    linear_combination err_anti (Nat.add_pos_left hc i)
      (Nat.add_le_add_left (Nat.le_succ i) g.c)

private def lost (s : Side) : Set α :=
  ⋃ i, W.reaches s i (W.loss s i)

private lemma mass_lost (hc : 0 < g.c) (s : Side) :
    W.mass 0 (W.lost s) ≤ 3 * toll g.c := by
  refine (W.mass_iUnion ?_ ((summable_err hc).mul_left 3)
    (fun i => (W.mass_reaches ..).trans (W.mass_loss hc s i))).trans ?_
  · exact fun _ => mul_nonneg (by norm_num) (err_nonneg _)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (charges 18 hc).2 (by norm_num)

/-- A full continuation exists provided we never reach a loss or a future miss.
Choose the next step whenever possible. -/
private lemma survives {s : Side} {a : α} (ha : a ∉ W.lost s)
    (hn : s = .future → ∀ k, a ∉ W.stops k) : W.Survives s a := by
  have : Nonempty α := ⟨a⟩
  choose! f hf using fun i b (h : ∃ c, W.next s i b c) => h
  let x : ℕ → α := Nat.rec a f
  refine ⟨x, rfl, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ok : x i ∉ W.loss s i := fun hi =>
      ha (mem_iUnion.mpr ⟨i, x, rfl, ih, hi⟩)
    refine hf i (x i) ?_
    cases s with
    | past => exact not_not.mp ok
    | future =>
      rcases not_not.mp ok with thru | miss
      · exact ⟨_, thru, rfl⟩
      · exact (hn rfl i ⟨x, rfl, ih, miss⟩).elim

/-- Success: survive into the past (virtual through stops); and either
survive into the future or reach a stop there. -/
def success : Set α :=
  {a | W.Survives .past a ∧ (W.Survives .future a ∨ ∃ k, a ∈ W.stops k)}

/-- Single absolute bound covers all failures. -/
lemma mass_failure (hc : 0 < g.c) :
    W.mass 0 W.successᶜ ≤ 6 * toll g.c := by
  rw [show (6 : ℝ) = 3 + 3 by norm_num, add_mul]
  refine W.charge_split (W.mass_lost hc .past) (W.mass_lost hc .future) ?_
  intro a _ h
  by_contra h'
  obtain ⟨hp, hf⟩ := not_or.mp h'
  exact h ⟨W.survives hp (by simp), or_iff_not_imp_right.mpr fun hn =>
    W.survives hf (fun _ => not_exists.mp hn)⟩

/-- For clock applications: the past continues (possibly virtually),
the future continues or immediately stops, as requested. -/
structure OnPlan (plan : Side → Prop) (a : α) : Prop where
  past : W.Survives .past a
  future : plan .future → W.Survives .future a
  miss : ¬ plan .future → a ∈ (W.step ⟨.future, 0⟩).miss

lemma mass_off_plan (hc : 0 < g.c) (plan : Side → Prop)
    (hz : plan .future → ∀ i, q (i + 1) = 0) (ho : ¬ plan .future → q 1 = 1) :
    W.mass 0 {a | ¬ W.OnPlan plan a} ≤ 6 * toll g.c := by
  refine (W.mass_mono ?_).trans (W.mass_failure hc)
  intro a _ h w
  refine h ⟨w.1, fun p => ?_, fun p => ?_⟩
  · rcases w.2 with good | ⟨k, _, _, _, miss⟩
    · exact good
    · rw [W.no_miss (e := ⟨.future, k⟩) (hz p k)] at miss
      exact miss.elim
  · have step {a b} (n : W.next .future 0 a b) : False :=
      ne_of_lt (((W.transfer _).through_next n.1).1.trans_le
        ((W.valid _).zeta_mem ((W.transfer _).through_cuts n.1)).2) (ho p)
    rcases w.2 with ⟨_, _, x⟩ | ⟨_ | _, x, rfl, nxt, miss⟩
    · exact (step (x 0)).elim
    · exact miss
    · exact (step (nxt 0 (Nat.zero_lt_succ _))).elim

/-- Survivors near the χ target with only summable absolute flux loss.
We will take the center index sufficiently large given the desired window. -/
lemma plan_mass (hc : 0 < g.c) (plan : Side → Prop)
    (hz : plan .future → ∀ i, q (i + 1) = 0) (ho : ¬ plan .future → q 1 = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    tab.pad δ - 7 * toll g.c ≤ W.mass 0
      {a | W.OnPlan plan a ∧ |(W.link 0).χ a - tab.center| < δ} := by
  let A := {a | |(W.link 0).χ a - tab.center| < δ}
  let G := {a | W.OnPlan plan a ∧ a ∈ A}
  have hm : tab.pad δ - err g.c ≤ W.mass 0 A := W.window hδ
  have hl : W.mass 0 A ≤ W.mass 0 G + 6 * toll g.c := by
    refine W.charge_split le_rfl (W.mass_off_plan hc plan hz ho) ?_
    intro a _ ha
    by_cases h : W.OnPlan plan a
    · exact Or.inl ⟨h, ha⟩
    · exact Or.inr h
  change _ ≤ W.mass 0 G
  linear_combination hm + hl + err_le_toll hc

/-! ## Stop quotas -/

/-- Upon reaching future stage `k`, the score has cleared threshold
`q k`. Use the *full-link* marginal there. -/
private lemma mass_score (hq : Quota q) (k : ℕ) {b : ℝ} (hl : q k ≤ b) (hu : b ≤ 1)
    (A : Set α) (h : ∀ x ∈ (W.link k).cuts, x ∈ A → (W.link k).ζ x ≤ b) :
    W.mass 0 (W.reaches .future k A) ≤
      tab.flux * (b - q k) + err (g.c + k) := by
  let B := (W.link k).ζ ⁻¹' Icc (q k) b
  have hz : 0 ≤ q k := hq.zero ▸ hq.mono (Nat.zero_le k)
  refine (W.mass_mono ?_).trans ((W.mass_reaches .future k B).trans ((W.valid k).strip hz hl hu))
  rintro _ ha ⟨x, rfl, nxt, hx⟩
  refine ⟨x, rfl, nxt, ?_⟩
  cases k with
  | zero => exact ⟨hq.zero.le.trans ((W.valid _).zeta_mem ha).1, h _ ha hx⟩
  | succ k =>
    obtain ⟨thru, eq⟩ := nxt k k.lt_succ_self
    rw [← eq] at hx ⊢
    exact ⟨((W.transfer _).through_next thru).2.le, h _ ((W.transfer _).maps thru) hx⟩

/-- Flux reaching target stops is bounded above by the corresponding quota,
up to one absolute loss for all targets together. -/
lemma mass_stops (hc : 0 < g.c) (hq : Quota q) (S : Finset ℕ) :
    W.mass 0 (⋃ i ∈ S, W.stops i) ≤
      tab.flux * (∑ i ∈ S, (q (i + 1) - q i)) + toll g.c := by
  have single (i) : W.mass 0 (W.stops i) ≤ tab.flux * (q (i + 1) - q i) + err (g.c + i) :=
    W.mass_score hq i (hq.mono i.le_succ) (hq.le_one _) _
      fun _ _ hx => ((W.transfer ⟨.future, i⟩).miss_below hx).le
  have union : W.mass 0 (⋃ i ∈ S, W.stops i) ≤ ∑ i ∈ S, W.mass 0 (W.stops i) := by
    unfold mass
    rw [inter_iUnion₂]
    exact measureReal_biUnion_finset_le _ _
  refine (union.trans (Finset.sum_le_sum fun i _ => single i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add le_rfl (((summable_err hc).sum_le_tsum _ (fun _ _ => err_nonneg _)).trans
    (charges 18 hc).2)

/-- Lower bound, one absolute error even for fragmented targets. -/
lemma quota_mass (hc : 0 < g.c) (hq : Quota q) (S : Finset ℕ) :
    tab.flux * (∑ k ∈ S, (q (k + 1) - q k)) - 9 * toll g.c ≤
      W.mass 0 {a | W.Survives .past a ∧ ∃ k ∈ S, a ∈ W.stops k} := by
  obtain ⟨n, hn⟩ : ∃ n, S ⊆ Finset.range n :=
    ⟨S.sup id + 1, fun _ hk => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
  let T := Finset.range n \ S
  let good := {a | W.Survives .past a ∧ ∃ k ∈ S, a ∈ W.stops k}
  let early := ⋃ k ∈ T, W.stops k
  let late := W.reaches .future n univ
  have cover : W.mass 0 univ ≤ W.mass 0 W.successᶜ +
      ((W.mass 0 good + W.mass 0 early) + W.mass 0 late) := by
    refine W.charge_split le_rfl
      ((W.mass_union ..).trans (add_le_add (W.mass_union ..) le_rfl)) ?_
    intro a _ _
    by_cases h : a ∈ W.success
    case neg => exact Or.inl h
    right
    obtain ⟨hp, hf⟩ := h
    rcases hf with ⟨x, eq, hx⟩ | ⟨k, stop⟩
    · exact Or.inr ⟨x, eq, fun i _ => hx i, trivial⟩
    rcases lt_or_ge k n with hk | hk
    · by_cases target : k ∈ S
      · exact Or.inl (Or.inl ⟨hp, k, target, stop⟩)
      · have kt : k ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hk, target⟩
        exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨k, kt, stop⟩))
    · obtain ⟨x, eq, hx, _⟩ := stop
      exact Or.inr ⟨x, eq, fun i hi => hx i (hi.trans_le hk), trivial⟩
  have tail := W.mass_score hq n (hq.le_one n) le_rfl univ
    fun _ hx _ => ((W.valid _).zeta_mem hx).2
  have sum := Finset.sum_sdiff (f := fun i => q (i + 1) - q i) hn
  rw [Finset.sum_range_sub, hq.zero, sub_zero] at sum
  have hu : - err g.c ≤ W.mass 0 univ - tab.flux := (abs_le.mp (W.mass_univ 0)).1
  linear_combination hu + cover + W.mass_failure hc + W.mass_stops hc hq T + tail
    + tab.flux * sum + 2 * err_le_toll hc + err_anti hc (Nat.le_add_right _ n)

end System

end Survival

/-!
## Reading surviving link paths

Paper I §§ZD, M (and stopping for IV). We interpret any infinite
outward continuation without stops as an exact trajectory with the required geometry
and encounter-by-encounter timing (`Run`). We also prove the volume
theorem for arbitrary finite sets of stop targets (`quota`).

For volume bounds starting at the center we may assume no collision ends, thanks
to the sweep lemma. Thus the regularized portions used in constructing
the systems won't affect us.
-/

open Set Filter MeasureTheory Miss
open scoped ENNReal

/-- Signal at a prescribed step; may start at a controlled time from launch. -/
def Gives {ι : Type} [Fintype ι] {d r : ℕ} (m : Mass ι) (tab : Table r) (g : Song r)
    (x : Phase ι d) (s : Side) (k : ℕ) : Prop :=
  ∃ τ ∈ Icc 0 (tab.C * ∑ a ∈ Finset.range k, g.T (Edge.src ⟨s, a⟩)),
    Signal m s tab.C (g.T (s.enc k)) (g.V (s.enc k)) ((m.vf d).flow (s.time τ) x)

variable {ι : Type} [Fintype ι] {d r : ℕ}
variable (m : Mass ι) (tab : Table r) (g : Song r)

/-- One outward step of timing data. `t` is its duration,
`χ₀, χ₁` are χ values at its near, far cut. -/
structure Timing (e : Edge) (t χ₀ χ₁ : ℝ) : Prop where
  duration : t ∈ Icc (g.T e.src / tab.C) (tab.C * g.T e.src)
  estimate : |t / g.T e.src - χ₀ * tab.edgeDur g e| ≤ (1 + tab.C) * err (g.c + e.i)
  χ_mem : χ₀ ∈ Icc tab.C⁻¹ tab.C
  drift : |χ₁ - χ₀| ≤ err (g.c + e.i)

/-- Geometry along a step. -/
def Geo (ij : ShrinkingPair ι) (e : Edge) (v : V d) (z : Phase ι d) : Prop :=
  diameter z.1 ∈ Icc (g.D e.src / tab.C) (tab.C * g.D e.src) ∧
  OnLine m tab.recession ij.1.1 ij.1.2 (err (g.c + e.i)) v z

/-- Measurements along all steps of one end, times outward from center.
In the sequel we'll group these measurements into blocks. -/
structure Run (s : Side) (x : Phase ι d) where
  ij : ShrinkingPair ι
  t : ℕ → ℝ
  χ : ℕ → ℝ
  zero : t 0 = 0
  times i : s.time (t i) ∈ (m.vf d).times x
  timing i : Timing tab g ⟨s, i⟩ (t (i + 1) - t i) (χ i) (χ (i + 1))
  geo i : ∃ v : V d, ‖v‖ = 1 ∧ ∀ u ∈ Icc (t i) (t (i + 1)),
    Geo m tab g ij ⟨s, i⟩ v ((m.vf d).flow (s.time u) x)
  visits (k : Stations ij.1.1 ij.1.2) : ∃ᶠ i in atTop,
    CallsAt ij.1.1 ij.1.2 k (err (g.c + i)) (err (g.c + i))⁻¹
      ((m.vf d).flow (s.time (t i)) x).1

variable {m tab g} {s : Side} {x y z : Phase ι d}

lemma Timing.pos {e : Edge} {t χ₀ χ₁ : ℝ} (h : Timing tab g e t χ₀ χ₁) :
    0 < t :=
  (div_pos (g.T_pos _) tab.pos).trans_le h.duration.1

lemma Run.strictMono (R : Run m tab g s x) : StrictMono R.t :=
  strictMono_nat_of_lt_succ fun i => sub_pos.mp (R.timing i).pos

namespace System

/-! ## Reading paths -/

private def Hit (m : Mass ι) (x y : Phase ι d) (t : ℝ) : Prop :=
  t ∈ (m.vf d).times x ∧ (m.vf d).flow t x = y

private lemma Hit.refl (hx : x ∈ (m.vf d).dom) : Hit m x x 0 :=
  ⟨(m.vf d).zero_mem_times.mpr hx, (m.vf d).flow_zero x⟩

private lemma Hit.trans {t u : ℝ} (h : Hit m x y t) (k : Hit m y z u) :
    Hit m x z (t + u) := by
  rcases h with ⟨ht, rfl⟩
  rcases k with ⟨hu, rfl⟩
  rw [add_comm]
  exact (m.vf d).flow_add_pair ht hu

private lemma Hit.rev {t : ℝ} (h : Hit m x y t) : Hit m y x (-t) := by
  rcases h with ⟨ht, rfl⟩
  exact (m.vf d).neg_pair ht

private lemma Hit.noCollision {t : ℝ} (h : Hit m x y t)
    (hx : NoCollision m x) : NoCollision m y := by
  rcases h with ⟨ht, rfl⟩
  exact fun s hh => hx s ((Mass.collision_flow ht).mp hh)

/-- Local geometry as a statement on points reached outward between cuts. -/
private def Between (m : Mass ι) (s : Side) (x : Phase ι d) (t : ℝ)
    (P : Phase ι d → Prop) : Prop :=
  ∀ u ∈ Icc 0 t, ∃ z, Hit m x z (s.time u) ∧ P z

private lemma Between.past {t : ℝ} {P : Phase ι d → Prop}
    (b : Between m .future x t P) (h : Hit m x y t) :
    Between m .past y t P := by
  intro u hu
  obtain ⟨z, hz, hpz⟩ := b (t - u) ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  change ∃ z, Hit m y z (-u) ∧ P z
  exact ⟨z, (show -t + (t - u) = -u by abel) ▸ h.rev.trans hz, hpz⟩

private lemma Between.geo {r t : ℝ} {P : Phase ι d → Prop}
    (b : Between m s y t P) (h : Hit m x y (s.time r))
    {u : ℝ} (hu : u ∈ Icc r (r + t)) : P ((m.vf d).flow (s.time u) x) := by
  obtain ⟨z, hz, hpz⟩ := b (u - r) ⟨sub_nonneg.mpr hu.1, sub_le_iff_le_add'.mpr hu.2⟩
  have w := (h.trans hz).2
  rw [← s.time_add, add_sub_cancel] at w
  exact w.symm ▸ hpz

variable {past : ℕ → Bool} {q : ℕ → ℝ} {ν : Measure (Phase ι d)}
  {α : Type} [MeasurableSpace α] {G : Album r} (W : System m tab G q past ν α)

def pair : ShrinkingPair ι := ⟨(W.i, W.i'), W.ne⟩

/-- Either endpoint χ works at slightly enlarged timing tolerance. -/
private lemma read_through (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) 1) (e : Edge)
    (a : α) (ha : a ∈ (W.step e).through)
    (b : α) (he : (W.step e).send a = b) (no : turn past e = false)
    (hclose : |ξ - (W.link e.src).ζ a| ≤ tolerance (G.c + e.i))
    (hc : NoCollision m ((W.link e.src).point a) ∨ NoCollision m ((W.link e.dst).point b)) :
    ∃ t, Hit m ((W.link e.src).point a) ((W.link e.dst).point b) t ∧
      Timing tab (G.play ξ) e t ((W.link e.src).χ a) ((W.link e.dst).χ b) ∧
      Timing tab (G.play ξ) e t ((W.link e.dst).χ b) ((W.link e.src).χ a) ∧
      ∃ v : V d, ‖v‖ = 1 ∧
        Between m .future ((W.link e.src).point a) t (Geo m tab (G.play ξ) W.pair e v) := by
  have w := W.transfer e
  subst b
  obtain ⟨t, ht, seg, hp, v, hv, hroad⟩ := w.segment ha no _ hξ hclose hc
  have hd := w.drift ha
  refine ⟨t, ⟨seg.time, seg.flow⟩,
    ⟨ht, ?_, (W.valid _).chi_mem (w.through_cuts ha), hd⟩,
    ⟨ht, ?_, (W.valid _).chi_mem (w.maps ha), (abs_sub_comm ..).trans_le hd⟩, ?_⟩
  · exact hp.trans (le_mul_of_one_le_left (err_nonneg _) (le_add_of_nonneg_right tab.pos.le))
  · rw [add_mul, one_mul]
    refine (abs_sub_le _ _ _).trans (add_le_add hp ?_)
    have h : tab.edgeDur (G.play ξ) e ∈ Icc tab.C⁻¹ tab.C := tab.dur_mem ..
    rw [← sub_mul, abs_mul, mul_comm, abs_sub_comm,
      abs_of_pos ((inv_pos.mpr tab.pos).trans_le h.1)]
    exact mul_le_mul h.2 hd (abs_nonneg _) tab.pos.le
  · refine ⟨v, hv, ?_⟩
    intro u hu
    exact ⟨_, ⟨(m.vf d).uIcc_subset_times seg.time (Icc_subset_uIcc hu), rfl⟩,
      seg.diam hu, hroad u hu⟩

private def sourceScore (s : Side) (i : ℕ) (a b : α) : ℝ :=
  match s with
  | .future => (W.link (Side.future.enc i)).ζ a
  | .past => (W.link (Side.past.enc (i + 1))).ζ b

private lemma next_cuts (i : ℕ) (a b : α) (hn : W.next s i a b) :
    a ∈ (W.link (s.enc i)).cuts := by
  have w := W.transfer ⟨s, i⟩
  cases s
  · exact w.through_cuts hn.1
  · rcases hn with ⟨h, rfl⟩
    exact w.maps h

private lemma readings (i : ℕ) (a b : α) (hn : W.next s i a b) :
    let x := (W.link (s.enc i)).ζ a
    let y := (W.link (s.enc (i + 1))).ζ b
    x ∈ Icc 0 1 ∧ y ∈ Icc 0 1 ∧ |y - x| ≤ changeBound (G.c + i) := by
  have w := W.transfer ⟨s, i⟩
  cases s
  · rcases hn with ⟨h, rfl⟩
    exact ⟨(W.valid _).zeta_mem (w.through_cuts h),
      (W.valid _).zeta_mem (w.maps h), w.dither h⟩
  · rcases hn with ⟨h, rfl⟩
    exact ⟨(W.valid _).zeta_mem (w.maps h),
      (W.valid _).zeta_mem (w.through_cuts h),
      (abs_sub_comm ..).trans_le (w.dither h)⟩

private lemma read_next (i : ℕ) (a b : α) (hn : W.next s i a b)
    (no : turn past ⟨s, i⟩ = false)
    (ξ : ℝ) (hξ : ξ ∈ Icc 0 1)
    (hclose : |ξ - W.sourceScore s i a b| ≤ tolerance (G.c + i))
    (hc : NoCollision m ((W.link (s.enc i)).point a)) :
    ∃ t, Hit m ((W.link (s.enc i)).point a) ((W.link (s.enc (i + 1))).point b) (s.time t) ∧
      Timing tab (G.play ξ) ⟨s, i⟩ t ((W.link (s.enc i)).χ a) ((W.link (s.enc (i + 1))).χ b) ∧
      ∃ v : V d, ‖v‖ = 1 ∧
        Between m s ((W.link (s.enc i)).point a) t (Geo m tab (G.play ξ) W.pair ⟨s, i⟩ v) := by
  cases s with
  | future =>
    obtain ⟨t, h, ht, _, hb⟩ := W.read_through ξ hξ ⟨.future, i⟩ a hn.1 b hn.2 no hclose (.inl hc)
    exact ⟨t, h, ht, hb⟩
  | past =>
    obtain ⟨t, h, _, ht, v, hv, hb⟩ :=
      W.read_through ξ hξ ⟨.past, i⟩ b hn.1 a hn.2 no hclose (.inr hc)
    exact ⟨t, h.rev, ht, v, hv, hb.past h⟩

private lemma witness (hpos : 0 < G.c) (x : ℕ → α) (hx : ∀ i, W.next s i (x i) (x (i + 1))) :
    ∃ ξ ∈ Icc (0 : ℝ) 1, ∀ i,
      |ξ - W.sourceScore s i (x i) (x (i + 1))| ≤ tolerance (G.c + i) := by
  let z i := (W.link (s.enc i)).ζ (x i)
  obtain ⟨ξ, hξ, h⟩ := proxy 38 hpos z (fun i => (W.readings i _ _ (hx i)).1)
    (fun i => (W.readings i _ _ (hx i)).2.2)
  refine ⟨ξ, hξ, fun i => ?_⟩
  rw [abs_sub_comm]
  cases s
  · exact h i
  · exact (h (i + 1)).trans (reserve_anti _ (Nat.add_pos_left hpos i) (Nat.le_succ _))

/-- Read the entire end on one song: score drift allows us to choose
it (the limit dither witness) **before** building the run. -/
lemma read_survival (hpos : 0 < G.c) {a : α} (ha : W.Survives s a)
    (no : ∀ i, turn past ⟨s, i⟩ = false)
    (hc : NoCollision m ((W.link 0).point a)) :
    ∃ ξ ∈ Icc (0 : ℝ) 1, ∃ R : Run m tab (G.play ξ) s ((W.link 0).point a), R.χ 0 = (W.link 0).χ a ∧
      R.ij = W.pair := by
  rw [← s.enc_zero] at hc ⊢
  obtain ⟨x, rfl, hx⟩ := ha
  obtain ⟨ξ, hξ, close⟩ := W.witness hpos x hx
  refine ⟨ξ, hξ, ?_⟩
  let y i := (W.link (s.enc i)).point (x i)
  have good i : NoCollision m (y i) := by
    induction i with
    | zero => exact hc
    | succ i ih =>
      obtain ⟨_, h, _⟩ := W.read_next i _ _ (hx i) (no i) ξ hξ (close i) ih
      exact h.noCollision ih
  choose dlt hit timing geo using fun i => W.read_next i _ _ (hx i) (no i) ξ hξ (close i) (good i)
  let t i := ∑ k ∈ Finset.range i, dlt k
  have zero : t 0 = 0 := Finset.sum_range_zero _
  have succ i : t (i + 1) = t i + dlt i := Finset.sum_range_succ ..
  have reach i : Hit m (y 0) (y i) (s.time (t i)) := by
    induction i with
    | zero =>
      rw [zero, s.time_zero]
      exact Hit.refl ((m.vf d).mem_dom (hit 0).1)
    | succ i ih =>
      rw [succ, s.time_add]
      exact ih.trans (hit i)
  refine ⟨⟨W.pair, t, fun i => (W.link (s.enc i)).χ (x i),
    zero, fun i => (reach i).1, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro i
    rw [succ, add_sub_cancel_left]
    exact timing i
  · intro i
    obtain ⟨v, hv, h⟩ := geo i
    refine ⟨v, hv, fun u hu => ?_⟩
    rw [succ] at hu
    exact h.geo (reach i) hu
  · intro k
    refine (W.visits s k).mono fun i h => ?_
    rw [(reach i).2]
    exact h (x i) (W.next_cuts _ _ _ (hx i))

section Frozen

variable (g) (W : System m tab ⟨g.toTheme, g.c, fun _ => g.tape⟩ q past ν α)

private def received (s : Side) (a : α) (k : ℕ) : Prop :=
  (m.vf d).life s ((W.link 0).point a) = ⊤ ∧ Gives m tab g ((W.link 0).point a) s k

/-- When a signal is available k steps out, in the special case of a
fixed tape independent of dither, we can get to it and keep the simple
schedule-based upper bound on total time to get there. -/
private lemma signal {k : ℕ} (x : ℕ → α)
    (hx : ∀ i < k, W.next s i (x i) (x (i + 1))) (no : ∀ i < k, turn past ⟨s, i⟩ = false)
    (hdom : (W.link 0).point (x 0) ∈ (m.vf d).dom)
    (hc : NoCollision m ((W.link 0).point (x 0)))
    (hstop : let z := (W.link (s.enc k)).point (x k)
      NoCollision m z → Signal m s tab.C (g.T (s.enc k)) (g.V (s.enc k)) z) :
    received g W s (x 0) k := by
  rw [received]
  -- put link index in uniform form even for the center
  let y (i : ℕ) := (W.link (s.enc i)).point (x i)
  have base : (W.link 0).point (x 0) = y 0 := by simp only [y, s.enc_zero]
  rw [base] at hdom hc ⊢
  have reach i (hi : i ≤ k) :
      ∃ τ ∈ Icc 0 (tab.C * ∑ h ∈ Finset.range i, g.T (Edge.src ⟨s, h⟩)),
        Hit m (y 0) (y i) (s.time τ) := by
    induction i with
    | zero =>
      rw [Finset.sum_range_zero, mul_zero]
      refine ⟨0, ⟨le_rfl, le_rfl⟩, ?_⟩
      rw [s.time_zero]
      exact Hit.refl hdom
    | succ i ih =>
      obtain ⟨τ, hτ, h⟩ := ih (Nat.le_of_lt hi)
      obtain ⟨t, h', ht, _⟩ := W.read_next i _ _ (hx i hi) (no i hi)
        (W.sourceScore s i (x i) (x (i + 1))) (by
          have r := W.readings i _ _ (hx i hi)
          cases s
          · exact r.1
          · exact r.2.1)
        (by rw [sub_self, abs_zero]; exact reserve_nonneg 38 _) (h.noCollision hc)
      rw [Finset.sum_range_succ, mul_add]
      refine ⟨τ + t, ⟨add_nonneg hτ.1 ht.pos.le, add_le_add hτ.2 ht.duration.2⟩, ?_⟩
      rw [s.time_add]
      exact h.trans h'
  obtain ⟨τ, hτ, h⟩ := reach k le_rfl
  have sig : Signal m s tab.C (g.T (s.enc k)) (g.V (s.enc k)) ((m.vf d).flow (s.time τ) (y 0)) :=
    h.2.symm ▸ hstop (h.noCollision hc)
  exact ⟨((m.vf d).life_flow_eq_top s h.1).mp sig.normal.2.1, τ, hτ, sig⟩

end Frozen

lemma sweep_volume {b u : ℝ} (hb : b ∈ Icc 0 ((G.play 0).T 0 / tab.C)) {S : Set α}
    (h : u ≤ W.mass 0 S) {E : Set (Phase ι d)}
    (hE : ∀ a ∈ (W.link 0).cuts, a ∈ S → NoCollision m ((W.link 0).point a) →
      ENNReal.ofReal b ≤ volume
        {t ∈ Icc 0 ((G.play 0).T 0 / tab.C) | (m.vf d).flow t ((W.link 0).point a) ∈ E}) :
    ENNReal.ofReal (b / tab.C * u) ≤ ν E := by
  rw [ENNReal.ofReal_mul (div_nonneg hb.1 tab.pos.le)]
  refine le_trans ?_ (W.sweep.volume_le inter_subset_left hb.1 hb.2
    (S := (W.link 0).cuts ∩ S) (fun a ha => hE a ha.1 ha.2))
  rw [← W.ofReal_mass]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h) _

end System

/-! ## Quota volume bound -/

/-- Absorb absolute flux loss by the requested vanishing allowance
as a fraction of total benchmark flux. -/
private lemma budget (tab : Table r) :
    ∀ᶠ n in atTop, 0 < n ∧ 9 * toll n ≤ tab.flux * Miss.loss n := by
  have h : Tendsto (fun n : ℕ => tab.flux * (n : ℝ) ^ 9) atTop atTop :=
    ((tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      tab.flux_pos
  filter_upwards [eventually_gt_atTop 0, h.eventually (eventually_ge_atTop 18)] with n hn h
  refine ⟨hn, ?_⟩
  unfold toll Miss.loss
  field_simp
  linear_combination h

/-- To lower bound volume of an event, it suffices that on swept complete
orbits with one of the requested signal pairs, a length at least `b` on the sweep
belongs to the event. We get a bound
proportional to the requested mass, with a single total loss allowance.
Intended for system measure `ν` the centered joint volume. -/
theorem quota (m : Mass ι) (tab : Table r) :
    ∃ n₀, ∀ (g : Song r), n₀ ≤ g.c →
      ∀ (q : ℕ → ℝ), Quota q →
      ∀ (p : ℕ → Bool) (l : ℕ), p l = true → (∀ i < l, p i = false) →
      ∀ (ν : Measure (Phase ι d)), HasSystem m tab ⟨g.toTheme, g.c, fun _ => g.tape⟩ q p ν →
      ∀ (S : Finset ℕ) (E : Set (Phase ι d)) (b : ℝ), 0 ≤ b → b ≤ g.T 0 / tab.C →
        (∀ x : Phase ι d, (m.vf d).times x = univ →
          (∀ s ∈ Icc 0 (g.T 0 / tab.C), (m.vf d).flow s x ∈ launch m d g.c) →
          Gives m tab g x .past l → ∀ k ∈ S, Gives m tab g x .future k →
            ENNReal.ofReal b ≤ volume
              {s ∈ Icc 0 (g.T 0 / tab.C) | (m.vf d).flow s x ∈ E}) →
        ENNReal.ofReal (b / tab.C * (tab.flux * (request q S - loss g.c))) ≤ ν E := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (budget tab)
  refine ⟨n₀, ?_⟩
  rintro g hc q hq past l hp hp' ν ⟨α, _, W⟩ S E b hb hb' hE
  obtain ⟨hc, loss⟩ := hn₀ g.c hc
  obtain ⟨W⟩ := W
  rw [mul_sub]
  apply W.sweep_volume ⟨hb, hb'⟩ ((sub_le_sub_left loss _).trans (W.quota_mass hc hq S))
  rintro a ha ⟨survives, k, hk, stops⟩ nc
  have sweep := W.sweep.sweep ha
  have dom := (m.vf d).mem_dom (sweep b ⟨hb, hb'⟩).1
  have p : System.received g W .past a l := by
    obtain ⟨x, rfl, hx⟩ := survives
    apply System.signal g W x (fun i _ => hx i) hp' dom nc
    have h := (W.transfer ⟨.past, l⟩).past_signal (hx l).1 hp
    rw [(hx l).2] at h
    exact h
  have f : System.received g W .future a k := by
    obtain ⟨x, rfl, hx, hm⟩ := stops
    exact System.signal g W x hx (fun _ _ => rfl) dom nc
      ((W.transfer _).signal hm)
  refine hE _ ?_ (fun t h => (sweep t h).2.1) p.2 k hk f.2
  have hp : (m.vf d).Tminus _ = ⊤ := p.1
  have hf : (m.vf d).Tplus _ = ⊤ := f.1
  apply eq_univ_of_forall
  intro t
  rw [(m.vf d).mem_times_iff, hf, hp]
  exact ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Volume
