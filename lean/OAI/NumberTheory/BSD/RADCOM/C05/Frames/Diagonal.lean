module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Tactic
public import Mathlib.Order.Filter.CountableInter

/-!
# Diagonal selection with countable saturation

Taking the ultralimit along `u.l`, we often want to pass from a family
of candidate sequences, effective in some auxiliary limit, to a
single diagonal choice. We can satisfy any countable collection of
conditions at once (each phrased as eventual up to any fixed tolerance).

We package this as `u.diag v`, a filter on the diagonalizations
admitting countable intersections and also proper when `v` is.
The rule is `u.diag_eventually` and variants for germs (`u.diag_ale`
etc). We also package the particular case of maximizing a limit.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames.Line

open OAI.NumberTheory.RankCircuits.Growth

variable (u : Line) {ι : Type*}

theorem choose {X : ℕ → Type*} [∀ n, Nonempty (X n)] {P : (n : ℕ) → X n → Prop}
    (h : ∀ᶠ n in u.l, ∃ x, P n x) : ∃ x : ∀ n, X n, ∀ᶠ n in u.l, P n (x n) := by
  exact ⟨fun n => Classical.epsilon (P n), h.mono fun _ => Classical.epsilon_spec⟩

/-- Countable saturation. -/
theorem sat {X : ℕ → Type*} [∀ n, Nonempty (X n)] [Countable ι]
    (P : ι → (n : ℕ) → X n → Prop)
    (h : ∀ S : Finset ι, ∀ᶠ n in u.l, ∃ x, ∀ i ∈ S, P i n x) :
    ∃ x : ∀ n, X n, ∀ i, ∀ᶠ n in u.l, P i n (x n) := by
  classical
  obtain ⟨S,hS⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  let Q n j := ∃ x, ∀ i ∈ S j, P i n x
  have hQ j : ∀ᶠ n in u.l, Q n j := h _
  let k n := Nat.findGreatest (Q n) n
  have hk : Tendsto k u.l atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [hQ j, (eventually_ge_atTop j).filter_mono u.top] with n hn hj
    exact Nat.le_findGreatest hj hn
  have hsol : ∀ᶠ n in u.l, ∃ x, ∀ i ∈ S (k n), P i n x :=
    (hQ 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le _) hn
  obtain ⟨x,hx⟩ := u.choose hsol
  refine ⟨x,fun i => ?_⟩
  filter_upwards [hx,(hS.comp hk).eventually (eventually_ge_atTop {i})] with n hn hi
  exact hn i (hi (Finset.mem_singleton_self i))

/-- The filter of diagonalizations, for any outer filter v on an
auxiliary choice (compression dimension, score threshold, etc). -/
def diag (v : Filter ι) : Filter (ℕ → ι) :=
  countableGenerate
    {s | ∃ P : ι → ℕ → Prop, (∀ᶠ i in v, ∀ᶠ n in u.l, P i n) ∧
      s = {k | ∀ᶠ n in u.l, P (k n) n}}

variable {v : Filter ι}

instance : CountableInterFilter (u.diag v) := by unfold diag; infer_instance

theorem diag_eventually {P : ι → ℕ → Prop} (h : ∀ᶠ i in v, ∀ᶠ n in u.l, P i n) :
    ∀ᶠ k in u.diag v, ∀ᶠ n in u.l, P (k n) n :=
  mem_countableGenerate_iff.mpr ⟨{_}, Set.singleton_subset_iff.mpr ⟨P,h,rfl⟩,
    Set.countable_singleton _, by simp⟩

instance [v.NeBot] : (u.diag v).NeBot := by
  constructor
  intro h
  obtain ⟨S,sub,c,e⟩ := mem_countableGenerate_iff.mp (empty_mem_iff_bot.mpr h)
  choose P hP eq using fun s : S => sub s.2
  have := nonempty_of_neBot v
  have := c.to_subtype
  obtain ⟨k,hk⟩ := u.sat (fun s n i => P s i n) (by
    intro T
    obtain ⟨i,hi⟩ := ((eventually_all_finset T).mpr fun s _ => hP s).exists
    exact ((eventually_all_finset T).mpr hi).mono fun _ hn => ⟨i,hn⟩)
  apply e (a := k)
  intro s hs
  let t := (⟨s,hs⟩ : S)
  change k ∈ t.val
  rw [eq t]
  exact hk t

theorem diag_tendsto {Y : Type*} {f : ι → ℕ → Y} {w : Filter Y}
    [w.IsCountablyGenerated]
    (h : ∀ s ∈ w, ∀ᶠ i in v, ∀ᶠ n in u.l, f i n ∈ s) :
    ∀ᶠ k in u.diag v, Tendsto (fun n => f (k n) n) u.l w := by
  obtain ⟨b,_,hb⟩ := exists_antitone_seq w
  have h' : ∀ᶠ k in u.diag v, ∀ j, ∀ᶠ n in u.l, f (k n) n ∈ b j :=
    eventually_countable_forall.mpr fun j =>
      u.diag_eventually (P := fun i n => f i n ∈ b j)
        (h (b j) (hb.mpr ⟨j,Set.Subset.rfl⟩))
  filter_upwards [h'] with k hk
  intro s hs
  obtain ⟨j,hj⟩ := hb.mp hs
  exact (hk j).mono fun _ hn => hj hn

theorem diag_self (v : Filter ι) [v.IsCountablyGenerated] :
    ∀ᶠ k in u.diag v, Tendsto k u.l v :=
  u.diag_tendsto (f := fun i _ => i) fun _ hs =>
    (eventually_mem_set.mpr hs).mono fun _ hi => Eventually.of_forall fun _ => hi

variable {f g' : ι → ℕ → ℝ}

theorem diag_le (h : ∀ᶠ i in v, u.g (f i) ≤ u.g (g' i)) :
    ∀ᶠ k in u.diag v, u.g (fun n => f (k n) n) ≤ u.g (fun n => g' (k n) n) := by
  simp only [le_iff] at *
  exact u.diag_eventually (P := fun i n => f i n ≤ g' i n) h

theorem diag_err
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in v, ∀ᶠ n in u.l, f i n < g' i n + ε) :
    ∀ᶠ k in u.diag v, u.g (fun n => f (k n) n) ≤ᵢ u.g (fun n => g' (k n) n) := by
  simp only [ale_iff]
  have h' : ∀ᶠ k in u.diag v, ∀ j, ∀ᶠ n in u.l, f (k n) n < g' (k n) n + tiny j :=
    eventually_countable_forall.mpr fun j =>
      u.diag_eventually (P := fun i n => f i n < g' i n + tiny j) (h _ (tiny_pos j))
  filter_upwards [h'] with k hk ε hε
  obtain ⟨j,hj⟩ := ((u.much_iff.mp u.tiny_much.1).eventually (gt_mem_nhds hε)).exists
  exact (hk j).mono fun _ h => lt_trans h (by gcongr)

theorem diag_ale (h : ∀ᶠ i in v, u.g (f i) ≤ᵢ u.g (g' i)) :
    ∀ᶠ k in u.diag v, u.g (fun n => f (k n) n) ≤ᵢ u.g (fun n => g' (k n) n) :=
  u.diag_err fun ε hε => h.mono fun _ hi => u.ale_iff.mp hi ε hε

theorem diag_much (h : ∀ᶠ i in v, u.g (f i) ≺ 1) :
    ∀ᶠ k in u.diag v, u.g (fun n => f (k n) n) ≺ 1 := by
  simp only [much_iff] at *
  exact u.diag_tendsto fun _ hs => h.mono fun _ hi => hi hs

/-- Maximize an internal score on a diagonal-closed domain. -/
theorem maximize {X : ℕ → Type*}
    (P : (∀ n, X n) → Prop)
    (hd : ∀ a : ℕ → (∀ n, X n), (∀ j, P (a j)) →
      ∀ᶠ k in u.diag atTop, P (fun n => a (k n) n))
    (f : (n : ℕ) → X n → ℝ)
    (B : ℝ) (hb : ∀ a, P a → u.g (fun n => f n (a n)) ≤ u.c B)
    (hi : ∃ a, P a ∧ 1 ≤ u.g (fun n => f n (a n))) :
    ∃ a, P a ∧ ∀ b, P b →
      u.g (fun n => f n (b n)) ≤ᵢ u.g (fun n => f n (a n)) := by
  let s := {r | ∃ a, P a ∧ u.c r ≤ u.g (fun n => f n (a n))}
  have sne : s.Nonempty := by
    obtain ⟨a,ha,h⟩ := hi
    rw [← u.c_one] at h
    exact ⟨1,a,ha,h⟩
  have sb : BddAbove s :=
    ⟨B, by rintro _ ⟨a,ha,h⟩; exact u.c_le_iff.mp (h.trans (hb a ha))⟩
  have bmax b (h : P b) : u.g (fun n => f n (b n)) ≤ᵢ u.c (sSup s) := by
    refine u.ale.mpr fun ε hε => ?_
    rw [← c_add]
    by_contra! h'
    exact not_lt_of_ge (le_csSup sb ⟨b,h,h'⟩) (lt_add_of_pos_right _ hε)
  have step j : ∃ a, P a ∧ u.c (sSup s - tiny j) ≤ u.g (fun n => f n (a n)) := by
    obtain ⟨_,⟨a,ha,h⟩,h'⟩ := exists_lt_of_lt_csSup sne
      (sub_lt_self _ (tiny_pos j))
    exact ⟨a,ha,(u.c_le_iff.mpr h'.le).trans h⟩
  choose a ha h using step
  obtain ⟨k,hk,hP,hscore⟩ := ((u.diag_self (atTop : Filter ℕ)).and
    ((hd a ha).and (u.diag_le (f := fun j _ => sSup s - tiny j)
      (g' := fun j n => f n (a j n)) (Eventually.of_forall h)))).exists
  refine ⟨_,hP,fun b hb' => (bmax b hb').trans ?_⟩
  have t : u.g (fun n => tiny (k n)) ≺ 1 :=
    u.much_iff.mpr (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk)
  gtrop u [hscore,t]

end OAI.NumberTheory.BSD.RADCOM.Frames.Line
