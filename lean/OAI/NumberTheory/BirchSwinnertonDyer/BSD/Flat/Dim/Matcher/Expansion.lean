module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Two unstructured expanders; peeling

Two elementary probabilistic constructions by union bound:
* A sparse graph on n points touching every dense bipartite block.
* A degree-four left regular bipartite graph on n + m points (say
  m = ⌊n/2⌋ for n ≥ 2) such that every small nonempty subset on the left has a
  neighbor of restricted degree one on the right. No degree assumption on right vertices.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Dim.Matcher
open Finset Fintype

variable {I J : Type} [Fintype I] [Fintype J]

private def prob (s : Finset I) : ℚ := s.card / (Fintype.card I : ℚ)

private lemma prob_nonneg (s : Finset I) : 0 ≤ prob s := by unfold prob; positivity

private lemma prob_univ [Nonempty I] : prob (univ : Finset I) = 1 := by
  simp only [prob, card_univ]
  rw [div_self]
  positivity

private lemma exists_notMem [Nonempty I] {s : Finset I} (h : prob s < 1) :
    ∃ i, i ∉ s := by
  by_contra! he
  rw [eq_univ_of_forall he, prob_univ] at h
  exact lt_irrefl _ h

private lemma prob_biUnion {K : Type} [DecidableEq I] {s : Finset K} {t : K → Finset I} :
    prob (s.biUnion t) ≤ ∑ k ∈ s, prob (t k) := by
  unfold prob
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (mod_cast card_biUnion_le) (by positivity)

private lemma prob_biUnion' {K : Type} [DecidableEq I] {s : Finset K} {t : K → Finset I}
    {b : ℚ} (h : ∀ k ∈ s, prob (t k) ≤ b) :
    prob (s.biUnion t) ≤ s.card * b :=
  prob_biUnion.trans <| by simpa using sum_le_sum h

private lemma prob_piFinset [DecidableEq I] (t : I → Finset J) :
    prob (piFinset t) = ∏ i, prob (t i) := by
  simp [prob, card_piFinset, prod_div_distrib]

private def confined [DecidableEq I] (s : Finset I) (t : Finset J) : Finset (I → J) :=
  piFinset fun i ↦ if i ∈ s then t else univ

private lemma mem_confined [DecidableEq I] (s : Finset I) (t : Finset J) (f : I → J) :
    f ∈ confined s t ↔ ∀ i ∈ s, f i ∈ t := by
  rw [confined, mem_piFinset]
  apply forall_congr'
  intro i; split <;> simp_all

private lemma prob_confined [DecidableEq I] [Nonempty J] (s : Finset I) (t : Finset J) :
    prob (confined s t) = prob t ^ s.card := by
  rw [confined, prob_piFinset]
  simp only [apply_ite prob, prob_univ, Fintype.prod_ite_mem, prod_const]

private lemma prob_compl [DecidableEq I] [Nonempty I] (s : Finset I) :
    prob sᶜ = 1 - prob s := by
  rw [← prob_univ (I := I)]
  unfold prob
  rw [← sub_div, card_univ, card_compl, Nat.cast_sub (card_le_univ s)]

private lemma prob_product (s : Finset I) (t : Finset J) :
    prob (s ×ˢ t) = prob s * prob t := by
  simp [prob, div_mul_div_comm]

section Dense

private def avoidRate : ℚ := 1 - 1/20000 * (1/20000)

private lemma avoidRate_nonneg : 0 ≤ avoidRate := by unfold avoidRate; norm_num

private lemma prob_lower [Nonempty I] (s : Finset I) (h : Fintype.card I < 20000 * s.card) :
    1/20000 ≤ prob s := by
  unfold prob
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast h.le

private lemma avoid_bound [Nonempty I] [DecidableEq I] (s t : Finset I) (k : ℕ)
    (hs : Fintype.card I < 20000 * s.card) (ht : Fintype.card I < 20000 * t.card) :
    prob (piFinset fun _ : Fin k ↦ (s ×ˢ t)ᶜ) ≤ avoidRate ^ k := by
  rw [prob_piFinset, prod_const, card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (prob_nonneg _) ?_ k
  rw [prob_compl, prob_product, avoidRate]
  exact sub_le_sub_left
    (mul_le_mul (prob_lower s hs) (prob_lower t ht) (by norm_num) (prob_nonneg _)) _

private lemma dense_union [Nonempty I] {D : ℕ} (h : avoidRate ^ D < 1/4)
    (pairs : Finset (Finset I × Finset I)) :
    (pairs.card : ℚ) * avoidRate ^ (D * Fintype.card I) < 1 := by
  have : DecidableEq I := Classical.typeDecidableEq _
  have c := card_le_univ pairs
  rw [card_prod,card_finset,← mul_pow] at c
  calc
    _ ≤ (2*2 : ℚ) ^ Fintype.card I * avoidRate ^ (D * Fintype.card I) :=
          mul_le_mul_of_nonneg_right (mod_cast c) (pow_nonneg avoidRate_nonneg _)
    _ = (2*2 * avoidRate^D) ^ Fintype.card I := by rw [pow_mul, mul_pow (2*2 : ℚ)]
    _ < 1 := pow_lt_one₀ (mul_nonneg (by positivity) (pow_nonneg avoidRate_nonneg _))
               (by linarith only [h]) card_pos.ne'

/-- The directed edges touch every pair of dense sets. -/
@[expose] public def Connects (edges : List (I × I)) : Prop :=
  ∀ s t : Finset I, Fintype.card I < 20000 * s.card → Fintype.card I < 20000 * t.card →
    ∃ i ∈ s, ∃ j ∈ t, (i,j) ∈ edges

public theorem exists_connecting :
    ∃ D : ℕ, ∀ (I : Type) [Fintype I] [Nonempty I],
      ∃ edges : List (I × I), edges.length = D * Fintype.card I ∧ Connects edges := by
  obtain ⟨D,hD⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℚ) < 1/4)
    (by unfold avoidRate; norm_num : avoidRate < 1)
  classical
  refine ⟨D,fun I _ _ ↦ ?_⟩
  let pairs := {p : Finset I × Finset I | Fintype.card I < 20000 * p.1.card ∧
                                           Fintype.card I < 20000 * p.2.card}.toFinset
  let bad (p : Finset I × Finset I) :=
    piFinset fun _ : Fin (D * Fintype.card I) ↦ (p.1 ×ˢ p.2)ᶜ
  have lt : prob (pairs.biUnion bad) < 1 := by
    refine lt_of_le_of_lt (prob_biUnion' ?_) (dense_union hD _)
    intro p hp
    simp only [pairs, Set.mem_toFinset, _root_.Set.mem_ofPred_eq] at hp
    exact avoid_bound p.1 p.2 _ hp.1 hp.2
  obtain ⟨f,hf⟩ := exists_notMem lt
  refine ⟨List.ofFn f, List.length_ofFn, ?_⟩
  intro s t hs ht
  by_contra! ha
  refine hf (mem_biUnion.mpr ⟨(s,t),by simp [pairs,hs,ht], ?_⟩)
  refine mem_piFinset.mpr fun k ↦ mem_compl.mpr fun h ↦ ?_
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  exact ha _ h₁ _ h₂ (List.mem_ofFn.mpr ⟨k,rfl⟩)

end Dense

section Sparse

/-- Crude entropy bound, using `k^k ≤ (2k-1)⋯k`. -/
private lemma count_k_sets (n k : ℕ) (hk : 0 < k) :
    (n.choose k : ℚ) ≤ (4 * n / k)^k := by
  have u : (k : ℚ)^k / k.factorial ≤ 4^k := by
    have a := Nat.pow_le_choose (α := ℚ) k (2*k-1)
    rw [show 2*k-1+1-k=k by omega] at a
    refine a.trans ?_
    norm_cast
    calc
      _ ≤ 2^(2*k-1) := Nat.choose_le_two_pow _ _
      _ ≤ 2^(2*k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4^k := by rw [pow_mul]; rfl
  rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((n : ℚ)^k / k.factorial) * (k : ℚ)^k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div ..) (by positivity)
    _ = ((k : ℚ)^k / k.factorial) * (n : ℚ)^k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right u (by positivity)

private lemma ratio_bound {n m k : ℚ} (hn : n ≤ 3*m) (hk : 0 < k) (h : 10000*k ≤ n) :
    4*n/k * (4*m/(2*k))^2 * (2*k/m)^4 ≤ 1/4 := by
  have hm : 0 < m := by linarith
  calc
    _ = 256*n*k/m^2 := by field_simp; ring
    _ ≤ 1/4 := by
      have a := mul_le_mul hn (h.trans hn) (by positivity) (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [a, sq_nonneg m]

/-- An elementary estimate of the union bound for fixed k. -/
private lemma sparse_count {n m k : ℕ} (hn : n ≤ 3*m) (hk : 0 < k) (h : 10000*k ≤ n) :
    (n.choose k : ℚ) * (m.choose (2*k)) * (2*k/m : ℚ)^(4*k) ≤ (1/4)^k := by
  calc
    _ ≤ (4*n/k)^k * (4*m/(2*k))^(2*k) * (2*k/m : ℚ)^(4*k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul (count_k_sets _ _ hk) ?_ (by positivity) (by positivity)
        simpa using count_k_sets m (2*k) (by omega)
    _ ≤ _ := by
        rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity)
          (ratio_bound (mod_cast hn) (mod_cast hk) (mod_cast h)) _

section

variable [DecidableEq I] [DecidableEq J]

private def failure (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (k : ℕ) : Finset (I × Fin 4 → J) :=
  ((powersetCard k univ) ×ˢ (powersetCard (2*k) univ)).biUnion
    fun st ↦ confined (st.1 ×ˢ univ) st.2

private lemma prob_failure [Nonempty J]
    (hn : Fintype.card I ≤ 3 * Fintype.card J)
    (k : ℕ) (hk : 0 < k) (h : 10000 * k ≤ Fintype.card I) :
    prob (failure I J k) ≤ (1/4)^k := by
  unfold failure
  refine (prob_biUnion' (b := (2*k/(Fintype.card J) : ℚ)^(4*k)) ?_).trans ?_
  · rintro ⟨s,t⟩ hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    simp only [mem_powersetCard] at hs ht
    rw [prob_confined, prob, card_product, Finset.card_fin, hs.2, ht.2, mul_comm k 4,
        Nat.cast_mul, Nat.cast_ofNat]
  · rw [card_product, card_powersetCard, card_powersetCard, card_univ, card_univ, Nat.cast_mul]
    exact sparse_count hn hk h

/-- Exists a graph expanding every small nonempty set by a factor > 2. -/
private lemma expands [Nonempty J] (hn : Fintype.card I ≤ 3 * Fintype.card J) :
    ∃ g : I × Fin 4 → J, ∀ s : Finset I, 0 < s.card → 10000 * s.card ≤ Fintype.card I →
      2 * s.card < ((s ×ˢ univ).image g).card := by
  let sizes := Ico 1 (Fintype.card I / 10000 + 1)
  have lt : prob (sizes.biUnion (failure I J)) < 1 := by
    refine prob_biUnion.trans_lt ?_
    refine lt_of_le_of_lt (b := ∑ k ∈ sizes, (1/4 : ℚ)^k) (sum_le_sum ?_) ?_
    · intro k hk
      obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
      exact prob_failure hn k hk1 (by omega)
    · exact (geom_sum_Ico_le_of_lt_one (by positivity) (by norm_num)).trans_lt (by norm_num)
  obtain ⟨g,hg⟩ := exists_notMem lt
  refine ⟨g,fun s spos small ↦ ?_⟩
  by_contra! few
  obtain ⟨t,sub,num⟩ := exists_superset_card_eq few (by omega)
  refine hg (mem_biUnion.mpr ⟨s.card, mem_Ico.mpr (by omega), ?_⟩)
  refine mem_biUnion.mpr ⟨(s,t), ?_, (mem_confined ..).mpr fun a ha ↦ sub (mem_image_of_mem _ ha)⟩
  simp [num]

end

/-- Degree-four graph whose restriction to any small nonempty set
has a *singleton fiber* (some right vertex is hit by exactly one
arc from that set). -/
@[expose] public def Peelable (g : I × Fin 4 → J) : Prop :=
  ∀ s : Finset I, s.Nonempty → 10000 * s.card ≤ Fintype.card I →
    ∃ a : I × Fin 4, a.1 ∈ s ∧ ∀ b, b.1 ∈ s → g b = g a → b = a

public theorem exists_peelable [Nonempty J] (hn : Fintype.card I ≤ 3 * Fintype.card J) :
    ∃ g : I × Fin 4 → J, Peelable g := by
  classical
  obtain ⟨g,hg⟩ := expands hn
  refine ⟨g,fun s hne small ↦ ?_⟩
  let arcs := s ×ˢ (univ : Finset (Fin 4))
  let T := arcs.image g
  have lt : 2 * s.card < T.card := hg s (card_pos.mpr hne) small
  by_contra! none
  have maps : Set.MapsTo g ↑arcs ↑T := fun _ ha ↦ mem_image_of_mem _ ha
  have le : ∑ _ ∈ T, 2 ≤ arcs.card := by
    rw [card_eq_sum_card_fiberwise maps]
    refine sum_le_sum fun j hj ↦ ?_
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    obtain ⟨b,hb,e,ne⟩ := none a (mem_product.mp ha).1
    exact one_lt_card.mpr
      ⟨b, mem_filter.mpr ⟨mem_product.mpr ⟨hb,mem_univ _⟩,e⟩, a, mem_filter.mpr ⟨ha,rfl⟩, ne⟩
  change _ ≤ (s ×ˢ _).card at le
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_product, Finset.card_fin] at le
  omega

end Sparse
end BSD.Flat.Dim.Matcher

/-! ## Peeling

On a peelable graph `g` with sparse mask of active inputs, match
each active input to an output by choosing one of its four arcs.
The rule applies also without assumptions: either match a given active
input to an output, or leave it unmatched.

Use ordinary parallel "peeling": in each round remove the inputs having
some output of which they are the only remaining source (with a unique arc).
The corresponding peeling-times satisfy a fixed point equation.
We use directly its unique solution, and will certify it locally via
the equation (no need for n rounds of computation).

Time of inactive: zero.
Time of active: one plus min over four arcs, of max time of any
*other* arc to that output. Times saturate at n+1.

Match an input when it has an arc such that all competitors have
strictly smaller time; choose the first such arc. -/

@[expose] public section

namespace BSD.Flat.Dim.Matcher
open Finset

variable {A I J : Type}

def fiber [Fintype A] [DecidableEq J] (g : A → J) (j : J) : Finset A :=
  univ.filter fun a ↦ g a = j

@[simp] lemma mem_fiber [Fintype A] [DecidableEq J] (g : A → J) (j : J) (a : A) :
    a ∈ fiber g j ↔ g a = j := by simp [fiber]

def min4 (x : Fin 4 → ℕ) : ℕ :=
  min (min (x 0) (x 1)) (min (x 2) (x 3))

lemma min4_le_iff (x : Fin 4 → ℕ) (k : ℕ) : min4 x ≤ k ↔ ∃ d, x d ≤ k := by
  simp [min4, Fin.exists_fin_succ]

variable [Fintype I] [DecidableEq I] [DecidableEq J] (g : I × Fin 4 → J) (mask : I → Bool)

def delay (t : I → ℕ) (a : I × Fin 4) : ℕ :=
  ((fiber g (g a)).erase a).sup fun b ↦ t b.1

lemma delay_le_iff (t : I → ℕ) (a : I × Fin 4) (k : ℕ) :
    delay g t a ≤ k ↔ ∀ b, b ≠ a → g b = g a → t b.1 ≤ k := by
  simp [delay, Finset.sup_le_iff]

lemma delay_bound {t : I → ℕ} {k : ℕ} (h : ∀ i, t i ≤ k) (a : I × Fin 4) :
    delay g t a ≤ k :=
  (delay_le_iff ..).mpr fun _ _ _ ↦ h _

def tick (t : I → ℕ) (i : I) : ℕ :=
  if mask i then min (Fintype.card I + 1) (min4 (fun d ↦ delay g t (i,d)) + 1)
  else 0

lemma tick_bound (t : I → ℕ) (i : I) : tick g mask t i ≤ Fintype.card I + 1 := by
  unfold tick; split
  · exact min_le_left ..
  · exact Nat.zero_le _

lemma tick_zero (t : I → ℕ) (i : I) : tick g mask t i ≤ 0 ↔ mask i = false := by
  cases h : mask i <;> simp [tick,h]

lemma tick_le (t : I → ℕ) (i : I) (k : ℕ) :
    tick g mask t i ≤ k+1 ↔
      (mask i = false ∨ Fintype.card I ≤ k ∨ ∃ d, delay g t (i,d) ≤ k) := by
  cases h : mask i <;> simp [tick,h,min4_le_iff]

-- Synchronization in bounded time. Two trajectories agree on comparisons
-- to k after any number of steps greater than k.
private lemma tick_sync (k : ℕ) (t u : I → ℕ) (n : ℕ) (kn : k < n) (i : I) :
    ((tick g mask)^[n] t i ≤ k ↔ (tick g mask)^[n] u i ≤ k) := by
  induction k generalizing n i with
  | zero =>
    obtain _|n := n; · omega
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tick_zero, tick_zero]
  | succ k ih =>
    obtain _|n := n; · omega
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tick_le, tick_le]
    simp only [delay_le_iff, ih n (by omega)]

private lemma tick_same (t u : I → ℕ) :
    (tick g mask)^[Fintype.card I+2] t = (tick g mask)^[Fintype.card I+2] u := by
  funext i
  have lt (x) : (tick g mask)^[Fintype.card I+2] x i < Fintype.card I+2 := by
    rw [Function.iterate_succ_apply']
    exact Nat.lt_succ_of_le (tick_bound ..)
  exact le_antisymm ((tick_sync g mask _ t u _ (lt u) i).mpr le_rfl)
                    ((tick_sync g mask _ u t _ (lt t) i).mpr le_rfl)

@[no_expose] def peelTime : I → ℕ := (tick g mask)^[Fintype.card I+2] (fun _ ↦ 0)

lemma tick_peelTime : tick g mask (peelTime g mask) = peelTime g mask := by
  unfold peelTime
  rw [← Function.iterate_succ_apply' (tick g mask), Function.iterate_succ_apply]
  exact tick_same ..

lemma peelTime_unique (x : I → ℕ) (h : tick g mask x = x) : x = peelTime g mask :=
  (Function.iterate_fixed h _).symm.trans (tick_same ..)

lemma peelTime_bound (i : I) : peelTime g mask i ≤ Fintype.card I + 1 := by
  rw [← tick_peelTime]; exact tick_bound ..

lemma peelTime_pos (i : I) : 0 < peelTime g mask i ↔ mask i = true := by
  rw [← tick_peelTime, ← not_le, tick_zero, Bool.not_eq_false]

lemma peelTime_le (i : I) (k : ℕ) :
    peelTime g mask i ≤ k+1 ↔
      (mask i = false ∨ Fintype.card I ≤ k ∨ ∃ d, delay g (peelTime g mask) (i,d) ≤ k) := by
  simpa only [tick_peelTime] using tick_le g mask (peelTime g mask) i k

def support : Finset I := univ.filter fun i ↦ mask i

omit [DecidableEq I] in
@[simp] lemma mem_support (i : I) : i ∈ support mask ↔ mask i = true := by simp [support]

def Sparse : Prop := 10000 * (support mask).card ≤ Fintype.card I

lemma all_peel (h : Peelable g) (hs : Sparse mask) (i : I) :
    peelTime g mask i ≤ Fintype.card I := by
  let left k := univ.filter fun j ↦ k < peelTime g mask j
  have mem {k j} : j ∈ left k ↔ k < peelTime g mask j := by simp [left]
  have bound (k : ℕ) (ne : (left k).Nonempty) : (left k).card + k ≤ Fintype.card I := by
    induction k with
    | zero => exact card_le_univ _
    | succ k ih =>
      have step : left (k+1) ⊆ left k := fun _ ha ↦
        mem.mpr (lt_trans (Nat.lt_succ_self k) (mem.mp ha))
      have ne' : (left k).Nonempty := ne.mono step
      have sub : left k ⊆ support mask := fun _ ha ↦
        (mem_support ..).mpr ((peelTime_pos ..).mp (Nat.zero_le k |>.trans_lt (mem.mp ha)))
      obtain ⟨⟨j,d⟩,ha,unq⟩ := h (left k) ne'
        ((Nat.mul_le_mul_left _ (card_le_card sub)).trans hs)
      have ss : left (k+1) ⊂ left k := by
        refine (ssubset_iff_of_subset step).mpr ⟨j,ha,?_⟩
        rw [mem, not_lt, peelTime_le]
        right; right; refine ⟨d, (delay_le_iff ..).mpr fun b hb he ↦ ?_⟩
        exact not_lt.mp fun hh ↦ hb (unq b (mem.mpr hh) he)
      specialize ih ne'
      have := card_lt_card ss
      omega
  by_contra! late
  have ne : (left (Fintype.card I)).Nonempty := ⟨i,mem.mpr late⟩
  have := bound _ ne
  have := card_pos.mpr ne
  omega

/-- Light up just the first active bit, if any. -/
def earliest (x : Fin 4 → Bool) (d : Fin 4) : Bool :=
  decide (x d = true ∧ ∀ e, x e = true → d ≤ e)

lemma earliest_eq (x : Fin 4 → Bool) (d : Fin 4) :
    earliest x d =
      decide ((fun e ↦ if e ≤ d then x e else false) = fun e ↦ decide (e = d)) := by
  rw [earliest, decide_eq_decide]
  constructor
  · rintro ⟨hd,h⟩
    funext e
    rcases lt_trichotomy e d with l|rfl|g
    · have : x e = false := Bool.eq_false_iff.mpr fun he ↦ l.not_ge (h e he)
      simp [this,l.ne]
    · simp [hd]
    · simp [g.not_ge,g.ne']
  · intro h
    refine ⟨by simpa using congrFun h d, fun e he ↦ ?_⟩
    by_contra! lt
    simpa [he,lt.le,lt.ne] using congrFun h e

lemma earliest_spec (x : Fin 4 → Bool) (d : Fin 4) (h : earliest x d = true) :
    x d = true ∧ ∀ e, x e = true → d ≤ e := by simpa [earliest] using h

lemma earliest_exists (x : Fin 4 → Bool) (h : ∃ d, x d = true) :
    ∃ d, earliest x d = true := by
  have ne : (support x).Nonempty := by simpa [Finset.Nonempty] using h
  refine ⟨(support x).min' ne, decide_eq_true ?_⟩
  exact ⟨(mem_support ..).mp (min'_mem _ _), fun e he ↦ min'_le _ _ ((mem_support ..).mpr he)⟩

def available (t : I → ℕ) (i : I) (d : Fin 4) : Bool :=
  decide (delay g t (i,d) < t i)

/-- Select first available arc at each input, yielding a partial matching.
A competitor at its output has strictly smaller time, so two selected
arcs cannot share an output. -/
def selected (a : I × Fin 4) : Bool :=
  earliest (available g (peelTime g mask) a.1) a.2

lemma delay_lt (a) (ha : selected g mask a = true) :
    delay g (peelTime g mask) a < peelTime g mask a.1 :=
  of_decide_eq_true (earliest_spec _ _ ha).1

lemma competitor_lt {a b} (ha : selected g mask a = true) (hne : b ≠ a) (h : g b = g a) :
    peelTime g mask b.1 < peelTime g mask a.1 :=
  lt_of_le_of_lt ((delay_le_iff ..).mp le_rfl b hne h) (delay_lt _ _ _ ha)

/-- Map is injective on support. -/
def Separates (dst : A → J) (used : A → Bool) : Prop :=
  ∀ ⦃a b⦄, used a = true → used b = true → dst a = dst b → a = b

structure Valid (src : A → I) (dst : A → J) (mask : I → Bool) (used : A → Bool) : Prop where
  src_sep : Separates src used
  dst_sep : Separates dst used
  active : ∀ a, used a = true → mask (src a) = true

def Covers (src : A → I) (mask : I → Bool) (used : A → Bool) : Prop :=
  ∀ i, mask i = true → ∃ a, used a = true ∧ src a = i

theorem selected_valid : Valid Prod.fst g mask (selected g mask) where
  src_sep := by
    rintro ⟨i,d⟩ ⟨j,e⟩ h k (rfl : i = j)
    obtain ⟨hd,ld⟩ := earliest_spec _ _ h
    obtain ⟨he,le⟩ := earliest_spec _ _ k
    exact Prod.ext rfl (le_antisymm (ld _ he) (le _ hd))
  dst_sep := by
    intro a b ha hb e
    by_contra ne
    exact (competitor_lt _ _ ha (Ne.symm ne) e.symm).not_gt (competitor_lt _ _ hb ne e)
  active a ha := (peelTime_pos ..).mp (Nat.zero_le _ |>.trans_lt (delay_lt _ _ _ ha))

theorem selected_covers (h : Peelable g) (hs : Sparse mask) :
    Covers Prod.fst mask (selected g mask) := by
  intro i hi
  have avail : ∃ d, available g (peelTime g mask) i d = true := by
    have pos : 0 < peelTime g mask i := (peelTime_pos ..).mpr hi
    have le := all_peel g mask h hs i
    let k := peelTime g mask i - 1
    rcases (peelTime_le g mask i k).mp (by dsimp [k]; omega) with hh|hh|⟨d,hd⟩
    · simp [hi] at hh
    · unfold k at hh; omega
    · exact ⟨d,decide_eq_true (hd.trans_lt (by unfold k; omega))⟩
  obtain ⟨d,hd⟩ := earliest_exists _ avail
  exact ⟨(i,d), hd, rfl⟩

end BSD.Flat.Dim.Matcher

end
end OAI.NumberTheory.BirchSwinnertonDyer
