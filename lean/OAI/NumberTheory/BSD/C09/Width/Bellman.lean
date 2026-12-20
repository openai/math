module

public import OAI.NumberTheory.BSD.C09.Rect
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace OAI.NumberTheory.BSD.C09.Width
open HeckeWeil.AR
open Filter Topology

variable {A B C : Type*} [RankLat A] [RankLat B] [RankLat C]

@[expose] public section

/-- `Kills f k a` means that `a` disappears when intersected with `k`
successive generic slot kernels from filter `f`. -/
def Kills (f : Filter A) : ℕ → A → Prop
  | 0, a => a = ⊥
  | k + 1, a => ∀ᶠ u in f, Kills f k (a ⊓ u)

/-- A slot supply: generic kernels, with a limiting image rate against
any fixed (regular) test. -/
structure Slots (A : Type*) [RankLat A] where
  Good : A → Prop
  inf : ∀ {x y}, Good x → Good y → Good (x ⊓ y)
  f : Filter A
  neBot : f.NeBot
  eventually_good : ∀ᶠ u in f, Good u
  generic : ∀ x, Good x → ∃ p, Tendsto (gap x) f (𝓝 p)

attribute [instance] Slots.neBot

/-- A generic left kernel can be reached from `⊤` in finitely many
descending steps. In each step `u ≥ u'`, `d`, after imposing `u`,
maps into some corresponding right kernel `v` modulo `u'`.
All the corresponding right kernels may be required generic. -/
def Matches (p : Rect A B C) (d : C) (f : Filter A) (g : Filter B) : Prop :=
  ∀ s ∈ g, ∀ᶠ x in f, Relation.ReflTransGen
    (fun u u' => u' ≤ u ∧ ∃ v ∈ s, d ⊓ p.left u ≤ p.cross u' v)
    ⊤ x

lemma Kills.mono {f : Filter A} {k : ℕ} {x y : A} (hx : Kills f k x)
    (h : y ≤ x) : Kills f k y := by
  induction k generalizing x y with
  | zero =>
    rw [Kills] at hx ⊢
    exact bot_unique (h.trans hx.le)
  | succ k ih =>
    rw [Kills] at hx ⊢
    exact hx.mono fun _ hu => ih hu (inf_le_inf_right _ h)

/-- Dot product with one array reversed. -/
def conv (n : ℕ) (P Q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, P i * Q (n - 1 - i)

lemma conv_comm (n : ℕ) (P Q : ℕ → ℝ) : conv n P Q = conv n Q P := by
  unfold conv
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [show n - 1 - (n - 1 - i) = i by omega, mul_comm]

end

/-! ## The rate is at least the average -/

namespace Slots

variable (S : Slots A)

def rate (x : A) := limUnder S.f (gap x)

lemma tendsto_rate {x} (hx : S.Good x) :
    Tendsto (gap x) S.f (𝓝 (S.rate x)) :=
  tendsto_nhds_limUnder (S.generic _ hx)

lemma rate_mono {x y} (hx : S.Good x) (hy : S.Good y) (h : x ≤ y) :
    S.rate x ≤ S.rate y :=
  le_of_tendsto_of_tendsto' (S.tendsto_rate hx) (S.tendsto_rate hy) (gap_mono_left h)

lemma len_le_mul_rate {x} (hx : S.Good x) {k} (h : Kills S.f k x) :
    len x ≤ k * S.rate x := by
  induction k generalizing x with
  | zero =>
    rw [Kills] at h
    simp [h]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_le_iff_le_add']
    apply ge_of_tendsto (S.tendsto_rate hx)
    rw [Kills] at h
    filter_upwards [h, S.eventually_good] with u hu gu
    rw [gap_eq, sub_le_sub_iff_left]
    have g := S.inf hx gu
    exact (ih g hu).trans (mul_le_mul_of_nonneg_left
      (S.rate_mono g hx inf_le_left) (Nat.cast_nonneg _))

end Slots

/-! ## Rectangles along diagonals -/

open Finset (range)

/-- Splitting a gap by an intermediate larger denominator. -/
lemma split {x' x y y' : C} (hx : x' ≤ x) (hy : x ⊓ y ≤ y') (h : x' ≤ y') :
    gap x y' + gap x' y ≤ gap x y := by
  calc
    _ ≤ gap x y' + gap (x ⊓ y') y :=
      add_le_add le_rfl (gap_mono_left (le_inf hx h) _)
    _ = _ := by rw [gap_eq, gap_eq, gap_eq, inf_right_comm, inf_eq_left.mpr hy]; ring

def pay (n : ℕ) (d : C) (z : ℕ → C) := ∑ i ∈ range n, gap (z i) d

/-- Rectangles from two lists of cuts, sitting in a third list according to
the sum of their indices. Lower bound the total image of the third list modulo
any cross (totaling through level n−1 on the right, using only the
diagonal i+j=n−1 on the left). -/
lemma rectangles (p : Rect A B C)
    (x : ℕ → A) (y : ℕ → B) (z : ℕ → C)
    (hz : ∀ i j, p.box (x i) (y j) ≤ z (i + j))
    (n : ℕ) (u : A) (v : B) :
    conv n (fun i => gap (x i) u) (fun j => gap (y j) v) ≤ pay n (p.cross u v) z := by
  -- Strip off y 0, recursing modulo the resulting larger denominator.
  induction n generalizing y z v with
  | zero => simp [conv, pay]
  | succ n ih =>
    let w := y 0 ⊔ v
    let score := ∑ i ∈ range (n + 1), gap (x i) u * gap (y 0) v
    calc
      _ ≤ conv n (fun i => gap (x i) u) (fun j => gap (y (j + 1)) w) + score := by
        unfold conv score
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
          ← Finset.sum_add_distrib, show n + 1 - 1 - n = 0 by omega]
        refine add_le_add (Finset.sum_le_sum fun i hi => ?_) le_rfl
        have hi' := Finset.mem_range.mp hi
        rw [← mul_add, show n + 1 - 1 - i = n - 1 - i + 1 by omega]
        apply mul_le_mul_of_nonneg_left _ (gap_nonneg ..)
        simpa only [w, gap_sup] using gap_triangle (y (n - 1 - i + 1)) w v
      _ ≤ pay n (p.cross u w) (fun i => z (i + 1)) + score :=
        add_le_add (ih _ _ (fun i j => hz i (j + 1)) w) le_rfl
      _ ≤ pay (n + 1) (p.cross u w) z + score := by
        unfold pay
        rw [Finset.sum_range_succ']
        exact add_le_add (le_add_of_nonneg_right (gap_nonneg ..)) le_rfl
      _ ≤ pay (n + 1) (p.cross u v) z := by
        unfold pay score
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        rw [← p.gap_box_cross]
        exact split (hz i 0) (inf_le_right.trans (p.cross_mono le_rfl le_sup_right))
          ((p.box_le_right _ _).trans ((p.right_mono le_sup_left).trans le_sup_right))

/-! ## What we earn when spending a left slot -/

section

variable {p : Rect A B C} {d : C} {f : Filter A} {g : Filter B}
  {x : ℕ → A} {y : ℕ → B} {z : ℕ → C}

lemma rectangles_refine (hz : ∀ i j, p.box (x i) (y j) ≤ z (i + j)) (u : A) (i j : ℕ) :
    p.box (x i ⊓ u) (y j) ≤ z (i + j) ⊓ p.left u := by
  rw [inf_comm (x i), ← p.left_inf_box, inf_comm]
  exact inf_le_inf_right _ (hz i j)

/-- Given estimates `q` on the cost of taking a right step (how much of
the right cuts disappears), we get a lower bound on earnings from a left
step in terms of its cost. Follow the fine subdivision of a left step
provided by `Matches`; at each substep, the potential drop is bounded
from below by a joint image using the matching right step. -/
lemma earn (h : Matches p d f g)
    (hz : ∀ i j, p.box (x i) (y j) ≤ z (i + j))
    (n : ℕ) (q : ℕ → ℝ) (hq : ∀ᶠ v in g, ∀ j < n, q j ≤ gap (y j) v) :
    ∀ᶠ u in f, conv n (fun i => gap (x i) u) q +
      pay n d (fun i => z i ⊓ p.left u) ≤ pay n d z := by
  filter_upwards [h _ hq] with u hu
  induction hu with
  | refl => simp [conv, gap_of_le]
  | @tail u u' _ hu ih =>
    obtain ⟨hu, v, hv, hd⟩ := hu
    have hp :
        pay n (p.cross u' v) (fun i => z i ⊓ p.left u) +
        pay n d (fun i => z i ⊓ p.left u') ≤
          pay n d (fun i => z i ⊓ p.left u) := by
      unfold pay
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      refine split (inf_le_inf_left _ (p.left_mono hu)) ?_ (inf_le_right.trans le_sup_left)
      exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans hd
    apply le_trans _ ih
    apply le_trans _ (add_le_add le_rfl hp)
    rw [← add_assoc]
    refine add_le_add ?_ le_rfl
    apply le_trans _ (add_le_add le_rfl (rectangles p _ _ _ (rectangles_refine hz u) n u' v))
    unfold conv
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hs : gap (x i) u' = gap (x i) u + gap (x i ⊓ u) u' := by
      rw [gap_eq, gap_eq, gap_eq, inf_assoc, inf_eq_right.mpr hu]
      ring
    dsimp only
    rw [hs, add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv _ (by omega)) (gap_nonneg ..))

end

lemma tendsto_conv {ι : Type*} {f : Filter ι}
    {x y : ι → ℕ → ℝ} {X Y : ℕ → ℝ}
    (n : ℕ)
    (hx : ∀ i, Tendsto (fun t => x t i) f (𝓝 (X i)))
    (hy : ∀ j, Tendsto (fun t => y t j) f (𝓝 (Y j))) :
    Tendsto (fun t => conv n (x t) (y t)) f (𝓝 (conv n X Y)) :=
  tendsto_finsetSum _ fun i _ => (hx i).mul (hy _)

section
variable {p : Rect A B C} {d : C} {S : Slots A} {T : Slots B}
  {x : ℕ → A} {y : ℕ → B} {z : ℕ → C} {n : ℕ}

lemma earn_limit (h : Matches p d S.f T.f)
    (hz : ∀ i j, p.box (x i) (y j) ≤ z (i + j))
    (hx : ∀ i, S.Good (x i)) (hy : ∀ i, T.Good (y i))
    {a b : ℝ} (ha : 0 ≤ a)
    (ih : ∀ᶠ u in S.f, b * conv n (fun i => len (x i ⊓ u)) (len ∘ y) ≤
      a * pay n d (fun i => z i ⊓ p.left u)) :
    a * conv n (S.rate ∘ x) (T.rate ∘ y) +
      b * conv n ((len ∘ x) - (S.rate ∘ x)) (len ∘ y) ≤ a * pay n d z := by
  let q (ε : ℝ) (j : ℕ) := T.rate (y j) - ε
  have hlim : Tendsto (fun ε => conv n (S.rate ∘ x) (q ε)) (𝓝[>] 0)
      (𝓝 (conv n (S.rate ∘ x) (T.rate ∘ y))) := by
    refine tendsto_conv _ (fun _ => tendsto_const_nhds) ?_
    intro j
    simpa using (tendsto_const_nhds (x := T.rate (y j))).sub
      (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  apply le_of_tendsto ((hlim.const_mul a).add_const _)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hq : ∀ᶠ v in T.f, ∀ j < n, q ε j ≤ gap (y j) v :=
    (eventually_all_finite (Set.finite_Iio n)).mpr fun j _ =>
      (T.tendsto_rate (hy j)).eventually (le_mem_nhds (sub_lt_self _ hε))
  have hg : Tendsto (fun u => conv n (fun i => gap (x i) u) (q ε)) S.f
      (𝓝 (conv n (S.rate ∘ x) (q ε))) :=
    tendsto_conv _ (fun i => S.tendsto_rate (hx i)) (fun _ => tendsto_const_nhds)
  have hr : Tendsto (fun u => conv n (fun i => len (x i ⊓ u)) (len ∘ y)) S.f
      (𝓝 (conv n ((len ∘ x) - (S.rate ∘ x)) (len ∘ y))) := by
    refine tendsto_conv _ ?_ (fun _ => tendsto_const_nhds)
    intro i
    simpa only [gap_eq, sub_sub_cancel, Pi.sub_apply, Function.comp_apply] using
      (S.tendsto_rate (hx i)).const_sub (len (x i))
  apply le_of_tendsto ((hg.const_mul a).add (hr.const_mul b))
  filter_upwards [earn h hz n _ hq, ih] with u hu hi
  exact (add_le_add le_rfl hi).trans
    ((mul_add ..).ge.trans (mul_le_mul_of_nonneg_left hu ha))

end

/-! ## Bellman algebra

If we can exhaust the left by k steps and the right by l steps,
then our target factor is

   f(k,l) = (k+l−1)/(k·l).

For one pair (matched indices in a convolution), write x, y
for the current lengths and p, q for the costs of a step.
By the induction hypothesis, the left step gives credit at least

   p·q + f(k−1,l)·(x−p)·y,

the right step similarly. Average these two bounds with weights k−1,l−1.
This averts both the risk of spending the left too quickly
(left step with large p) and of spending the right too quickly:
the result is

   p·q + (x−p)·y/l + (y−q)·x/k
    = f(k,l)·x·y + (p−x/k)(q−y/l)
    ≥ f(k,l)·x·y

since the cost of a step is at least average.

We do the same algebra clearing denominators and summing.
(For the induction we use k,l slightly larger than the actual number
of steps, then take limits; this avoids special treatment of k=l=1.)
-/

lemma mix {n : ℕ} {x y p q : ℕ → ℝ} {P k l : ℝ}
    (hk : 1 < k) (hl : 1 < l)
    (hp : ∀ i < n, x i ≤ k * p i)
    (hq : ∀ i < n, y i ≤ l * q i)
    (left : (k - 1) * l * conv n p q + (k + l - 2) * conv n (x - p) y ≤ (k - 1) * l * P)
    (right : (l - 1) * k * conv n q p + (l + k - 2) * conv n (y - q) x ≤ (l - 1) * k * P) :
    (k + l - 1) * conv n x y ≤ k * l * P := by
  have aux : (k + l - 1) * conv n x y ≤ k * l * conv n p q +
      k * conv n (x - p) y + l * conv n x (y - q) := by
    simp only [conv, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hj : n - 1 - i < n := by omega
    linarith only [mul_nonneg (sub_nonneg.mpr (hp i hi')) (sub_nonneg.mpr (hq _ hj))]
  apply aux.trans
  rw [conv_comm _ q, conv_comm _ (y - q)] at right
  apply le_of_mul_le_mul_left _ (show 0 < k + l - 2 by linarith only [hk, hl])
  linarith only [
    mul_le_mul_of_nonneg_left left (zero_le_one.trans hk.le),
    mul_le_mul_of_nonneg_left right (zero_le_one.trans hl.le)]

/-! ## Induction -/

structure Ready (S : Slots A) (n : ℕ) (x : ℕ → A) (k : ℕ) : Prop where
  good (i) : S.Good (x i)
  kills (i) : i < n → Kills S.f k (x i)

lemma Ready.step {S : Slots A} {n k : ℕ} {x} (h : Ready S n x (k + 1)) :
    ∀ᶠ u in S.f, Ready S n (fun i => x i ⊓ u) k := by
  have hk : ∀ᶠ u in S.f, ∀ i < n, Kills S.f k (x i ⊓ u) :=
    (eventually_all_finite (Set.finite_Iio n)).mpr fun i hi => by
      simpa only [Kills] using h.kills i hi
  filter_upwards [S.eventually_good, hk] with u hu hku
  exact ⟨fun i => S.inf (h.good i) hu, hku⟩

lemma Ready.cost {S : Slots A} {n k : ℕ} {x} (h : Ready S n x k)
    {K : ℝ} (hK : k ≤ K) : ∀ i < n, (len ∘ x) i ≤ K * (S.rate ∘ x) i := by
  intro i hi
  have hg := h.good i
  apply (S.len_le_mul_rate hg (h.kills i hi)).trans
  exact mul_le_mul_of_nonneg_right hK
    (ge_of_tendsto' (S.tendsto_rate hg) (gap_nonneg _))

lemma Ready.zero {S : Slots A} {n : ℕ} {x} (h : Ready S n x 0) (Y : ℕ → ℝ) :
    conv n (len ∘ x) Y = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have := h.kills i (Finset.mem_range.mp hi)
  rw [Kills] at this
  simp [this]

lemma base {n : ℕ} {x y : ℕ → ℝ} (h : conv n x y = 0) {K L : ℝ}
    {k l : ℕ} (hK : k < K) (hL : l < L) (d : C) (z : ℕ → C) :
    (K + L - 1) * conv n x y ≤ K * L * pay n d z := by
  rw [h, mul_zero]
  exact mul_nonneg (mul_nonneg ((Nat.cast_nonneg k).trans hK.le)
      ((Nat.cast_nonneg l).trans hL.le))
    (Finset.sum_nonneg (fun _ _ => gap_nonneg ..))

variable {p : Rect A B C} {d : C} {S : Slots A} {T : Slots B}
  {x : ℕ → A} {y : ℕ → B} {z : ℕ → C} {n : ℕ}

lemma bellman_aux (h : Matches p d S.f T.f) (h' : Matches p.swap d T.f S.f)
    {k l : ℕ} (hx : Ready S n x k) (hy : Ready T n y l)
    (hz : ∀ i j, p.box (x i) (y j) ≤ z (i + j))
    {K L : ℝ} (hK : k < K) (hL : l < L) :
    (K + L - 1) * conv n (len ∘ x) (len ∘ y) ≤ K * L * pay n d z := by
  induction k generalizing x y z K L l with
  | zero => exact base (hx.zero _) hK hL _ _
  | succ k ihK =>
    induction l generalizing y z L with
    | zero =>
      rw [conv_comm]
      exact base (hy.zero _) hK hL _ _
    | succ l ihL =>
      have kK : k < K - 1 := lt_sub_iff_add_lt.mpr (by simpa using hK)
      have lL : l < L - 1 := lt_sub_iff_add_lt.mpr (by simpa using hL)
      have K1 : 1 < K := sub_pos.mp ((Nat.cast_nonneg k).trans_lt kK)
      have L1 : 1 < L := sub_pos.mp ((Nat.cast_nonneg l).trans_lt lL)
      apply mix K1 L1 (hx.cost hK.le) (hy.cost hL.le)
      · apply earn_limit h hz hx.good hy.good (by positivity)
        filter_upwards [hx.step] with u hu
        rw [show K + L - 2 = (K - 1) + L - 1 by ring]
        exact ihK hu hy (rectangles_refine hz u) kK hL
      · have hz' : ∀ j i, p.swap.box (y j) (x i) ≤ z (j + i) := by
          intro j i
          rw [Rect.swap_box, Nat.add_comm]
          exact hz i j
        apply earn_limit h' hz' hy.good hx.good (by positivity)
        filter_upwards [hy.step] with v hv
        rw [show L + K - 2 = K + (L - 1) - 1 by ring, conv_comm, mul_comm (L - 1) K]
        refine ihL hv ?_ lL
        intro i j
        rw [inf_comm (y j), ← Rect.right_inf_box, inf_comm]
        exact inf_le_inf_right _ (hz i j)

/--
Two-sided depletion bound.

Two lists of cuts `x`, `y` in the factors; every rectangle formed
from them sits inside `z` at the sum of the indices. Suppose we have
matching slot supplies in the two factors (relative to a target `d`),
such that k resp. l slots suffice to exhaust any one cut in the
corresponding list. For k,l positive, a lower bound for the total gap of z (through
level n−1, against d) is `(k+l−1)/(k·l)` times the rank convolution.

See the Bellman algebra section for the Bellman calculation.
-/
public theorem bellman (h : Matches p d S.f T.f) (h' : Matches p.swap d T.f S.f)
    (hz : ∀ i j, p.box (x i) (y j) ≤ z (i + j))
    (hx : ∀ i, S.Good (x i)) (hy : ∀ i, T.Good (y i))
    {k l : ℕ} (hk : ∀ i, Kills S.f k (x i)) (hl : ∀ i, Kills T.f l (y i))
    (n : ℕ) :
    (k + l - 1 : ℝ) * conv n (len ∘ x) (len ∘ y) ≤
      (k : ℝ) * l * ∑ i ∈ Finset.range n, gap (z i) d := by
  let f := 𝓝[>] (0 : ℝ)
  have ht (a : ℝ) : Tendsto (fun t => a + t) f (𝓝 a) := by
    simpa using (show Tendsto id f (𝓝 0) from nhdsWithin_le_nhds).const_add a
  apply le_of_tendsto_of_tendsto ((((ht k).add (ht l)).sub_const 1).mul_const _)
    (((ht k).mul (ht l)).mul_const _)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact bellman_aux h h' ⟨hx, fun i _ => hk i⟩ ⟨hy, fun i _ => hl i⟩
    hz (lt_add_of_pos_right _ ht) (lt_add_of_pos_right _ ht)

end OAI.NumberTheory.BSD.C09.Width
