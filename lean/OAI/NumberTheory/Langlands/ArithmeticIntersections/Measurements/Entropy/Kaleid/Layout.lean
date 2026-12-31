module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Jaw.Shadow

/-!
# Planning tolerances

The resolution depends only on a maximum arity N for the tolerance
constants and abstract depth. Each new arity uses the previous
resolution, with an auxiliary construction running up through smaller
arities again. Here we reserve enough tolerance (B, then w).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

def B (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => Jaw.boost N (B N k)

def W (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (B N N+2)*(W N n+1) + 1

/-- Number bounding slots times number of subsets. -/
def count (N : ℕ) := N * 2^N

variable (N : ℕ)

lemma B_nn (k) : 0 ≤ B N k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [B]; exact (show (0:ℝ) ≤ B N k+2 by linarith).trans (Jaw.boost_ge N ih)

lemma B_mono : Monotone (B N) := by
  apply monotone_nat_of_le_succ
  intro k; rw [B]
  linarith [Jaw.boost_ge N (B_nn N k)]

lemma W_nn (n) : 0 ≤ W N n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [W]; have := B_nn N N; positivity

lemma W_mono : Monotone (W N) := by
  apply monotone_nat_of_le_succ
  intro n; rw [W]
  nlinarith [B_nn N N, W_nn N n]

variable {P : Type}

structure Layout (P : Type) where
  N : ℕ
  cut : P → ℝ
  δ : ℝ
  ρ : ℝ
  μ : ℝ
  δ_pos : 0 < δ
  ρ_pos : 0 < ρ
  μ_pos : 0 < μ
  μ_le : μ ≤ 1
  scale : μ ≤ δ*ρ
  small : count N * (4*ρ) ≤ δ
  above (p) : W N N * δ < cut p
  spacing {s : Finset ℕ} : s.card ≤ N → ∀ p : ℕ → P,
    s.card * (W N N * δ) < |(∑ i ∈ s, cut (p i)) - 1|

namespace Layout

variable (L : Layout P)

def w (n : ℕ) := W L.N n * L.δ
def θ (n : ℕ) := L.w n + L.δ

lemma w_nn (n) : 0 ≤ L.w n := mul_nonneg (W_nn ..) L.δ_pos.le

lemma w_mono : Monotone L.w :=
  fun _ _ h => mul_le_mul_of_nonneg_right (W_mono _ h) L.δ_pos.le

lemma cut_pos (p) : 0 < L.cut p := (L.w_nn L.N).trans_lt (L.above p)

lemma theta (n) : L.δ ≤ L.θ n := le_add_of_nonneg_left (L.w_nn n)

lemma theta_pos (n) : 0 < L.θ n := L.δ_pos.trans_le (L.theta n)

lemma budget (n) {k} (hk : k ≤ L.N) :
    (B L.N k+2)*L.θ n + L.δ ≤ L.w (n+1) := by
  have := mul_le_mul_of_nonneg_right (B_mono L.N hk) (L.theta_pos n).le
  unfold θ w at *
  rw [W]
  linarith

lemma enough {n} (hn : n < L.N) : L.δ ≤ L.w L.N := by
  refine le_trans ?_ ((L.budget n le_rfl).trans (L.w_mono hn))
  exact le_add_of_nonneg_left (mul_nonneg (by linarith [B_nn L.N L.N]) (L.theta_pos _).le)

/-! ## Spacing consequences -/

def light (m : Multiset P) : Prop := (m.map L.cut).sum < 1

variable {s : Finset ℕ} {p : ℕ → P}

lemma light_bag : L.light (bag s p) ↔ ∑ i ∈ s, L.cut (p i) < 1 := by
  rw [light,map_bag]; rfl

lemma lighter {m k} (h : L.light m) (le : k ≤ m) : L.light k := by
  obtain ⟨a,rfl⟩ := exists_add_of_le le
  rw [light,Multiset.map_add,Multiset.sum_add] at h
  refine lt_of_le_of_lt (le_add_of_nonneg_right (Multiset.sum_nonneg ?_)) h
  intro t ht
  obtain ⟨u,-,rfl⟩ := Multiset.mem_map.mp ht
  exact (L.cut_pos _).le

/-- If light, even perturbing each cut upwards within budget we stay light. -/
lemma below (hs : s.card ≤ L.N) (h : L.light (bag s p)) {a : ℕ → ℝ}
    (ha : ∀ i ∈ s, a i ≤ L.cut (p i) + L.w L.N) :
    ∑ i ∈ s, a i < 1 := by
  refine (Finset.sum_le_sum ha).trans_lt ?_
  have := L.spacing hs p
  rw [abs_of_neg (sub_neg.mpr (L.light_bag.mp h))] at this
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,w]
  linarith

/-- If not light, there is a separated downside. -/
lemma downside (hs : s.card ≤ L.N) (h : ¬ L.light (bag s p))
    {a : ℕ → ℝ} (ha : ∑ i ∈ s, a i ≤ 1) {n} (hn : n ≤ L.N) :
    ∃ i ∈ s, Must (L.w n) (L.cut ∘ p) a i false := by
  by_contra! k
  have hi (i) (hi : i ∈ s) : L.cut (p i) ≤ a i + L.w L.N := by
    have := k i hi
    rw [Must,sg_neg,Function.comp_apply] at this
    linarith [L.w_mono hn]
  have sum := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,w] at sum
  rw [light_bag,not_lt] at h
  have := L.spacing hs p
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at this
  linarith

lemma inside (hs : s.card ≤ L.N) (h : L.light (bag s p)) {n} (hn : n ≤ L.N)
    {a : ℕ → ℝ} (close : ¬ Off s (L.w n) (L.cut ∘ p) a) :
    (∀ i ∈ s, 0 < a i) ∧ ∑ i ∈ s, a i < 1 := by
  have b (i) (hi : i ∈ s) : |a i-L.cut (p i)| ≤ L.w L.N :=
    le_trans (le_of_not_gt fun t => close ⟨i,hi,t⟩) (L.w_mono hn)
  refine ⟨fun i hi => ?_,L.below hs h fun i hi => ?_⟩
  · have k : L.w L.N < L.cut (p i) := L.above _
    linarith [(abs_le.mp (b i hi)).1]
  · linarith [(abs_le.mp (b i hi)).2]

lemma perturbed_off (hs : s.card ≤ L.N) (h : L.light (bag s p))
    {n} (hn : n < L.N) {k} (hk : k ≤ L.N)
    {a : ℕ → ℝ} (ha : ∑ i ∈ s, a i = 1)
    {b : ℕ → ℝ} (hb : ∀ i, b i - L.cut (p i) ≤ L.δ) :
    Off s ((B L.N k+2)*L.θ n) b a := by
  by_contra o
  apply (L.below hs h (a := a) ?_).ne ha
  intro i hi
  have bound : |a i-b i| ≤ (B L.N k+2)*L.θ n :=
    le_of_not_gt fun t => o ⟨i,hi,t⟩
  linarith [(abs_le.mp bound).2,hb i,L.budget n hk,L.w_mono hn]

lemma pay_out (n) {k} (hk : k ≤ L.N) {a b : ℝ} (h : |b-a| ≤ L.δ) :
    (B L.N k+2)*L.θ n + |b-a| ≤ L.w (n+1) :=
  le_trans (by gcongr) (L.budget n hk)

lemma pay_in (n k) {a b : ℝ} (h : |b-a| ≤ L.δ) :
    L.w n + |a-b| ≤ (B L.N k+2)*L.θ n :=
  calc
    _ ≤ L.θ n := by unfold θ; rw [abs_sub_comm]; gcongr
    _ ≤ _ := le_mul_of_one_le_left (L.theta_pos n).le (by linarith [B_nn L.N k])

end Layout

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
