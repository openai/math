module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C03.ExtD.Trial

universe u

open Finset

/-- A bounded chain of optimizers at all slopes. -/
structure BinCurve {L : Type u} [SemilatticeInf L] [BoundedOrder L]
    (k : ℝ → L) (r d : L → ℝ) : Prop where
  strict : StrictMono r
  anti : Antitone k
  opt (s t) : d (k s) - t * r (k s) ≤ d (k t) - t * r (k t)
  bot : ∃ s, k s = ⊥
  top : ∃ s, k s = ⊤

variable {L : Type u} [SemilatticeInf L] [BoundedOrder L]

/-- Bins of width `ε` on a curve, adapted to threshold `t₀`. -/
structure Bins (k : ℝ → L) (r d : L → ℝ) (ε t₀ : ℝ) where
  curve : BinCurve k r d
  ι : Type
  [finite : Fintype ι]
  x : ι → ℝ
  step i : k (x i + ε) < k (x i)
  width : 0 < ε
  side i : x i + ε ≤ t₀ ∨ t₀ ≤ x i
  telescope (f : L → ℝ) : ∑ i, (f (k (x i)) - f (k (x i + ε))) = f ⊤ - f ⊥

attribute [instance] Bins.finite

variable {k : ℝ → L} {r d : L → ℝ} {ε t₀ : ℝ}

theorem BinCurve.bins (c : BinCurve k r d) (he : 0 < ε) (t₀ : ℝ) :
    Nonempty (Bins k r d ε t₀) := by
  classical
  obtain ⟨lo, hlo⟩ := c.top
  obtain ⟨hi, hhi⟩ := c.bot
  obtain ⟨n, hn⟩ := exists_nat_gt ((t₀ - lo) / ε)
  obtain ⟨m, hm⟩ := exists_nat_gt ((hi - t₀) / ε)
  let x (j : ℕ) := t₀ + ((j : ℝ) - n) * ε
  have x0 : x 0 ≤ lo := by cash only [he, hn]
  have x1 : hi ≤ x (n+m) := by cash only [he, hm]
  have add (j : ℕ) : x j + ε = x (j + 1) := by cash only
  let s := {j ∈ range (n+m) | k (x j + ε) < k (x j)}
  refine ⟨{
    curve := c
    ι := s
    x := fun i => x i
    width := he
    step := fun i => (mem_filter.mp i.property).2
    side := ?_
    telescope := ?_
  }⟩
  · rintro ⟨j,-⟩
    change x j + ε ≤ t₀ ∨ t₀ ≤ x j
    rcases lt_or_ge j n with hj|hj
    · left
      have hh : (↑(j + 1) : ℝ) ≤ n := Nat.cast_le.mpr hj
      cash only [he, hh]
    · right
      have hh : (↑n : ℝ) ≤ j := Nat.cast_le.mpr hj
      cash only [he, hh]
  · intro f
    refine (sum_subtype s (fun _ => Iff.rfl) (fun j => f (k (x j)) - f (k (x j + ε)))).symm.trans ?_
    rw [sum_subset (filter_subset _ _)]
    · simp_rw [add]
      rw [sum_range_sub' (fun j => f (k (x j)))]
      have ht := top_unique (hlo ▸ c.anti x0)
      have hb := bot_unique (hhi ▸ c.anti x1)
      rw [ht, hb]
    · intro j hj hn
      have h := c.anti (show x j ≤ x j + ε from le_add_of_nonneg_right he.le)
      rcases h.eq_or_lt with h|h
      · rw [h, sub_self]
      · exact (hn (mem_filter.mpr ⟨hj,h⟩)).elim

namespace Bins

variable (b : Bins k r d ε t₀)

def P (i : b.ι) : L := k (b.x i + ε)
def Q (i : b.ι) : L := k (b.x i)
def m (i : b.ι) : ℝ := r (b.Q i) - r (b.P i)
def y (i : b.ι) : ℝ := (d (b.Q i) - d (b.P i)) / b.m i

theorem sum (f : L → ℝ) :
    ∑ i, (f (b.Q i) - f (b.P i)) = f ⊤ - f ⊥ := b.telescope f

theorem le (i : b.ι) : b.P i ≤ b.Q i := (b.step i).le

theorem pos (i : b.ι) : 0 < b.m i := sub_pos.mpr (b.curve.strict (b.step i))

theorem my (i : b.ι) : b.m i * b.y i = d (b.Q i) - d (b.P i) :=
  mul_div_cancel₀ _ (b.pos i).ne'

theorem mass : ∑ i, b.m i = r ⊤ - r ⊥ := b.sum r

theorem moment : ∑ i, b.m i * b.y i = d ⊤ - d ⊥ := by
  simp_rw [b.my]
  exact b.sum d

private theorem bounds_of (i : b.ι) {a c : ℝ} (ha : k a = b.Q i) (hc : k c = b.P i) :
    a ≤ b.y i ∧ b.y i ≤ c := by
  have h1 := b.curve.opt c a
  have h2 := b.curve.opt a c
  rw [ha,hc] at h1 h2
  constructor <;> apply le_of_mul_le_mul_left _ (b.pos i) <;>
    cash only [b.my i, h1, h2] unfold [m]

theorem bounds (i : b.ι) : b.x i ≤ b.y i ∧ b.y i ≤ b.x i + ε :=
  b.bounds_of i rfl rfl

def before : Finset b.ι := univ.filter fun i => t₀ ≤ b.x i

theorem sum_before (f : L → ℝ) :
    ∑ i ∈ b.before, (f (b.Q i) - f (b.P i)) = f (k t₀) - f ⊥ := by
  have h := b.sum (fun X => f (X ⊓ k t₀))
  rw [top_inf_eq, bot_inf_eq] at h
  rw [← h, before, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i hi
    have hq : b.Q i ≤ k t₀ := b.curve.anti hi
    rw [inf_eq_left.mpr hq, inf_eq_left.mpr ((b.le i).trans hq)]
  · rename_i hi
    have hp : k t₀ ≤ b.P i := b.curve.anti ((b.side i).resolve_right hi)
    rw [inf_eq_right.mpr hp, inf_eq_right.mpr (hp.trans (b.le i)), sub_self]

/-- The weighted telescoping inequality used for covariance. -/
theorem sum_weighted (f : L → ℝ) (h₀ : f ⊥ = 0) (h₁ : f ⊤ = 0)
    (h : ∀ t, f (k t) ≤ 0) :
    ∑ i, b.y i * (f (b.Q i) - f (b.P i)) ≤ 0 := by
  -- Pair each nonpositive value of f with a threshold realizing its argument.
  let s := Function.invFun k
  have eq := b.sum (fun X => s X * f X)
  rw [h₁,h₀,mul_zero,mul_zero,sub_self] at eq
  rw [← eq]
  refine sum_le_sum fun i _ => ?_
  have hp : f (b.P i) ≤ 0 := h _
  have hq : f (b.Q i) ≤ 0 := h _
  have bounds : s (b.Q i) ≤ b.y i ∧ b.y i ≤ s (b.P i) :=
    b.bounds_of i Function.apply_invFun_apply Function.apply_invFun_apply
  rw [mul_sub]
  exact sub_le_sub (mul_le_mul_of_nonpos_right bounds.1 hq)
    (mul_le_mul_of_nonpos_right bounds.2 hp)

theorem calls (t : ℝ) :
    ∑ i, b.m i * max (b.y i - t) 0 ≤ d (k t) - t * r (k t) - (d ⊥ - t * r ⊥) := by
  -- Telescope the true optimizer's score along this subdivision.
  let S (X : L) := d X - t * r X
  change _ ≤ S (k t) - S ⊥
  have h := b.sum (fun X => S (X ⊓ k t))
  rw [top_inf_eq, bot_inf_eq] at h
  rw [← h]
  refine sum_le_sum fun i _ => ?_
  have aux : b.m i * (b.y i - t) = S (b.Q i) - S (b.P i) := by
    cash only [b.my i] unfold [m]
  rcases le_total t (b.x i) with ht|ht
  · have hq : b.Q i ≤ k t := b.curve.anti ht
    rw [inf_eq_left.mpr hq, inf_eq_left.mpr ((b.le i).trans hq)]
    rw [max_eq_left (sub_nonneg.mpr (ht.trans (b.bounds i).1)), aux]
  · have hq : k t ≤ b.Q i := b.curve.anti ht
    rw [inf_eq_right.mpr hq]
    rcases le_total (b.x i + ε) t with h'|h'
    · have hp : k t ≤ b.P i := b.curve.anti h'
      rw [inf_eq_right.mpr hp, sub_self,
        max_eq_right (sub_nonpos.mpr ((b.bounds i).2.trans h')), mul_zero]
    · have hp : b.P i ≤ k t := b.curve.anti h'
      rw [inf_eq_left.mpr hp, mul_max_of_nonneg _ _ (b.pos i).le, aux, mul_zero]
      exact max_le (sub_le_sub (b.curve.opt _ _) le_rfl)
        (sub_nonneg.mpr (b.curve.opt _ _))

theorem abs_le (i : b.ι) (c : ℝ)
    (h₀ : d (k c) - c * r (k c) ≤ d ⊥ - c * r ⊥)
    (h₁ : d (k (-c)) - -c * r (k (-c)) ≤ d ⊤ - -c * r ⊤) :
    |b.y i| ≤ c := by
  refine _root_.abs_le.mpr ⟨?_, ?_⟩
  · by_contra! h
    have strict : (∑ j, b.m j * b.y j) - -c * (∑ j, b.m j) <
        ∑ j, b.m j * max (b.y j - -c) 0 := by
      rw [Finset.mul_sum, ← sum_sub_distrib]
      exact sum_lt_sum (fun j _ => by cash only [b.pos j])
        ⟨i, mem_univ _, by cash only [b.pos i, h]⟩
    rw [b.moment, b.mass] at strict
    cash only [h₁, b.calls (-c), strict]
  · have hc := (single_le_sum (f := fun j => b.m j * max (b.y j - c) 0)
      (fun j _ => by cash only [b.pos j]) (mem_univ i)).trans (b.calls c)
    cash only [h₀, b.pos i, hc]

end Bins

end OAI.NumberTheory.BSD.C03.ExtD.Trial
