module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment.Words
import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Restrict

/-!
# Finite stack formula

Use type tests for the supremum over words and the endpoint separation
estimate for an arbitrary competitor.

MS: price:trims:stacks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment

open scoped Ac
open Set MeasureTheory Filter Topology

variable {C : Ac.{0}} [Tensor C] {X Y Z W : C}

open Real

/-- A term in the finite stack supremum. -/
def printTerm (r : Rank C) (p : ℝ) (f : Mor X Y) (j n k : ℕ) : ℝ :=
  rt (j * k) ((tally r (powArr f j) n k / (r.dim X : ℝ) ^ (j * n)) ^ p / n.choose k)

def prints (r : Rank C) (p : ℝ) (f : Mor X Y) : Set ℝ :=
  {v | ∃ j n k, 0 < j ∧ 0 < k ∧ k ≤ n ∧ printTerm r p f j n k = v}

/-- Finite stacks corollary. -/
structure Tables (r : Rank C) (p : ℝ) (f : Mor X Y) : Prop where
  separate {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) {e : Trim.Quote C}
      (h : Trim.Candidate r (1 - p⁻¹) (1 - p⁻¹ + w * p⁻¹) e) :
    (R r p).val f ≤ (e.val f) ^ w * r.dim Y ^ (1 - w)
  nonempty : (prints r p f).Nonempty
  formula (hd : 0 < (r.dim X : ℝ)) :
    IsLUB (prints r p f) (((R r p).val f : ℝ) / (r.dim X : ℝ))

variable (r : Rank C) (f : Mor X Y) {p w b : ℝ}

private lemma normalize {d : ℝ} (hd : 0 < d) (hb : 0 ≤ b) {n k : ℕ} (hk : k ≤ n) :
    priceBound d p (d * b) n k = d ^ n * ((n.choose k : ℝ) * b ^ k) ^ p⁻¹ := by
  rw [priceBound, mul_pow, mul_assoc, ← mul_assoc (d ^ _), ← pow_add,
    Nat.sub_add_cancel hk, mul_left_comm _ (d ^ n),
    Real.mul_rpow (by positivity) (by positivity),
    ← mul_assoc, ← Real.rpow_add (by positivity), sub_add_cancel, rpow_one]

lemma print_le (hp : 1 ≤ p) (hd : 0 < (r.dim X : ℝ)) (hb : 0 ≤ b)
    {j n k : ℕ} (hj : 0 < j) (hk : 0 < k) (hn : k ≤ n) :
    printTerm r p f j n k ≤ b ↔ tally r (powArr f j) n k ≤
      priceBound ((r.dim X : ℝ) ^ j) p (((r.dim X : ℝ) * b) ^ j) n k := by
  have q : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have := tally_nn r (powArr f j) n k
  rw [printTerm, rt, rpow_inv_le_iff_of_pos (by positivity) hb (by positivity),
    div_le_iff₀' q, rpow_natCast, pow_mul, pow_mul, mul_pow, normalize (by positivity) (by positivity) hn,
    ← div_le_iff₀' (pow_pos (pow_pos hd j) n), le_rpow_inv_iff_of_pos (by positivity)
      (by positivity) (by linarith)]

private lemma print_one :
    printTerm r p f 1 1 1 ∈ prints r p f ∧ 0 ≤ printTerm r p f 1 1 1 := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, le_rfl, rfl⟩, ?_⟩
  unfold printTerm rt
  have := tally_nn r (powArr f 1) 1 1
  positivity

theorem tables (hp : 1 ≤ p) : Tables r p f := by
  have step := Trim.rightStep r hp
  refine ⟨?_, ⟨_, (print_one ..).1⟩, ?_⟩
  · intro w hw e h
    exact (step.criterion (Trim.Cheap.mix r (.soft h.toSoft) hw.1 hw.2)).mp
      ((Trim.separates ..).mp h.cover) f
  intro hd
  constructor
  · rintro _ ⟨j, n, k, hj, hk, hn, rfl⟩
    rw [print_le _ _ hp hd (by positivity) hj hk hn, mul_div_cancel₀ _ hd.ne', ← dim_pow,
      ← cost_pow]
    have t := step.tests (powArr f j)
    rw [inv_inv] at t
    exact t n (hk.trans_le hn) k hn
  · intro b hb
    have pb := (print_one ..).2.trans (hb (print_one ..).1)
    rw [div_le_iff₀' hd]
    apply step.test_bound _ (by positivity)
    rw [inv_inv]
    intro j hj
    refine ⟨_, by positivity, le_rfl, ?_⟩
    intro n _ k hn
    rw [dim_pow]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [mul_pow, normalize (by positivity) (by positivity) hn]
      simpa [dim_pow] using tally_le r (powArr f j) n 0
    · exact (print_le _ _ hp hd pb hj hk hn).mp (hb ⟨j, n, k, hj, hk, hn, rfl⟩)

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment
