module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Z
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.GField

/-!
# Sensors on degree-zero idèle classes

Target Interface for `sensors:picard`. We formulate the power statement
slightly more strongly, so as to include comparisons using powers chosen per
place, on octave windows in log-prime. Unlike in (sensors:power), our gap is
in **local** units, not further multiplied by the local-degree weight.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open Filter Topology

structure Family (B : Base) (F : GField) where
  register : B.R.Bundle
  cut : Z F → ℝ → register.Cut

variable {B : Base} {F : GField}

def time (z : Z F) (w : FinPlace F) : ℝ :=
  Real.exp z.1 * Real.log w.q / 8

namespace Family
variable (f : Family B F)

/-- Level zero. -/
abbrev base (z : Z F) := f.cut z 0

/-- Directed discrepancy U modulo V on a sector window of duration t, in
local length units. Uses the place of the located field, not a finer
evaluation. -/
def dir (w : FinPlace F) (t : ℝ) (U V : f.register.Cut) : ℝ :=
  let v := B.place F.toLField (.finite w)
  let X := v.canSpec.sp 0 t f.register U
  let Y := v.canSpec.sp 0 t f.register V
  v.len X.obj - v.len (X ⊓ Y).obj

/-- Symmetrized gap at power a. -/
def gap (z : Z F) (l : ℝ) (w : FinPlace F) (a : ℕ) : ℝ :=
  let z' := z + a • Δ w
  let t := time z w
  (f.dir w (l*t) (f.cut z l) (f.base z') + f.dir w (l*t) (f.cut z' l) (f.base z)) / t

structure Valid (γ : Additive (PicZero F)) (C : ℝ) : Prop where
  rank : f.register.rank = 1
  neutral : f.register.Neutral
  rational (z) {l} : l ∈ Set.Icc (0 : ℝ) 1 → f.register.Rational (f.cut z l)
  le (z) {l} : l ∈ Set.Icc (0 : ℝ) 1 → f.cut z l ≤ f.base z
  near (z) {l} : l ∈ Set.Icc (0 : ℝ) 1 → dist (f.cut z l) (f.base z) ≤ C * l
  cheap (z) {l} : l ∈ Set.Icc (0 : ℝ) 1 → -(f.register.d (f.cut z l)).toReal ≤ C * Real.exp z.1
  sep : f.base (0,γ) ≠ f.base 0
  /-- Uniform continuity at level zero. -/
  cont (ε : ℝ) : 0 < ε → ∀ᶠ t in 𝓝 (0 : Z F), ∀ z, dist (f.base (z+t)) (f.base z) < ε
  power (z) {l j : ℝ} (s : Finset (FinPlace F)) (a : FinPlace F → ℕ) :
    C ≤ j → l ∈ Set.Ioc (0 : ℝ) 1 →
    (∀ w ∈ s, w.q = w.p.val ∧ Real.log w.q ∈ Set.Icc j (2*j)) →
    (∑ w ∈ s, (f.gap z l w (a w)) ^ 16) ≤ C

end Family

/-- Existence theorem for sensors. C is both octave threshold and bound,
independent of the valid arithmetic. -/
def Picard : Prop :=
  ∀ (F : GField) (γ : Additive (PicZero F)), γ ≠ 0 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : Base), B.Valid → ∃ f : Family B F, f.Valid γ C

namespace Family

private lemma avg_pow {ι : Type} (s : Finset ι) (g : ι → ℝ) (hn : s.Nonempty) :
    (∑ i ∈ s, g i / s.card) ^ 16 ≤ ∑ i ∈ s, (g i) ^ 16 := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image s (fun i => |g i|) hn
  have hel : |∑ i ∈ s, g i / s.card| ≤ |g k| := by
    have hpos : (0 : ℝ) < s.card := by exact_mod_cast hn.card_pos
    rw [← Finset.sum_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, mul_comm,
      ← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum hm)
  have he : Even (16 : ℕ) := by decide
  have := pow_le_pow_left₀ (abs_nonneg _) hel 16
  rw [he.pow_abs, he.pow_abs] at this
  exact this.trans (Finset.single_le_sum (fun i _ => he.pow_nonneg (g i)) hk)

/-- Manuscript power estimate for a unit window (even without the factor `a`),
full-place units (weight `1/D` in the split case). Here `wp` can be the set
of all places over p when p splits completely. -/
theorem Valid.unit_power {f : Family B F} {γ C} (h : f.Valid γ C) (z)
    {l j : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1) (hj : C ≤ j) (hj' : 1 ≤ j)
    (ps : Finset Nat.Primes) (wp : Nat.Primes → Finset (FinPlace F))
    (hw : ∀ p ∈ ps, Real.log p.val ∈ Set.Ico j (j + 1) ∧ (wp p).card = F.d ∧
      ∀ w ∈ wp p, w.p = p ∧ w.q = p.val)
    (a : ℕ) :
    ∑ p ∈ ps, Real.log p.val / p.val * (∑ w ∈ wp p, f.gap z l w a / F.d)^16 ≤
      C * ((j+1) * Real.exp (-j)) := by
  classical
  have hd : (ps : Set _).PairwiseDisjoint wp := by
    intro p hp q hq hne
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      hne (((hw p hp).2.2 _ h₁).1.symm.trans ((hw q hq).2.2 _ h₂).1)
  have he := h.power z (ps.biUnion wp) (fun _ => a) hj hl (by
    intro w hwm
    obtain ⟨p,hp,hwp⟩ := Finset.mem_biUnion.mp hwm
    rw [((hw p hp).2.2 w hwp).1, ((hw p hp).2.2 w hwp).2]
    exact ⟨rfl, (hw p hp).1.1, (hw p hp).1.2.le.trans (by linarith)⟩)
  have hn : 0 ≤ (j+1)*Real.exp (-j) := mul_nonneg (by linarith) (by positivity)
  rw [mul_comm C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hn)
  rw [Finset.sum_biUnion hd, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← (hw p hp).2.1]
  refine mul_le_mul ?_ (avg_pow (wp p) (fun w => f.gap z l w a) ?_) (by positivity) hn
  · rw [Real.exp_neg, ← div_eq_mul_inv]
    refine div_le_div₀ (by linarith) (hw p hp).1.2.le (by positivity) ?_
    have hp' : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    exact (Real.le_log_iff_exp_le hp').mp (hw p hp).1.1
  · rw [← Finset.card_pos, (hw p hp).2.1]
    exact F.d_pos

end Family
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
