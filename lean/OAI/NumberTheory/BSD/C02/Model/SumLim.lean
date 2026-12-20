module
public import OAI.NumberTheory.BSD.C02.Model.LatFacts
public import OAI.NumberTheory.BSD.C02.Model.Cell

/-!
# Passing to limits of sums of lengths

`SumLim` packages summation over frequency cells and limit, at the normalization
for directed length. `Lat.sumLim_dlen` applies the general existence result to the
associated sequence of cell lengths.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open Filter Topology

variable (s : Scale) (p : Nat.Primes)
  (f : (n : ℕ+) → Cell n → ℝ)

@[expose] def sumNorm (n : ℕ+) : ℝ :=
  (∑ c : Cell n, c.wt p * f n c) / ((n : ℝ)^2 * s.M n)

/-- Limit of normalized sums. -/
@[expose] def SumLim (x : ℝ) : Prop :=
  Tendsto (sumNorm s p f) divF (𝓝 x)

variable {s p f} {g h : (n : ℕ+) → Cell n → ℝ} {x y : ℝ}

lemma sumNorm_le (s : Scale) (p : Nat.Primes)
    (e : ∀ᶠ n in divF, ∀ c, f n c ≤ g n c) :
    ∀ᶠ n in divF, sumNorm s p f n ≤ sumNorm s p g n := by
  filter_upwards [e] with n en
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (en c) (c.wt_pos p).le) (by positivity)

namespace SumLim

lemma tendsto (a : SumLim s p f x) : Tendsto (sumNorm s p f) divF (𝓝 x) := a

lemma le (a : SumLim s p f x) (b : SumLim s p g y)
    (e : ∀ᶠ n in divF, ∀ c, f n c ≤ g n c) : x ≤ y :=
  le_of_tendsto_of_tendsto a b (sumNorm_le s p e)

lemma congr (a : SumLim s p f x) (e : ∀ᶠ n in divF, ∀ c, f n c = g n c) :
    SumLim s p g x := by
  refine a.tendsto.congr' ?_
  filter_upwards [e] with n en
  simp only [sumNorm, en]

lemma eq (a : SumLim s p f x) (b : SumLim s p g y)
    (e : ∀ᶠ n in divF, ∀ c, f n c = g n c) : x = y :=
  tendsto_nhds_unique (a.congr e) b

lemma zero (s : Scale) (p : Nat.Primes) : SumLim s p (fun _ _ => 0) 0 := by
  refine tendsto_const_nhds.congr fun n => ?_
  simp [sumNorm]

lemma add (a : SumLim s p f x) (b : SumLim s p g y) :
    SumLim s p (fun n c => f n c + g n c) (x + y) := by
  refine (a.tendsto.add b.tendsto).congr fun n => ?_
  simp only [sumNorm, mul_add, Finset.sum_add_distrib, add_div]

lemma sub (a : SumLim s p f x) (b : SumLim s p g y) :
    SumLim s p (fun n c => f n c - g n c) (x - y) := by
  refine (a.tendsto.sub b.tendsto).congr fun n => ?_
  simp only [sumNorm, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- At each level split off any factors independent of the cell.
Here g will typically be the terms of a universal Riemann sum.
-/
lemma of_factor {k : ℕ+ → ℝ} (a : Tendsto k divF (𝓝 x))
    (b : Tendsto (fun n => ∑ c : Cell n, c.wt p * g n c) divF (𝓝 y))
    (e : ∀ᶠ n in divF, ∀ c, f n c / ((n : ℝ)^2 * s.M n) = k n * g n c) :
    SumLim s p f (x * y) := by
  refine (a.mul b).congr' ?_
  filter_upwards [e] with n en
  rw [sumNorm, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun c _ => by rw [mul_div_assoc, en, mul_left_comm]

lemma lim_of_between (a : SumLim s p f x) (b : SumLim s p h y)
    (e : ∀ᶠ n in divF, ∀ c, f n c ≤ g n c)
    (e' : ∀ᶠ n in divF, ∀ c, g n c ≤ h n c) :
    SumLim s p g (limUnder divF (sumNorm s p g)) := by
  apply tendsto_nhds_limUnder
  let u := divUF.map (sumNorm s p g)
  obtain ⟨l, hl⟩ := a.tendsto.isBoundedUnder_ge
  obtain ⟨r, hr⟩ := b.tendsto.isBoundedUnder_le
  have mem : Set.Icc l r ∈ u := by
    change ∀ᶠ n in divF, sumNorm s p g n ∈ Set.Icc l r
    filter_upwards [hl, hr, sumNorm_le s p e, sumNorm_le s p e']
      with n ll rr el er using ⟨le_trans ll el, er.trans rr⟩
  obtain ⟨t, _, ht⟩ := isCompact_Icc.ultrafilter_le_nhds u (le_principal_iff.mpr mem)
  exact ⟨t, ht⟩

end SumLim

namespace Tower.Lat

variable {K : NF} {v : K.Pl} {T : Tower v} {X : Coord s} {k : ℕ} (U V : T.Lat X k)

/-- Directed length per cell. -/
@[expose] def dlenCell (n : ℕ+) (c : Cell n) : ℝ :=
  (T.P n).dlen (U.app n c) (V.app n c)

lemma sumLim_dlen [LatFacts] :
    SumLim s v.1 (U.dlenCell V) (U.dlen V) := U.tendsto_dlen V

lemma sumLim_col_of {a} (h : SumLim s v.1 (dlenCell ⊤ U) a) :
    SumLim s v.1 (fun n c => (T.P n).dlen ⊤ (U.app n c)) a := by
  refine h.congr ?_
  filter_upwards [eventually_top T X k] with n hn c
  rw [dlenCell, hn c]

lemma sumLim_col [LatFacts] :
    SumLim s v.1 (fun n c => (T.P n).dlen ⊤ (U.app n c)) U.col :=
  U.sumLim_col_of (sumLim_dlen ⊤ U)

end Tower.Lat
end OAI.NumberTheory.BSD.C02
