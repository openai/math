module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Negligible

/-!
# Shrinking the cost scale

Retain negligible-cost estimates with a smaller parameter.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter
open scoped ENNReal

variable {I : Type*} {n k : I → ℕ}

lemma Negligible.shrink {c : I → ℝ≥0∞} (h : Negligible k c) (h' : ∀ i, n i ≤ k i) :
    Negligible n c := by
  have hf : comap n atTop ≤ comap k atTop :=
    map_le_iff_le_comap.mp (tendsto_atTop_mono h' tendsto_comap)
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [h.filter_mono hf, event_nat n 1] with i hi hi'
  refine hi.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha.le)
  apply pow_le_pow_left₀ (Real.log_nonneg hi')
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hi') (by exact_mod_cast h' i)

namespace Ops

variable {p : Nat.Primes} {O : Ops p}
  {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
  {X : ∀ i, Matrix (a i) (b i) O.R} {r : I → ℝ}

lemma Achieves.shrink (h : O.Achieves k X r) (h' : ∀ i, n i ≤ k i) :
    O.Achieves n X r :=
  Negligible.shrink h h'

variable [O.Laws]

lemma Ultra.shrink (h : O.Ultra k X) (h' : ∀ i, n i ≤ k i) : O.Ultra n X := by
  intro j
  have hx : O.Achieves k X (fun i => -((k i : ℝ)^j)) := h j
  refine (hx.shrink h').mono (Eventually.of_forall fun i =>
    neg_le_neg (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h' i) _))

lemma Achieves.cheap_poly (h : O.Achieves n X r) (h' : Poly (fun i => ell (n i)) r) :
    O.Cheap n X := by
  have h₀ : Moderate (fun i => Real.log (n i)) (fun i => (n i : ℝ)) := by
    refine (Poly.refl _).exp.of_le' fun i => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Real.le_exp_log _
  have ht : Tendsto (fun i => Real.log (n i)) (comap n atTop) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_comap)
  obtain ⟨j,hj⟩ := (h₀.ell.trans h').eventually_lt_pow ht
  exact ⟨j,h.mono (hj.mono fun i hi => (le_abs_self _).trans hi.le)⟩

lemma Cheap.shrink (h : O.Cheap k X) (h' : ∀ i, n i ≤ k i)
    (hk : Moderate (fun i => ell (n i)) (fun i => (k i : ℝ))) :
    O.Cheap n X := by
  obtain ⟨j,h⟩ := h
  have hx : O.Achieves k X (fun i => polylog j (k i)) := h
  exact (hx.shrink h').cheap_poly ((hk.ell.trans (P4.XY.poly_log.comp k)).pow j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
