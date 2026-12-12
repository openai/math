module

public import OAI.NumberTheory.ABC.Zero.Eliminate
import OAI.NumberTheory.ABC.Witt.Determinant
import Mathlib.Algebra.Polynomial.Roots

/-!
# Projection of points of high index

Section 3, high-index projection lemma (`wit:zero`).
For the interface and specialization see `ABC.Zero.Statement`.
Proofs: `projection` and `badBound`. In particular:

* A nonzero scalar polynomial on finitely many Witt variables, length `s ≥ 1`,
  of degree at most `a * p^(s-1)`, cannot have index ≥ `p^(s-1)` at points
  whose bases are sufficiently generic: a nonzero ordinary polynomial of bounded
  degree vanishes on those bases. Here `a` is a natural number, the
  characteristic `p` is large in terms of `a`, `s` and the number of variables,
  and we work over a perfect field.
* The single-Witt-variable
  consequence bounds the number of distinct bases by `(8 * a) ^ (2 ^ s)`.
* Thus we use the manuscript's `δ = 1`; the existence result for
  other thresholds `δ > 0` would follow by taking a fixed power first.
  For a single variable our degree recursion at `δ = 1` agrees with
  (`wit:recursion`) for the integral initial `a`. We do not target
  the specific quantitative recursion for general `δ`.

## Proof overview

Degree and index as in §2: use polynomial weights, cost `p^k` for
each variable's slot `k`, with degree bound an upper weight bound
and high index at `z` a lower weight bound after translating by `z`.
Invariant derivatives are defined using formal Witt translation
(`ABC.Witt.Translate`). They commute, and lower degree and cost
index according to weight (`ABC.Witt.TranslateBounds`).

Our proof of (`wit:zero`) follows the manuscript's strategy (determinant
elimination and then extraction of p-th powers) but makes some changes:
rather than successively shortening the Witt length, we retain all
slots, but decrease the working level `k` from `s-1` to zero. We work
with tangent derivations `D` (particular invariant derivatives), one
for each variable-slot pair, instead of ordinary coordinate expansions.

* `Tangent`: Iterating such a derivation p times gives the one for the
  next slot, when there is one. We prove this with the finite difference
  operator (`Difference`): its p-th iterate, for a translation by
  the pure-slot pulse with value `t`, has `t^p` coefficient corresponding
  to p-fold composed derivation; on the other hand it's one difference for
  the translation by p times that pulse, i.e. by a pulse in the next slot
  with value `t^p`. Also, if all base tangents kill a polynomial then
  it's a p-th power: all tangents kill it by the iterate identity, and
  they give a frame at zero (`Root`).
* `Eliminate`: Suppose at level `k > 0` we have a nonzero polynomial
  of degree ≤ `a * p^k` with index ≥ `p^k` on points of interest.
  To eliminate a variable's level-`k` tangent `Q`, take `D` one level
  below, so `Q = D^[p]`. We pass from a polynomial `f` to the
  Wronskian (for `D`) of the sequence `Q^[j] f` through last nonzero.
  This is killed by `Q` (column shift) and nonzero (`Wronskian`:
  if zero then all higher derivative rows share a common annihilator;
  impossible since the rows for orders divisible by `p` give a triangular
  invertible matrix over the fraction field). This determinant uses a
  bounded number of rows/columns due to degree. Its first column retains the
  index bound up to a cost proportional to `p^(k-1)`. See also
  `Bounds` for elementary weight bounds.
  After all variables the polynomial has all level-`k` tangents killed
  and index ≥ `p^k/2` if `p` is large. Raise it to the power
  `2 * (b+1)`, for `b` variables. Next apply base tangents repeatedly
  while the polynomial stays nonzero. Since their `p^k` iterates kill
  this polynomial, this costs ≤ `b * p^k` in index. We can then take
  a p-th root. Now we are at level `k-1`, index ≥ `p^(k-1)`,
  degree ≤ `rise b a * p^(k-1)`.
* This file: iterate down to level zero. The resulting degree bound
  implies the polynomial depends only on bases; this solves the
  projection problem. For one variable, count roots.

Each step during the descent is a polynomial identity or bound at
fixed `p`, with explicit dependence on constants. The sufficiently-large-`p`
threshold is taken uniformly, even with coefficients depending on `p`.
-/

public section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial

variable {σ K : Type*} [Fintype σ] [Field K]
variable {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]

private theorem le_jump_iter (n a : ℕ) : a ≤ jump^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))

theorem le_rise_iter (b n a : ℕ) : a ≤ (rise b)^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans (le_trans (le_jump_iter b _) (le_trans ?_ (double_iterate_le_rise ..)))
    omega

/-- Iterate the descent. -/
theorem project {S : Set (σ → W p s K)} {f : WP σ s K}
    (k a : ℕ) (hk : k < s) (ha : (rise (Fintype.card σ))^[k] a < p)
    (hf : Good S (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧
      g.totalDegree ≤ (rise (Fintype.card σ))^[k] a ∧
      ∀ z ∈ S, eval (fun i => (z i).slot 0) g = 0 := by
  induction k generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    refine ⟨g, fun h => hf.ne (by rw [h, map_zero]), (deg_one_nat_iff _).mp hd, ?_⟩
    intro z hz
    have he := (hf.low z hz).constantCoeff_eq_zero zero_lt_one
    rw [constantCoeff_shift, waeval, aeval_rename] at he
    exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf
    exact ih _ (by omega) ha hq

/-- Projection lemma, with our constants and hypotheses. -/
theorem projection : Projection := by
  intro s _ σ _ A
  filter_upwards [eventually_gt_atTop ((rise (Fintype.card σ))^[s - 1] A)] with p hp
  intro _ K _ _ _ f hn hd
  exact project (S := {z | Low (wt p) _ (shift z f)}) (s - 1) A
    (Nat.sub_lt (NeZero.pos s) (by decide)) hp ⟨hn, hd, fun _ h => h⟩

private theorem rise_one (a : ℕ) : 8 * rise 1 a ≤ (8 * a) ^ 2 := by
  cases a with
  | zero => decide
  | succ n =>
    rw [rise, Function.iterate_one, jump]
    calc 8 * (2 * (1 + 1) * (((n + 1) + 1) * (n + 1)))
      _ ≤ 8 * (2 * (1 + 1) * (((n + 1) + (n + 1)) * (n + 1))) := by
        gcongr
        omega
      _ = _ := by ring

private theorem rise_iter_one (a k : ℕ) :
    8 * (rise 1)^[k] a ≤ (8 * a) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ 2, pow_mul]
    exact (rise_one _).trans (Nat.pow_le_pow_left ih _)

omit [Fintype σ] in
private theorem root_bound [Unique σ] (f : MvPolynomial σ K) (hn : f ≠ 0) :
    ∃ T : Finset K, T.card ≤ f.totalDegree ∧
      ∀ x : σ → K, eval x f = 0 → x default ∈ T := by
  classical
  let g := uniqueAlgEquiv K σ f
  have h : g ≠ 0 := map_ne_zero_iff _ (uniqueAlgEquiv ..).injective |>.mpr hn
  refine ⟨g.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans ?_), ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_uniqueAlgEquiv]
    exact (Deg.total f).coeff_eq_zero (by simpa [Finsupp.weight_single])
  · intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h]
    exact (eval₂_uniqueAlgEquiv (φ := RingHom.id K) (a := x)).trans hx

/-- Uniform bound on bad bases for a single Witt variable. -/
theorem badBound : BadBound := by
  intro s _ A
  filter_upwards [projection s Unit A] with p hp
  intro _ K _ _ _ f hn hd
  obtain ⟨g, hg, dg, hz⟩ := hp f hn hd
  obtain ⟨T, hT, hroot⟩ := root_bound g hg
  refine ⟨T, hT.trans (dg.trans ?_), fun z h => hroot _ (hz z h)⟩
  simp only [Fintype.card_unit]
  apply le_trans _ (rise_iter_one A s)
  obtain (_ | s) := s
  · exact False.elim (NeZero.ne (0 : ℕ) rfl)
  rw [Function.iterate_succ_apply', Nat.add_sub_cancel]
  have h : ∀ a, a ≤ rise 1 a := fun a => le_rise_iter 1 1 a
  exact (h _).trans (by omega)

end OAI.NumberTheory.ABC.Zero
