module

public import OAI.NumberTheory.Vojta.Geometry.WittTransition.ChartModels
import all OAI.NumberTheory.Vojta.Geometry.WittTransition.ChartModels
import OAI.NumberTheory.EffectiveVojta.Jacobian.GaussianElimination
import OAI.NumberTheory.EffectiveVojta.Jacobian.ClearedDegree

/-!
# Chart generators of bounded degree

Gaussian elimination gives short factorizations into elementary matrices.
Each step contributes at most two fractional generators and increases
the bound on numerator and denominator degrees by a factor of three.
The product of the denominators clears the whole family of generators.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
  {u : MvPolynomial I k →ₐ[k] K} {d e : ℕ}

/-! ## Low-degree fractions -/

/-- Fraction admitting a presentation with numerator and denominator degrees ≤ d. -/
def BoundedFraction (u : MvPolynomial I k →ₐ[k] K) (d : ℕ) (x : K) : Prop :=
  ∃ p q, x = u p / u q ∧ u q ≠ 0 ∧ p.totalDegree ≤ d ∧ q.totalDegree ≤ d

namespace BoundedFraction

variable {x y : K}

lemma deg_mul {p q : MvPolynomial I k} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) :
    (p * q).totalDegree ≤ d + e :=
  (totalDegree_mul ..).trans (Nat.add_le_add hp hq)

lemma mono (hx : BoundedFraction u d x) (h : d ≤ e) : BoundedFraction u e x :=
  let ⟨p, q, he, hne, hp, hq⟩ := hx
  ⟨p, q, he, hne, hp.trans h, hq.trans h⟩

lemma poly {p : MvPolynomial I k} (hp : p.totalDegree ≤ d) : BoundedFraction u d (u p) :=
  ⟨p, 1, by simp, by simp, hp, by simp⟩

lemma int {p : MvPolynomial I ℤ} (hp : p.totalDegree ≤ d) : BoundedFraction u d (integral u p) :=
  poly ((map_totalDegree_le ..).trans hp)

lemma zero : BoundedFraction u d 0 := by
  rw [← map_zero u]; exact poly (by simp)

lemma one : BoundedFraction u d 1 := by
  rw [← map_one u]; exact poly (by simp)

lemma neg (hx : BoundedFraction u d x) : BoundedFraction u d (-x) := by
  obtain ⟨p, q, rfl, hne, hp, hq⟩ := hx
  exact ⟨-p, q, by rw [map_neg, neg_div], hne, by simpa, hq⟩

lemma inv (hx : BoundedFraction u d x) (h : x ≠ 0) : BoundedFraction u d x⁻¹ := by
  obtain ⟨p, q, rfl, _, hp, hq⟩ := hx
  exact ⟨q, p, inv_div .., (div_ne_zero_iff.mp h).1, hq, hp⟩

lemma mul (hx : BoundedFraction u d x) (hy : BoundedFraction u e y) : BoundedFraction u (d + e) (x * y) := by
  obtain ⟨p, q, rfl, h, hp, hq⟩ := hx
  obtain ⟨p', q', rfl, h', hp', hq'⟩ := hy
  refine ⟨p * p', q * q', ?_, ?_, deg_mul hp hp', deg_mul hq hq'⟩
  · rw [div_mul_div_comm, map_mul, map_mul]
  · rw [map_mul]; exact mul_ne_zero h h'

lemma add (hx : BoundedFraction u d x) (hy : BoundedFraction u e y) : BoundedFraction u (d + e) (x + y) := by
  obtain ⟨p, q, rfl, h, hp, hq⟩ := hx
  obtain ⟨p', q', rfl, h', hp', hq'⟩ := hy
  refine ⟨p * q' + q * p', q * q', ?_, ?_, ?_, deg_mul hq hq'⟩
  · rw [div_add_div _ _ h h', map_add, map_mul, map_mul, map_mul]
  · rw [map_mul]; exact mul_ne_zero h h'
  · exact (totalDegree_add ..).trans (max_le (deg_mul hp hq') (deg_mul hq hp'))

-- A common denominator costs the sum of the individual degrees.
lemma common {s : Finset K} (hs : ∀ x ∈ s, BoundedFraction u d x) :
    ∃ q, u q ≠ 0 ∧ q.totalDegree ≤ s.card * d ∧
      ∀ x ∈ s, ∃ p, u p = u q * x ∧ p.totalDegree ≤ s.card * d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert x s hx ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨q, hq, hd, hp⟩ := ih hs.2
    obtain ⟨p', q', he, hq', hp', hd'⟩ := hs.1
    rw [Finset.card_insert_of_notMem hx, add_mul, one_mul]
    refine ⟨q * q', by rw [map_mul]; exact mul_ne_zero hq hq', deg_mul hd hd', ?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨⟨q * p', ?_, deg_mul hd hp'⟩, ?_⟩
    · rw [map_mul, map_mul, he, mul_assoc, mul_div_cancel₀ _ hq']
    intro y hy
    obtain ⟨p, he', hd''⟩ := hp y hy
    exact ⟨p * q', by rw [map_mul, map_mul, he', mul_right_comm], deg_mul hd'' hd'⟩

end BoundedFraction

/-! ## Bounded generators -/

/-- We can ensure `P G` by putting at most `c` fractions of degree at most `d` in `G`. -/
def HasBoundedGenerators (u : MvPolynomial I k →ₐ[k] K) (d c : ℕ) (P : Finset K → Prop) : Prop :=
  ∃ s : Finset K, s.card ≤ c ∧ (∀ x ∈ s, BoundedFraction u d x) ∧ ∀ G, s ⊆ G → P G

variable {c c' : ℕ} {b : ℝ}

lemma BoundedFraction.hasBoundedGenerators {x : K} (h : BoundedFraction u d x) (hb : 1 ≤ b) :
    HasBoundedGenerators u d 1 (fun G => x ∈ cost k G b) :=
  ⟨{x}, by simp, by simpa, fun _ hs =>
    cost_mono hb (gen_mem_cost (hs (Finset.mem_singleton_self x)))⟩

namespace HasBoundedGenerators

variable {P P' : Finset K → Prop}

lemma free (h : ∀ G, P G) : HasBoundedGenerators u d c P :=
  ⟨∅, by simp, by simp, fun G _ => h G⟩

lemma relax (h : HasBoundedGenerators u d c P) (hd : d ≤ e) (hc : c ≤ c') : HasBoundedGenerators u e c' P :=
  let ⟨s, hl, hs, hP⟩ := h
  ⟨s, hl.trans hc, fun x hx => (hs x hx).mono hd, hP⟩

lemma imp (h : HasBoundedGenerators u d c P) (f : ∀ G, P G → P' G) : HasBoundedGenerators u d c P' :=
  let ⟨s, hl, hs, hP⟩ := h
  ⟨s, hl, hs, fun G hsub => f G (hP G hsub)⟩

lemma and (h : HasBoundedGenerators u d c P) (h' : HasBoundedGenerators u d c' P') :
    HasBoundedGenerators u d (c + c') (fun G => P G ∧ P' G) := by
  classical
  obtain ⟨s, hl, hs, hP⟩ := h
  obtain ⟨t, hl', ht, hP'⟩ := h'
  refine ⟨s ∪ t, (Finset.card_union_le ..).trans (Nat.add_le_add hl hl'), ?_, ?_⟩
  · exact fun x hx => (Finset.mem_union.mp hx).elim (hs x) (ht x)
  · intro G hsub
    rw [Finset.union_subset_iff] at hsub
    exact ⟨hP G hsub.1, hP' G hsub.2⟩

lemma family {A : Type} [Fintype A] {Q : A → Finset K → Prop} (h : ∀ a, HasBoundedGenerators u d c (Q a)) :
    HasBoundedGenerators u d (Fintype.card A * c) (fun G => ∀ a, Q a G) := by
  classical
  choose s hl hs hQ using h
  refine ⟨Finset.univ.biUnion s, Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => hl a),
    ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hx
    exact hs a x ha
  · exact fun G hsub a => hQ a G fun _ hx =>
      hsub (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩)

lemma exists_clearing (h : HasBoundedGenerators u d c P) : ∃ G, G.card ≤ c ∧ Clears u G (c * d) ∧ P G := by
  obtain ⟨s, hl, hs, hP⟩ := h
  obtain ⟨q, hne, hd, hp⟩ := BoundedFraction.common hs
  have hle := Nat.mul_le_mul_right d hl
  refine ⟨s, hl, clears_of_gens _ _ _ _ hne ?_, hP _ (by rfl)⟩
  rintro x (rfl | hx)
  · exact ⟨q, (mul_one _).symm, hd.trans hle⟩
  · obtain ⟨p, he, hd⟩ := hp x hx
    exact ⟨p, he, hd.trans hle⟩

end HasBoundedGenerators

variable [Fintype I] [DecidableEq I]

/-! ## Degree growth under elementary row operations -/

section
open Matrix

def BoundedEntries (u : MvPolynomial I k →ₐ[k] K) (d : ℕ) (A : Matrix I I K) : Prop :=
  ∀ i j, BoundedFraction u d (A i j)

/-- At step m, A is the current matrix, B the accumulated left multiplier.
We can still recover M from A by a list of elementary matrices. -/
def BoundedRowReduction (u : MvPolynomial I k →ₐ[k] K) (d : ℕ) (b : ℝ) (M : Matrix I I K)
    (m : ℕ) (A : Matrix I I K) : Prop :=
  BoundedEntries u (3 ^ m * d) A ∧
    ∃ (B : Matrix I I K) (ls : List (Matrix I I K)),
      B * M = A ∧ BoundedEntries u (3 ^ m * d) B ∧
      ls.length = m ∧ ls.prod * A = M ∧
      HasBoundedGenerators u (3 ^ m * d) (2 * m) (fun G => ∀ E ∈ ls, SmallMatrix k G b E)

variable {M A : Matrix I I K} {m : ℕ}

lemma BoundedRowReduction.start (h : BoundedEntries u d M) : BoundedRowReduction u d b M 0 M := by
  unfold BoundedRowReduction
  rw [pow_zero, one_mul]
  refine ⟨h, 1, [], one_mul _, ?_, rfl, one_mul _, .free (by simp)⟩
  intro i j
  rw [Matrix.one_apply]
  split
  · exact BoundedFraction.one
  · exact BoundedFraction.zero

lemma BoundedRowReduction.step (h : BoundedRowReduction u d b M m A) {T E : Matrix I I K} (he : E * T = 1)
    (hmul : ∀ B, BoundedEntries u (3 ^ m * d) B → BoundedEntries u (3 * (3 ^ m * d)) (T * B))
    (hcost : HasBoundedGenerators u (3 ^ m * d) 2 (fun G => SmallMatrix k G b E)) :
    BoundedRowReduction u d b M (m + 1) (T * A) := by
  obtain ⟨hA, B, ls, hBM, hB, hlen, hls, hbuy⟩ := h
  unfold BoundedRowReduction
  rw [pow_succ', mul_assoc, Nat.mul_succ]
  refine ⟨hmul _ hA, T * B, ls ++ [E], by rw [mul_assoc, hBM], hmul _ hB, by simp [hlen],
    ?_, ?_⟩
  · rw [List.prod_append, List.prod_singleton, mul_assoc, ← mul_assoc E, he, one_mul, hls]
  · refine ((hbuy.and hcost).relax (by omega) le_rfl).imp ?_
    rintro G ⟨hG, hE⟩ D hD
    rcases List.mem_append.mp hD with hD | hD
    · exact hG D hD
    · rwa [List.mem_singleton.mp hD]

lemma BoundedRowReduction.forward (hM : M.det ≠ 0) (hb : 1 ≤ b) :
    ForwardGauss (BoundedRowReduction u d b M) where
  regular := by
    rintro m A ⟨_, B, ls, _, _, _, he, _⟩
    rw [← he, det_mul, mul_ne_zero_iff] at hM
    exact hM.2
  add := by
    intro m A i j x h hij hx
    have hc : BoundedFraction u (3 ^ m * d) x := by
      rcases hx with rfl | rfl
      · exact BoundedFraction.one
      · exact (h.1 i j).neg
    refine h.step (E := transvection i j (-x)) ?_ ?_ ?_
    · rw [transvection_mul_transvection_same _ _ hij, neg_add_cancel, transvection_zero]
    · intro B hB r s
      by_cases hr : r = i
      · rw [hr, transvection_mul_apply_same]
        exact ((hB i s).add (hc.mul (hB j s))).mono (by omega)
      · rw [transvection_mul_apply_of_ne _ _ _ _ hr]
        exact (hB r s).mono (by omega)
    · exact ((hc.neg.hasBoundedGenerators hb).relax le_rfl (by decide)).imp fun _ hg =>
        .inr ⟨i, j, -x, hij, rfl, hg⟩
  scale := by
    intro m A i h hx
    let x := A i i
    have hc : BoundedFraction u (3 ^ m * d) x := h.1 i i
    have hc' := hc.inv hx
    refine h.step (E := diagOne i x) ?_ ?_ ?_
    · unfold diagOne
      rw [diagonal_mul_diagonal, ← diagonal_one]
      apply congrArg diagonal
      funext j
      split
      · exact mul_inv_cancel₀ hx
      · exact one_mul _
    · intro B hB r s
      rw [diagOne, diagonal_mul]
      split
      · exact (hc'.mul (hB r s)).mono (by omega)
      · rw [one_mul]; exact (hB r s).mono (by omega)
    · refine ((hc.hasBoundedGenerators hb).and (hc'.hasBoundedGenerators hb)).imp fun G hg => ?_
      have ne j : (if j = i then x else 1) ≠ 0 := by split; exact hx; exact one_ne_zero
      refine Or.inl ⟨fun j => Units.mk0 _ (ne j), rfl, ?_⟩
      intro j
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]
      split
      · exact hg
      · rw [inv_one, and_self]
        exact one_mem_cost (zero_le_one.trans hb)

end

/-! ## Putting the charts together -/

/-- Bounds the number of generators, the number of charts and
the factorization lengths plus one. -/
@[expose] public def generatorBound (n : ℕ) : ℕ :=
  4 * (n + 1) ^ 3

/-- Degree bound per fractional generator. -/
@[expose] public def fractionDegreeBound (n : ℕ) : ℕ :=
  3 ^ ((n + 1) ^ 2) * (4 * n + 1)

variable {n : ℕ}

public lemma square_le_generatorBound (n : ℕ) : (n + 1) ^ 2 ≤ generatorBound n := by
  unfold generatorBound
  exact (Nat.pow_le_pow_right (by omega) (show 2 ≤ 3 by decide)).trans (by omega)

lemma hasBoundedGenerators_of_chart {Z : MvPolynomial I ℤ} {N : I → MvPolynomial I ℤ}
    (hi : Fintype.card I ≤ n) (dz : Z.totalDegree ≤ n) (dn : ∀ i, (N i).totalDegree ≤ n)
    (hz : integral u Z ≠ 0) (hj : integral u (clearedJacobian Z N) ≠ 0) (hb : 1 ≤ b) :
    HasBoundedGenerators u (fractionDegreeBound n) (4 * (n + 1) ^ 2)
      (fun G => ∃ m, m + 1 ≤ generatorBound n ∧ GoodChart Z N k (integral u) G b m) := by
  let q := (integral u Z)⁻¹
  let M := jac Z N (integral u) q
  have hd : M.det ≠ 0 := by
    rw [det_jac]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz)) hj
  have hc : BoundedFraction u n q := (BoundedFraction.int dz).inv hz
  have hM : BoundedEntries u (4 * n + 1) M := by
    intro i j
    rw [show M i j = q ^ 2 * integral u (Z * pderiv j (N i) - N i * pderiv j Z) from rfl, sq]
    have he := (degree_clearedEntry Z (N i) j).trans (Nat.add_le_add dz (dn i))
    exact ((hc.mul hc).mul (BoundedFraction.int he)).mono (by omega)
  -- Base data at the starting degree
  have hq := (hc.mono (show n ≤ 4 * n + 1 by omega)).hasBoundedGenerators hb
  have hx i : BoundedFraction u (4 * n + 1) (integral u (X i)) := BoundedFraction.int (by simp)
  have hy i : BoundedFraction u (4 * n + 1) (integral u (N i) * q) :=
    ((BoundedFraction.int (dn i)).mul hc).mono (by omega)
  have hx' := HasBoundedGenerators.family (fun i => (hx i).hasBoundedGenerators hb)
  have hy' := HasBoundedGenerators.family (fun i => (hy i).hasBoundedGenerators hb)
  have hM' := HasBoundedGenerators.family (fun i =>
    HasBoundedGenerators.family (fun j => (hM i j).hasBoundedGenerators hb))
  have hbase := hq.and (hx'.and (hy'.and hM'))
  -- A factorization and the inverse matrix at the final degree
  obtain ⟨m, hm, _, B, ls, he, hB, hlen, hl, hbuy⟩ :=
    (BoundedRowReduction.forward hd hb).reach (BoundedRowReduction.start hM)
  have hB' := HasBoundedGenerators.family (fun i =>
    HasBoundedGenerators.family (fun j => (hB i j).hasBoundedGenerators hb))
  -- Number of generators and degree accounting
  have hm' : m + 1 ≤ (n + 1) ^ 2 := by
    calc
      _ ≤ n * (2 + n) + 1 := Nat.add_le_add_right (hm.trans (by gcongr)) _
      _ = _ := by ring
  have hsmall : 4 * n + 1 ≤ 3 ^ m * (4 * n + 1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hd' : 3 ^ m * (4 * n + 1) ≤ fractionDegreeBound n := by
    unfold fractionDegreeBound
    gcongr
    omega
  have hall := (hbase.relax hsmall le_rfl).and (hB'.and hbuy)
  refine (hall.relax hd' ?_).imp ?_
  · linarith only [hi, hm', Nat.mul_le_mul hi hi, Nat.zero_le n]
  · rintro G ⟨⟨pq, px, py, pM⟩, pB, pls⟩
    rw [mul_one] at hl
    exact ⟨m, hm'.trans (square_le_generatorBound _), q, mul_inv_cancel₀ hz, pq, px, py, pM,
      ⟨B, mul_eq_one_comm.mp he, pB⟩, ls, hlen, hl, pls⟩

open Filter

/-- Uniform chart data for the positive-slot concentration argument. -/
public theorem exists_common_chart_generators {A : Type} [Fintype A]
    (hi : Fintype.card I ≤ n) (ha : Fintype.card A ≤ n)
    {Z : MvPolynomial I ℤ} {N : A → I → MvPolynomial I ℤ}
    (dz : Z.totalDegree ≤ n) (dn : ∀ a i, (N a i).totalDegree ≤ n)
    (hz : Z ≠ 0) (hj : ∀ a, clearedJacobian Z (N a) ≠ 0) (hb : 1 ≤ b) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (R : Type) [Field R] [Algebra (ZMod p) R]
      (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (_ : Function.Injective u),
        ∃ G : Finset R, G.card ≤ generatorBound n ∧ Clears u G (generatorBound n * fractionDegreeBound n) ∧
          ∀ a, ∃ m, m + 1 ≤ generatorBound n ∧
            GoodChart Z (N a) (ZMod p) (integral u) G b m := by
  filter_upwards [survives _ hz, eventually_all.mpr (fun a => survives _ (hj a))]
    with p hp hj'
  intro _ R _ _ v hv
  have hz' : integral v Z ≠ 0 := (map_ne_zero_iff _ hv).mpr hp
  have h := HasBoundedGenerators.family (fun a =>
    hasBoundedGenerators_of_chart hi dz (dn a) hz' ((map_ne_zero_iff _ hv).mpr (hj' a)) hb)
  refine (h.relax le_rfl ?_).exists_clearing
  calc
    _ ≤ (n + 1) * (4 * (n + 1) ^ 2) := Nat.mul_le_mul_right _ (ha.trans (Nat.le_succ _))
    _ = _ := by unfold generatorBound; ring

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
