module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.AF.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Bisect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Median
public import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
# FP approximation of spectral medians

The comparison step uses Descartes' rule of signs on the
(real) characteristic polynomial. Arbitrarily assign a + or −
to each zero coefficient. Then the number of changes bounds
the number of positive roots above, while degree minus changes
bounds the number of negative roots above. These bounds suffice for
a comparison with a given indexed eigenvalue (when **that**
shifted eigenvalue is zero, indifference is fine).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

namespace Inertia

open Finset Polynomial

/-- Number of sign changes in a degree-`d` list. -/
def changes (d : ℕ) (s : ℕ → SignType) : ℕ :=
  ∑ i ∈ range d, if s i = s (i+1) then 0 else 1

lemma count (d : ℕ) (s : ℕ → SignType) :
    (((List.range (d+1)).reverse.map s).destutter (· ≠ ·)).length =
      changes d s + 1 := by
  suffices ((((List.range d).reverse).map s).destutter' (· ≠ ·) (s d)).length =
      changes d s + 1 by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact this
  unfold changes
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.destutter'_cons, sum_range_succ]
    by_cases h : s (d+1) = s d
    · rw [_root_.ite_eq_right (not_not.mpr h), _root_.ite_eq_left h.symm, h, ih, add_zero]
    · rw [_root_.ite_eq_left h, _root_.ite_eq_right (Ne.symm h), List.length_cons, ih]

lemma upper {P : ℝ[X]} (hp : P ≠ 0) (s : ℕ → SignType)
    (hs : ∀ i, P.coeff i ≠ 0 → s i = SignType.sign (P.coeff i)) :
    P.roots.countP (0 < ·) ≤ changes P.natDegree s := by
  apply le_trans P.roots_countP_pos_le_signVariations
  unfold signVariations coeffList List.signVariations
  rw [Nat.sub_le_iff_le_add, ← count, withBotSucc_degree_eq_natDegree_add_one hp,
    List.map_map, List.filter_map]
  apply List.IsChain.length_le_length_destutter_ne _ (List.isChain_destutter _ _)
  refine (List.destutter_sublist _ _).trans ?_
  rw [List.map_congr_left (g := s)]
  · exact List.filter_sublist.map s
  intro i hi
  obtain ⟨_, hi⟩ := List.mem_filter.mp hi
  exact (hs _ (by simpa using hi)).symm

lemma complement (d : ℕ) (s : ℕ → SignType) (hn : ∀ i, s i ≠ 0) :
    changes d s + changes d (fun i => s i * (-1)^i) = d := by
  have test : ∀ a b c : SignType, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      (if a = b then 0 else 1) + (if a*c = b*(c * -1) then 0 else 1) = 1 := by decide
  rw [changes, changes, ← sum_add_distrib]
  calc
    _ = ∑ _i ∈ range d, 1 := by
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      apply test _ _ _ (hn _) (hn _) (pow_ne_zero _ (by decide))
    _ = d := by simp

lemma lower {P : ℝ[X]} (hp : P ≠ 0) (s : ℕ → SignType)
    (hs : ∀ i, P.coeff i ≠ 0 → s i = SignType.sign (P.coeff i))
    (hn : ∀ i, s i ≠ 0) :
    changes P.natDegree s + P.roots.countP (· < 0) ≤ P.natDegree := by
  have hp' : P.comp (-X) ≠ 0 := by simp [comp_eq_zero_iff, hp, X_ne_zero]
  have h := upper hp' (fun i => s i * (-1)^i) (by
    intro i
    rw [show (-X : ℝ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff]
    intro hi
    rw [hs i (left_ne_zero_of_mul hi), sign_mul, sign_pow,
      sign_eq_neg_one_iff.mpr (show (-1:ℝ) < 0 by norm_num)])
  rw [roots_comp_neg_X, natDegree_comp, natDegree_neg, natDegree_X, mul_one,
    Multiset.countP_map] at h
  apply le_trans _ (complement P.natDegree s hn).le
  rw [Multiset.countP_eq_card_filter]
  exact Nat.add_le_add_left (by simpa using h) _

def tally (d : ℕ) (c : ℕ → ℝ) : ℕ :=
  ∑ i ∈ range d, if c i < 0 ↔ c (i+1) < 0 then 0 else 1

lemma compare {d : ℕ} (f : Fin d → ℝ) (hf : Antitone f) (c : ℕ → ℝ)
    (hc : c = (∏ i, (X - C (f i))).coeff) (j : Fin d) :
    (j.val < tally d c → 0 ≤ f j) ∧
    (¬j.val < tally d c → f j ≤ 0) := by
  let P : ℝ[X] := ∏ i, (X - C (f i))
  let s : ℕ → SignType := fun i => if c i < 0 then -1 else 1
  have ht : tally d c = changes d s := by
    apply sum_congr rfl
    intro i _
    congr 1
    unfold s
    by_cases h : c i < 0 <;> by_cases k : c (i+1) < 0 <;> simp +decide [h,k]
  have hs : ∀ i, P.coeff i ≠ 0 → s i = SignType.sign (P.coeff i) := by
    rw [← show c = P.coeff from hc]
    intro i hi
    unfold s
    split
    · exact (sign_eq_neg_one_iff.mpr ‹_›).symm
    · exact (sign_eq_one_iff.mpr (by order)).symm
  have hp : P ≠ 0 := (monic_prod_X_sub_C _ _).ne_zero
  have hdeg : P.natDegree = d := by simp [P]
  have hroots : P.roots = univ.val.map f := by
    simpa only [Multiset.map_map] using! roots_multiset_prod_X_sub_C (univ.val.map f)
  rw [ht]
  constructor
  · intro h
    by_contra! h'
    have hn := lower hp s hs (by intro; unfold s; split <;> decide)
    rw [hdeg, hroots, Multiset.countP_map] at hn
    have : changes d s + #(Ici j) ≤ d :=
      (Nat.add_le_add_left (card_le_card (t := {i | f i < 0})
        (fun i hi => mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (hf (mem_Ici.mp hi)) h'⟩)) _).trans hn
    rw [Fin.card_Ici] at this
    omega
  · intro h
    by_contra! h'
    have hn := upper hp s hs
    rw [hdeg, hroots, Multiset.countP_map] at hn
    have : #(Iic j) ≤ changes d s :=
      (card_le_card (t := {i | 0 < f i})
        (fun i hi => mem_filter.mpr ⟨mem_univ _, h'.trans_le (hf (mem_Iic.mp hi))⟩)).trans hn
    rw [Fin.card_Iic] at this
    omega

open Recovery.Kernel

def c (d : ℕ) (a : ℕ → ℕ → ℂ) (q : ℝ) (k : ℕ) : ℝ :=
  (charN d (fun i j => 2⁻¹ * (a i j + star (a j i)) - if i = j then (q:ℂ) else 0) k).re

lemma c_eq (d : ℕ) (a : ℕ → ℕ → ℂ) (q : ℝ) :
    c d a q = (∏ i, (X - C ((hermitian (matN d a)).eigenvalues₀ i - q))).coeff := by
  let A := herm (matN d a)
  have h := hermitian (matN d a)
  change A.IsHermitian at h
  let P := ∏ i, (X - C (h.eigenvalues₀ i - q))
  have hm : (A - Matrix.scalar _ (q:ℂ)).charpoly = P.map Complex.ofRealHom := by
    rw [Matrix.charpoly_sub_scalar, h.charpoly_eq, Polynomial.prod_comp]
    unfold P
    rw [Polynomial.map_prod]
    apply Fintype.prod_equiv (Fintype.equivOfCardEq (by simp)).symm
    intro i
    rw [sub_comp, X_comp, C_comp, Polynomial.map_sub, map_X, map_C]
    change _ = X - C (↑(h.eigenvalues i - q):ℂ)
    rw [Complex.ofReal_sub, map_sub]
    change X + C (q:ℂ) - C (↑(h.eigenvalues i):ℂ) = _
    abel
  have hm' : matN d (fun i j => 2⁻¹ * (a i j + star (a j i)) -
      if i = j then (q:ℂ) else 0) = A - Matrix.scalar _ (q:ℂ) := by
    ext i j : 2
    simp [A, herm, matN, Matrix.scalar_apply, Matrix.diagonal_apply, mul_add, ← Fin.ext_iff]
  funext k
  rw [c, charN, hm', hm, coeff_map]
  rfl

def test (d : ℕ) (a : ℕ → ℕ → ℂ) (q : ℝ) : Prop :=
  if 0 < d then d/2 < tally d (c d a q) else q ≤ 0

lemma test_correct (d : ℕ) (a : ℕ → ℕ → ℂ) (q : ℝ) :
    (test d a q → q ≤ medAt d a) ∧ (¬test d a q → medAt d a ≤ q) := by
  rw [test, medAt, median]
  by_cases hd : 0 < d
  · rw [_root_.ite_eq_left hd, _root_.dite_eq_left hd]
    have h := hermitian (matN d a)
    have hc := compare (fun i => h.eigenvalues₀ i - q)
      (fun _ _ e => sub_le_sub_right (h.eigenvalues₀_antitone e) _) _ (c_eq d a q) (mid hd)
    rw [show tally (Fintype.card (Fin d)) = tally d by simp, sub_nonneg, sub_nonpos] at hc
    exact hc
  · rw [_root_.ite_eq_right hd, _root_.dite_eq_right hd]
    exact ⟨id, le_of_not_ge⟩

end Inertia

open Inertia Recovery.Kernel

variable {α : Type} [Code α] {d : α → ℕ} {a : α → ℕ → ℕ → ℂ}

private lemma room (d : ℕ) : (d:ℝ)^2 ≤ 2^(d*2) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.lt_two_pow_self.le) 2

lemma FE.medAt (hd : F d)
    (ha : FC (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2)) :
    AR (fun x => medAt (d x) (a x)) := by
  obtain ⟨b, hb, h⟩ := ha.af.sizeSquare hd
  apply AF.bisect (b := fun x => d x * 2 + b x) (p := fun x => test (d x.1) (a x.1) x.2.2)
  · with_reducible_and_instances fun_prop
  · intro x
    rw [pow_add]
    exact (median_bound (A := matN _ _) fun i j => h x _ i.isLt _ j.isLt).trans
      (mul_le_mul_of_nonneg_right (room _) (by positivity))
  · unfold test tally c
    with_reducible_and_instances fun_prop
  · exact fun x n q hq => le_add_of_le_of_nonneg ((test_correct _ _ _).1 hq) (ulp_pos _).le
  · exact fun x n q hq => le_add_of_le_of_nonneg ((test_correct _ _ _).2 hq) (ulp_pos _).le

@[fun_prop] lemma AF.medAt (hd : F d)
    (ha : AC (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2)) :
    AR (fun x => medAt (d x) (a x)) := by
  obtain ⟨g, hg, e⟩ := ha.approx
  apply AF.limit (g := fun x => Recovery.Kernel.medAt (d x.1)
    (fun i j => g ((x.1, i, j), x.2 + d x.1 * 2)))
  · apply FE.medAt
    · with_reducible_and_instances fun_prop
    · with_reducible_and_instances fun_prop
  · intro x n
    apply (median_lip (fun i j => e (x, i, j) _)).trans
    exact (mul_le_mul_of_nonneg_right (room _) (ulp_pos _).le).trans_eq (pay_bits _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
