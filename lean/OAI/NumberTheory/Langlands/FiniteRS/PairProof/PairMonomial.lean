module

public import OAI.NumberTheory.Langlands.FiniteRS.PairDefs
public import OAI.NumberTheory.Langlands.FiniteRS.API

/-!
# Monomiality on segment pairs

Sum orders over the rectangle of letters. With heights h ≥ k, the
unit shift in the order formula for gamma lets us telescope along
the height h. One boundary is exactly the orders for pair L; the
other (traversed in reverse) those for the dual.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.PairProof

open BZ MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ψ : AddCharacter K}


section

variable [Roots K]

open scoped Classical in
def test (σ τ : UPCusp K) (z : ℂ) : ℤ :=
  if σ.toIrr.nu z = τ.toIrr.dual then 1 else 0

lemma test_count (σ τ : UPCusp K) (z : ℂ) :
    test σ τ z = (uscRoots σ τ).val.count ((resCard K : ℂ) ^ z) := by
  simp [test, Multiset.count_eq_of_nodup (uscRoots _ _).nodup, ← Roots.mem_cpow]

lemma test_dual (σ τ : UPCusp K) (z : ℂ) :
    test σ.dual τ.dual z = test σ τ (-z) := by
  rw [test_count, test_count, Complex.cpow_neg, Roots.dual]
  nth_rw 1 [← inv_inv ((resCard K : ℂ) ^ z)]
  rw [Multiset.count_map_eq_count' _ _ inv_injective]

def jump (s t : Seg K) (j : ℕ) : ℂ :=
  s.exp + t.exp + ((s.ht : ℂ) + t.ht)/2 - j

def strip (s t : Seg K) (z : ℂ) (j i : ℕ) : ℤ :=
  test s.base t.base (z + jump s t j - i)

lemma ord_seg {s t : Seg K} (h : t.ht ≤ s.ht) (z : ℂ) :
    (ofRoots (resCard K) (segRoots s t)).ord z =
      - ∑ j ∈ Finset.range (t.ht+1), strip s t z j 0 := by
  have hq := one_lt_resCard K
  rw [segRoots, min_eq_right h]
  change (ofRoots _ (∑ j ∈ Finset.range (t.ht+1),
    (uscRoots s.base t.base).val.map ((resCard K : ℂ) ^ (-jump s t j) * ·))).ord z = _
  rw [ofRoots_sum, ord_prod, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← translate_ofRoots hq, ord_translate, ord_ofRoots hq, strip, Nat.cast_zero,
    sub_zero, test_count]

lemma ord_dual_seg {s t : Seg K} (h : t.ht ≤ s.ht) (z : ℂ) :
    (ofRoots (resCard K) (segRoots s.dual t.dual)).ord (1-z) =
      - ∑ j ∈ Finset.range (t.ht+1), strip s t z j (s.ht+1) := by
  rw [ord_seg (by simpa), neg_inj, Seg.ht_dual, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ t.ht := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [strip, strip, Seg.base_dual, Seg.base_dual, test_dual]
  congr 1
  simp [jump, Nat.cast_sub hj']
  ring

variable [Factors K]

omit [Roots K] in
lemma ord_seg_letter (hψ : ψ ≠ 1) (s t : Seg K) (i j : ℕ) (z : ℂ) :
    (pairGamma ψ (s.letter i).toIrr (t.letter j).toIrr).ord z =
      strip s t z j i - strip s t z j (i+1) := by
  simp only [Letter.toIrr, Seg.exp_letter, Seg.base_letter]
  rw [Factors.nu hψ, Factors.symm hψ, Factors.nu hψ, Factors.symm hψ,
    ord_translate, ord_translate, Factors.ord_usc hψ]
  change test _ _ _ - test _ _ _ = _
  simp only [strip, jump]
  congr 2 <;> push_cast <;> ring

omit [Roots K] in
lemma ord_sum (hψ : ψ ≠ 1) {π : Irr K} {s : Seg K} (h : π.support = ↑s.letters)
    (τ : Irr K) (z : ℂ) :
    (pairGamma ψ π τ).ord z =
      ∑ i ∈ Finset.range (s.ht+1), (pairGamma ψ (s.letter i).toIrr τ).ord z := by
  rw [← ord_prod, Factors.support hψ, h]
  change ord (Multiset.map _ (Multiset.map s.letter (Multiset.range _))).prod z = _
  rw [Multiset.map_map]
  rfl

public lemma ord_epsilon_seg (hψ : ψ ≠ 1) {s t : Seg K} (h : t.ht ≤ s.ht)
    {π τ : Irr K} (hπ : π.support = ↑s.letters) (hτ : τ.support = ↑t.letters)
    (hl : pairRoots π τ = segRoots s t)
    (hd : pairRoots π.dual τ.dual = segRoots s.dual t.dual) (z : ℂ) :
    (pairEpsilon ψ π τ).ord z = 0 := by
  suffices (pairGamma ψ π τ).ord z =
      ∑ j ∈ Finset.range (t.ht+1), (strip s t z j 0 - strip s t z j (s.ht+1)) by
    rw [pairEpsilon, pairL, pairL, hl, hd, ord_div, ord_mul, this, ord_reflect, ord_seg h,
      ord_dual_seg h, Finset.sum_sub_distrib]
    abel
  rw [Factors.symm hψ, ord_sum hψ hτ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Factors.symm hψ, ord_sum hψ hπ, ← Finset.sum_range_sub']
  exact Finset.sum_congr rfl fun i _ => ord_seg_letter hψ ..

public lemma degree_pow {q : ℕ} {f : MerUnits} {d : ℤ} (h : f.HasDegree q d) (n : ℕ) :
    (f ^ n).HasDegree q (d * n) := by
  induction n with
  | zero => simpa using hasDegree_one
  | succ n ih => simpa [pow_succ, mul_add] using ih.mul h

lemma degree_Qpow (q : ℕ) (d : ℤ) :
    (expLinear (-(Real.log q : ℂ)) ^ d).HasDegree q d := by
  have h : (expLinear (-(Real.log q : ℂ))).HasDegree q 1 := by
    rw [HasDegree, Int.cast_one, mul_one]
    exact hasExponent_expLinear _
  cases d with
  | ofNat n => simpa using degree_pow h n
  | negSucc n =>
    rw [zpow_negSucc]
    rw [show Int.negSucc n = -(1 * ((n+1 : ℕ) : ℤ)) from by rw [one_mul]; rfl]
    exact (degree_pow h (n+1)).inv

omit [Roots K] in
public lemma degree_of_ord (hψ : ψ ≠ 1) {π τ : Irr K}
    (ho : ∀ z, (pairEpsilon ψ π τ).ord z = 0) :
    ∃ d, (pairEpsilon ψ π τ).HasDegree (resCard K) d := by
  have hq := one_lt_resCard K
  suffices hr : (pairEpsilon ψ π τ).val ∈ rational (resCard K) by
    obtain ⟨d,c,h⟩ := monomial_of_rat hq _ hr ho
    rw [h]
    exact ⟨_, (hasDegree_const c).mul (degree_Qpow _ _)⟩
  rw [pairEpsilon, map_div, map_mul, val_reflect]
  exact (rational _).div_mem (mul_mem (Factors.rational_mem hψ π τ) (ofRoots_mem_rational hq _))
    (reflect_mem_rational _ (ofRoots_mem_rational hq _))

end

/-! ## Reduction by blocks -/

public section

variable {π : Irr K} {b : Multiset (Irr K)}

lemma gamma_support [Factors K] (hψ : ψ ≠ 1)
    (h : π.support = b.bind Irr.support) (τ : Irr K) :
    pairGamma ψ π τ = (b.map fun ρ => pairGamma ψ ρ τ).prod := by
  rw [Factors.support hψ, h, Multiset.map_bind, Multiset.prod_bind]
  simp only [← Factors.support hψ]

lemma roots_blocks (h : π.blocks = b.bind Irr.blocks) (τ : Irr K) :
    pairRoots π τ = b.bind fun ρ => pairRoots ρ τ := by
  unfold pairRoots
  rw [h, Multiset.bind_assoc]

lemma ofRoots_bind {ι : Type*} (q : ℕ) (s : Multiset ι) (r : ι → Multiset ℂ) :
    ofRoots q (s.bind r) = (s.map fun i => ofRoots q (r i)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons i s ih => simp [ih]

lemma L_blocks (h : π.blocks = b.bind Irr.blocks) (τ : Irr K) :
    pairL π τ = (b.map fun ρ => pairL ρ τ).prod := by
  unfold pairL
  rw [roots_blocks h, ofRoots_bind]

lemma epsilon_of_sum [Factors K] (hψ : ψ ≠ 1) (h : π.blocks = b.bind Irr.blocks)
    (hd : π.dual.blocks = (b.map Irr.dual).bind Irr.blocks)
    (hs : π.support = b.bind Irr.support) (τ : Irr K) :
    pairEpsilon ψ π τ = (b.map fun ρ => pairEpsilon ψ ρ τ).prod := by
  unfold pairEpsilon
  rw [gamma_support hψ hs, L_blocks h, L_blocks hd, map_multiset_prod,
    Multiset.map_map, Multiset.map_map, Multiset.prod_map_div, Multiset.prod_map_mul]
  rfl

lemma degree_prod {ι : Type*} {q : ℕ} (s : Multiset ι)
    {f : ι → MerUnits} {d : ι → ℤ} (h : ∀ i ∈ s, (f i).HasDegree q (d i)) :
    (s.map f).prod.HasDegree q (s.map d).sum := by
  induction s using Multiset.induction with
  | empty => simpa using hasDegree_one
  | cons i s ih =>
    simp only [Multiset.forall_mem_cons] at h
    simpa using h.1.mul (ih h.2)

variable [Roots K]

lemma segRoots_symm (s t : Seg K) : segRoots s t = segRoots t s := by
  unfold segRoots
  rw [Roots.symm s.base, min_comm, add_comm (s.exp : ℂ), add_comm (s.ht : ℂ)]

lemma roots_symm (π τ : Irr K) : pairRoots π τ = pairRoots τ π := by
  unfold pairRoots
  rw [Multiset.bind_bind]
  congr 1
  funext _
  congr 1
  funext _
  exact segRoots_symm ..

lemma L_symm (π τ : Irr K) : pairL π τ = pairL τ π := by
  unfold pairL
  rw [roots_symm]

lemma epsilon_symm [Factors K] (hψ : ψ ≠ 1) (π τ : Irr K) :
    pairEpsilon ψ π τ = pairEpsilon ψ τ π := by
  unfold pairEpsilon
  rw [Factors.symm hψ, L_symm π τ, L_symm π.dual]

end
end OAI.NumberTheory.Langlands.FiniteRS.PairProof
