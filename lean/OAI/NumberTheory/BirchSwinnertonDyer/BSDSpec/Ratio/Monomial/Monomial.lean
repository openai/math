module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Scaled
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Character rank rule

On an algebraically independent tuple, the algebraic rank of
scaled Laurent monomials equals the rational
rank of their exponent vectors, by distinct exponents for the independent
rows, and clearing denominators for each remaining row.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Monomial

open Set Cardinal AlgebraicIndependent Module

variable {F : Type} [Field F] [Algebra F ℂ]

private noncomputable abbrev mat (F : Type) [Field F] [Algebra F ℂ] := matroid F ℂ

open IntermediateField

/-! ## Rank in the matroid of algebraic independence -/

variable {I J : Type} {s t : Set ℂ}

private lemma inside {x : ℂ} (h : x ∈ s) : x ∈ (mat F).closure s :=
  (mat F).subset_closure _ (subset_univ _) h

private lemma rank_le (h : s ⊆ (mat F).closure t) : (mat F).cRk s ≤ (mat F).cRk t :=
  ((mat F).cRk_mono h).trans ((mat F).cRk_closure t).le

private lemma rank_ai {x : I → ℂ} (h : AlgebraicIndependent F x) :
    (mat F).cRk (range x) = #I := by
  have ind : (mat F).Indep (range x) := h.coe_range
  rw [← ind.cRk_eq_cardinalMk]
  simpa using mk_range_eq_of_injective h.injective

private lemma rank_field (L : IntermediateField F ℂ) :
    Algebra.trdeg F L = (mat F).cRk (L : Set ℂ) := by
  apply le_antisymm
  · refine ciSup_le' ?_
    rintro ⟨u,h⟩
    have ai := h.map' L.val.injective
    refine (rank_ai ai).ge.trans ((mat F).cRk_mono ?_)
    rintro _ ⟨x,rfl⟩
    exact x.val.property
  · refine Matroid.cRk_le_iff.mpr (fun u hu => ?_)
    let f (x : u) : L := ⟨x,hu.subset x.prop⟩
    have ai : AlgebraicIndependent F f := of_comp L.val hu.indep
    exact ai.cardinalMk_le_trdeg

private lemma mem_iff {x : ℂ} :
    x ∈ (mat F).closure s ↔ IsAlgebraic (Algebra.adjoin F s) x := by
  rw [mat, matroid_closure_eq]
  exact Subalgebra.mem_algebraicClosure _ _

private noncomputable def cl (F : Type) [Field F] [Algebra F ℂ] (s : Set ℂ) : IntermediateField F ℂ where
  carrier := (mat F).closure s
  mul_mem' ha hb := mem_iff.mpr ((mem_iff.mp ha).mul (mem_iff.mp hb))
  add_mem' ha hb := mem_iff.mpr ((mem_iff.mp ha).add (mem_iff.mp hb))
  inv_mem' _ ha := mem_iff.mpr (mem_iff.mp ha).inv
  algebraMap_mem' q := mem_iff.mpr
    (isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F s) q))

private lemma trdeg (s : Set ℂ) : Algebra.trdeg F (adjoin F s) = (mat F).cRk s := by
  have h : adjoin F s ≤ cl F s := adjoin_le_iff.mpr (fun _ => inside)
  rw [rank_field]
  exact le_antisymm (rank_le h) ((mat F).cRk_mono (subset_adjoin _ _))

public lemma trdeg_ai {x : I → ℂ} (h : AlgebraicIndependent F x) :
    Algebra.trdeg F (adjoin F (range x)) = #I :=
  (trdeg _).trans (rank_ai h)

public lemma ai_of_trdeg [Finite I] {x : I → ℂ}
    (h : Algebra.trdeg F (adjoin F (range x)) = #I) :
    AlgebraicIndependent F x := by
  obtain ⟨s,hs⟩ := (mat F).exists_isBasis' (range x)
  have ai : AlgebraicIndependent F (fun y : s => y.val) := hs.indep
  rw [trdeg, ← hs.cardinalMk_eq_cRk] at h
  obtain ⟨e⟩ := Cardinal.eq.mp h.symm
  choose f hf using fun i : I => hs.subset (e i).prop
  have ind : AlgebraicIndependent F (x ∘ f) := by
    rw [show x ∘ f = _ from funext hf]
    exact ai.comp _ e.injective
  have inj := ind.injective.of_comp
  exact (algebraicIndependent_equiv
    (Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩)).mp ind

/-- A tuple with algebraically independent powers is itself
algebraically independent. -/
public lemma ai_root [Finite I] {x : I → ℂ} (n : ℕ)
    (h : AlgebraicIndependent F (fun i => x i ^ n)) : AlgebraicIndependent F x := by
  apply ai_of_trdeg
  rw [trdeg]
  apply le_antisymm
  · exact ((mat F).cRk_le_cardinalMk _).trans mk_range_le
  · rw [← rank_ai h]
    apply rank_le
    rintro _ ⟨i,rfl⟩
    exact (cl F (range x)).pow_mem (inside ⟨i,rfl⟩) n

/-! ## Clearing denominators -/

open Submodule

private lemma clear {V : Type} [AddCommGroup V] [Module ℚ V] {s : Set V} {x : V}
    (h : x ∈ span ℚ s) : ∃ n : ℕ, 0 < n ∧ n • x ∈ span ℤ s := by
  induction h using span_induction with
  | mem x hx => exact ⟨1, by decide, by rw [one_smul]; exact subset_span hx⟩
  | zero => exact ⟨1, by decide, by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨m,hm,hx⟩ := ih
    obtain ⟨n,hn,hy⟩ := jh
    refine ⟨m*n,by positivity,?_⟩
    rw [smul_add]
    apply add_mem
    · rw [mul_comm,mul_smul]
      exact nsmul_mem hx n
    · rw [mul_smul]
      exact nsmul_mem hy m
  | smul q x _ ih =>
    obtain ⟨n,hn,hx⟩ := ih
    refine ⟨q.den*n, Nat.mul_pos q.den_pos hn, ?_⟩
    rw [mul_smul, smul_comm n, ← Nat.cast_smul_eq_nsmul ℚ q.den, ← mul_smul,
      q.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact smul_mem _ _ hx

private def rat : (J → ℤ) →ₗ[ℤ] (J → ℚ) where
  toFun a j := a j
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

private lemma clear_row {m : I → J → ℤ} {a : J → ℤ}
    (h : rat a ∈ span ℚ (range (rat ∘ m))) :
    ∃ n : ℕ, 0 < n ∧ n • a ∈ span ℤ (range m) := by
  obtain ⟨n, hn, e⟩ := clear h
  rw [range_comp, ← map_span, ← map_nsmul] at e
  obtain ⟨y,hy,he⟩ := mem_map.mp e
  exact ⟨n,hn, (show y = n • a from funext fun j => Int.cast_injective (congrFun he j)) ▸ hy⟩

/-! ## Monomials -/

variable [Fintype J] {z : J → ℂ}

private noncomputable def mon (nz : ∀ j, z j ≠ 0) : (J → ℤ) →+ Additive ℂ where
  toFun a := .ofMul (∏ j, z j ^ a j)
  map_zero' := by simp
  map_add' a b := by simp [zpow_add₀ (nz _), Finset.prod_mul_distrib]

private noncomputable def val (z : J → ℂ) (a : J → ℤ) : ℂ := ∏ j, z j ^ a j

private lemma val_z (a : J → ℤ) (q : ℤ) :
    val z (q • a) = val z a ^ q := by
  simp [val, zpow_mul', Finset.prod_zpow]

private lemma closure (nz : ∀ j, z j ≠ 0) {m : I → J → ℤ} {a : J → ℤ}
    (h : rat a ∈ span ℚ (range (rat ∘ m))) :
    val z a ∈ (mat F).closure (range (val z ∘ m)) := by
  obtain ⟨n, hn, e⟩ := clear_row h
  apply mem_iff.mpr
  apply IsAlgebraic.of_pow hn
  apply mem_iff.mp
  let L := cl F (range (val z ∘ m))
  rw [show (val z a) ^ n = val z (n • a) from congrArg Additive.toMul
    (map_nsmul (mon nz) n a).symm]
  generalize n • a = b at e ⊢
  change val z b ∈ L
  induction e using span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact inside ⟨i,rfl⟩
  | zero =>
    rw [show val z 0 = 1 from congrArg Additive.toMul (map_zero (mon nz))]
    exact L.one_mem
  | add x y _ _ h k =>
    rw [show val z (x+y) = _ from congrArg Additive.toMul (map_add (mon nz) x y)]
    exact L.mul_mem h k
  | smul q x _ h =>
    rw [val_z]
    exact L.pow_mem h _

open MvPolynomial

/-- Distinct exponent vectors: clear negative powers by common translation,
so ordinary polynomial independence says every coefficient is zero. -/
private lemma distinct (hz : AlgebraicIndependent F z)
    (d : I → J → ℤ) (hd : Function.Injective d) (s : Finset I) (c : I → F)
    (h : ∑ i ∈ s, algebraMap F ℂ (c i) * val z (d i) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  obtain ⟨a,ha⟩ := (s.finite_toSet.image d).bddBelow
  let e (i : I) : J →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => ((d i + -a) j).toNat)
  have he i (hi : i ∈ s) j : (e i j : ℤ) = (d i + -a) j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (ha (mem_image_of_mem d hi) j))
  have zero : ∑ i ∈ s, monomial (e i) (c i) = 0 := by
    apply algebraicIndependent_iff.mp hz
    rw [map_sum, ← zero_mul (val z (-a)), ← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), mul_assoc]
    simp_rw [← zpow_natCast, he i hi]
    exact congrArg (_ * ·) (congrArg Additive.toMul (map_add (mon hz.ne_zero) (d i) (-a)))
  intro i hi
  apply_fun (AddMonoidAlgebra.coeff · (e i)) at zero
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum,
    Finset.sum_eq_single_of_mem i hi, coeff_monomial, _root_.ite_eq_left rfl] at zero
  · exact zero
  intro k hk hn
  rw [coeff_monomial, _root_.ite_eq_right]
  intro eq
  apply hn
  exact hd (add_right_cancel
    (show d k + -a = d i + -a from funext fun j => by rw [← he k hk, eq, he i hi]))

private lemma independent (hz : AlgebraicIndependent F z) {m : I → J → ℤ}
    (hm : LinearIndependent ℚ (rat ∘ m)) :
    AlgebraicIndependent F (val z ∘ m) := by
  have := hm.finite
  let := Fintype.ofFinite I
  let d (k : I →₀ ℕ) := ∑ i, k i • m i
  have vec k : rat (d k) = ∑ i, (k i : ℚ) • (rat ∘ m) i := by
    simp only [d,map_sum,map_nsmul,Function.comp_apply,Nat.cast_smul_eq_nsmul]
  have inj : Function.Injective d := by
    intro k l e
    have := congrArg rat e
    rw [vec, vec] at this
    exact Finsupp.ext fun i => Nat.cast_injective (Fintype.linearIndependent_iffₛ.mp hm _ _ this i)
  have e k : val z (d k) = ∏ i, (val z ∘ m) i ^ k i := by
    have := congrArg Additive.toMul (map_sum (mon hz.ne_zero) (fun i => k i • m i) Finset.univ)
    rw [toMul_sum] at this
    simp_rw [map_nsmul] at this
    exact this
  refine algebraicIndependent_iff.mpr (fun p h => ?_)
  rw [aeval_def, eval₂_eq'] at h
  simp_rw [← e] at h
  ext k
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact by_contra fun ne => ne (distinct hz d inj _ _ h k (mem_support_iff.mpr ne))

private lemma rank (hz : AlgebraicIndependent F z) (m : I → J → ℤ) :
    (mat F).cRk (range (val z ∘ m)) = Module.rank ℚ (span ℚ (range (rat ∘ m))) := by
  obtain ⟨κ,a,_,hs,ha⟩ := exists_linearIndependent' ℚ (rat ∘ m)
  rw [← hs, rank_span ha, show #(range _) = #κ by
    simpa using mk_range_eq_of_injective ha.injective]
  rw [← rank_ai (independent hz (m := m ∘ a) ha)]
  apply le_antisymm
  · apply rank_le
    rintro _ ⟨i,rfl⟩
    apply closure hz.ne_zero
    rw [← Function.comp_assoc,hs]
    exact subset_span ⟨i,rfl⟩
  · exact (mat F).cRk_mono (range_comp_subset_range a (val z ∘ m))

/-- Trdeg rule for scaled monomials with integer exponent vectors. -/
public lemma trdeg_rule (h : AlgebraicIndependent F z)
    {x : I → ℂ} {v : I → J → ℚ} (m : I → J → ℤ) (hm : ∀ i j, v i j = m i j)
    (hx : ∀ i, Scaled F (x i) (∏ j, z j ^ m i j)) :
    Algebra.trdeg F (adjoin F (range x)) = Module.rank ℚ (span ℚ (range v)) := by
  rw [show v = rat ∘ m from funext fun i => funext (hm i), trdeg, ← rank h]
  refine le_antisymm (rank_le ?_) (rank_le ?_)
  · rintro _ ⟨i,rfl⟩
    exact (hx i).mem (cl F (range (val z ∘ m))) (inside ⟨i,rfl⟩)
  · rintro _ ⟨i,rfl⟩
    exact (hx i).symm.mem (cl F (range x)) (inside ⟨i,rfl⟩)

public lemma rank_rule (h : AlgebraicIndependent Qbar z)
    {x : I → ℂ} {v : I → J → ℚ} (m : I → J → ℤ) (hm : ∀ i j, v i j = m i j)
    (hx : ∀ i, Scaled Qbar (x i) (∏ j, z j ^ m i j)) :
    RankRule x v :=
  trdeg_rule h m hm hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Monomial
