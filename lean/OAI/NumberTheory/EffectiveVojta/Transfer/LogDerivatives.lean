module

public import OAI.NumberTheory.Transcendence.Fields.Kaehler
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic
import all OAI.NumberTheory.Vojta.Geometry.Boundary.AuxiliaryCoordinates
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import Mathlib.Analysis.Real.Cardinality
import all OAI.NumberTheory.Vojta.Geometry.Boundary.IntegralBound

-- jac_expand, exists_indep_in

 -- det_diffMatrix_ne

/-!
# Algebraic lemmas on logarithmic derivatives

We use dlog Jacobians built from derivations over the small field (rather than over
ℚ as in the previous theorem). This file adapts a few lemmas and handles the base
change needed to transport the dlog determinant. We also prove
two algebraic lemmas towards making independent auxiliary perturbations: selecting with
derivations killing the given data, and proving independence by varying a rescaled log
of an absolute value.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open OAI.NumberTheory.Vojta.Geometry (dlog)

variable {k F I : Type} [Field k] [Field F] [Algebra k F]

def ld (D : Derivation k F F) (x : F) : F := D x / x

section
variable [Fintype I] [DecidableEq I]

def jac (D : I → Derivation k F F) (y : I → F) : F :=
  Matrix.det (Matrix.of fun i j => ld (D i) (y j))

variable [CharZero F] [CharZero k] {D : I → Derivation k F F} {y : I → F}

lemma ld_mul (d : Derivation k F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ld d (a * b) = ld d a + ld d b :=
  OAI.NumberTheory.Vojta.Geometry.Boundary.ld_mul (d.restrictScalars ℚ) ha hb

lemma ne_of_jac (h : jac D y ≠ 0) (i : I) : y i ≠ 0 :=
  OAI.NumberTheory.Vojta.Geometry.Boundary.ne_zero_of_jac (D := fun i => (D i).restrictScalars ℚ) h i

lemma det_diff_ne (h : jac D y ≠ 0) :
    (Matrix.of fun i j => D i (y j)).det ≠ 0 :=
  OAI.NumberTheory.Vojta.Geometry.Boundary.det_diffMatrix_ne (D := fun i => (D i).restrictScalars ℚ) h

lemma independent (h : jac D y ≠ 0) : AlgebraicIndependent k y := by
  rw [OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential]
  let L := LinearMap.pi fun i => (D i).liftKaehlerDifferential
  apply LinearIndependent.of_comp L
  let A := Matrix.of fun i j => D i (y j)
  have he : L ∘ ((KaehlerDifferential.D k F) ∘ y) = A.col :=
    funext fun _ => funext fun i => (D i).liftKaehlerDifferential_comp_D _
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero (det_diff_ne h)

lemma jac_expand {J : Type} [Fintype J] [DecidableEq J]
    (D : I → Derivation k F F) {E : J → Derivation k F F}
    {z : J → F} (hy : ∀ i, y i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hzero : ∀ j i, ld (E j) (y i) = 0)
    (hid : ∀ j l, ld (E j) (z l) = if j = l then 1 else 0)
    (key : I → J) (n : I → ℤ) :
    jac (Sum.elim D E)
        (Sum.elim (fun i => y i * z (key i) ^ n i) z) = jac D y := by
  let D' := fun i => (D i).restrictScalars ℚ
  let E' := fun j => (E j).restrictScalars ℚ
  have hDE : Sum.elim D' E' = (fun i => (Sum.elim D E i).restrictScalars ℚ) := by
    funext i; cases i <;> rfl
  have he := OAI.NumberTheory.Vojta.Geometry.Boundary.jac_expand D' (E := E') hy hz hzero hid key n
  rw [hDE] at he
  exact he

end

open IntermediateField

section Transport
variable {E : Type} [Field E] [Algebra k E]
-- Here F need not have k-algebra structure
omit [Algebra k F]

lemma det_ne [Fintype I] [DecidableEq I] [CharZero k]
    (b : Module.Basis I E Ω[E⁄k]) {x : I → E} (hx : AlgebraicIndependent k x) :
    b.det (fun i => dlog k (x i)) ≠ 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have h : LinearIndependent E (fun i => dlog k (x i)) :=
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hx).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (hx.ne_zero i)))
  rw [b.det_apply, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact h.map' b.equivFun.toLinearMap b.equivFun.ker

variable (φ : E →+* F) (K : Subfield F)
  (hk : ∀ a : k, φ (algebraMap k E a) ∈ K)
  {x : I → E} (hg : adjoin k (Set.range x) = ⊤)
include hk hg

lemma generated (z : E) : φ z ∈ adjoin K (Set.range fun i => φ (x i)) := by
  have hm : z ∈ adjoin k (Set.range x) := by rw [hg]; trivial
  induction hm using adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact subset_adjoin _ _ ⟨_, rfl⟩
  | algebraMap a =>
    exact (adjoin K (Set.range fun i => φ (x i))).algebraMap_mem ⟨_, hk a⟩
  | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | inv _ _ h => rw [map_inv₀]; exact inv_mem h
  | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

private lemma lift [CharZero F] (hi : AlgebraicIndependent K (φ ∘ x))
    (d : Derivation k E E) :
    ∃ D : Derivation K F F, ∀ z : E, D (φ z) = φ (d z) := by
  obtain ⟨D, hD⟩ := OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun i => φ (d (x i)))
  refine ⟨D, fun z => ?_⟩
  have hm : z ∈ adjoin k (Set.range x) := by rw [hg]; trivial
  induction hm using adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact hD i
  | algebraMap a =>
    rw [d.map_algebraMap, map_zero]
    exact D.map_algebraMap ⟨_, hk a⟩
  | add _ _ _ _ h1 h2 => simp only [map_add, h1, h2]
  | inv _ _ h => simp only [map_inv₀, Derivation.leibniz_inv, smul_eq_mul, map_mul, map_neg,
      map_pow, h]
  | mul _ _ _ _ h1 h2 => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h1, h2]

lemma det_directions [Fintype I] [DecidableEq I] [CharZero F]
    (hi : AlgebraicIndependent K (φ ∘ x)) (b : Module.Basis I E Ω[E⁄k]) :
    ∃ D : I → Derivation K F F, ∀ y : I → E,
      φ (b.det (fun i => dlog k (y i))) = jac D (fun i => φ (y i)) := by
  let d i := (b.coord i).compDer (KaehlerDifferential.D k E)
  choose D hd using fun i => lift φ K hk hg hi (d i)
  refine ⟨D, fun y => ?_⟩
  rw [b.det_apply, φ.map_det, jac]
  congr 1
  ext i j
  change φ (b.coord i (dlog k (y j))) = D i (φ (y j)) / φ (y j)
  have he : D i (φ (y j)) = φ (b.coord i (KaehlerDifferential.D k E (y j))) :=
    hd i (y j)
  rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, he, div_eq_inv_mul]

end Transport

/-- From an infinite algebraically independent family, select many members
with differentiations killing an arbitrary finite set. -/
theorem select [CharZero F] (J : Type) [Countable J] [DecidableEq J]
    {u : ℕ → F} (hi : AlgebraicIndependent k u) {s : Set F} (hs : s.Finite) :
    ∃ (f : J → ℕ) (E : J → Derivation k F F),
      (∀ j, ∀ z ∈ s, ld (E j) z = 0) ∧
      (∀ j l, ld (E j) (u (f l)) = if j = l then 1 else 0) := by
  obtain ⟨d, hd⟩ := OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun i => Finsupp.single i (u i))
  let S : Set ℕ := ⋃ z ∈ s, (d z).support
  have hS : S.Finite := hs.biUnion fun z _ => Finset.finite_toSet _
  obtain ⟨e, he⟩ := Countable.exists_injective_nat J
  let g := Set.Infinite.natEmbedding Sᶜ hS.infinite_compl
  let f : J → ℕ := fun j => g (e j)
  have hf : Function.Injective f := Subtype.val_injective.comp (g.injective.comp he)
  refine ⟨f, fun j => (Finsupp.lapply (f j)).compDer d, ?_, ?_⟩
  · intro j z hz
    have hz' : f j ∉ (d z).support := fun h => (g (e j)).property (Set.mem_biUnion hz h)
    change d z (f j) / z = 0
    rw [Finsupp.notMem_support_iff.mp hz', zero_div]
  · intro j l
    change d (u (f l)) (f j) / u (f l) = _
    simp only [hd, Finsupp.single_apply, hf.eq_iff, @eq_comm _ l j]
    split
    · exact div_self (hi.ne_zero _)
    · exact zero_div _

section

open MvPolynomial

/-- To get infinitely many independent elements in a class of candidates:
there is an additive slope on products in the relevant subfield, determined
by an ultrametric absolute value, zero on the base field. And achievable
slopes contain a nontrivial interval. -/
theorem exists_independent_of_slopes {R : Type} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R]
    (v : AbsoluteValue F R) (hv : IsNonarchimedean v)
    (P : Subfield F) (hk : ∀ a : k, algebraMap k F a ∈ P)
    (σ : F → ℝ)
    (he : ∀ x y, v x = v y → σ x = σ y)
    (h0 : ∀ a : k, σ (algebraMap k F a) = 0)
    (hm : ∀ x ∈ P, ∀ y ∈ P, x ≠ 0 → y ≠ 0 → σ (x * y) = σ x + σ y)
    (good : F → Prop)
    {a b : ℝ} (hab : a < b)
    (hu : ∀ r ∈ Set.Ioo a b, ∃ x ∈ P, x ≠ 0 ∧ good x ∧ σ x = r) :
    ∃ u : ℕ → F, (∀ i, good (u i)) ∧ AlgebraicIndependent k u := by
  have hunc : ¬ (Set.Ioo a b).Countable := by
    rwa [Cardinal.Real.Ioo_countable_iff, not_le]
  obtain ⟨s, hs, hi⟩ := OAI.NumberTheory.Vojta.Geometry.Boundary.exists_indep_in ℚ ℕ hunc
  have hli : LinearIndependent ℕ s := hi.linearIndependent.restrict_scalars' ℕ
  choose u huP hu0 hgood hσ using fun i => hu (s i) (hs i)
  refine ⟨u, hgood, algebraicIndependent_iff.mpr ?_⟩
  have term (m : ℕ →₀ ℕ) (c : k) (hc : c ≠ 0) :
      aeval u (monomial m c) ∈ P ∧ aeval u (monomial m c) ≠ 0 ∧
      σ (aeval u (monomial m c)) = Finsupp.linearCombination ℕ s m := by
    induction m using Finsupp.induction_single_one with
    | zero =>
      rw [show monomial 0 c = (C c : MvPolynomial ℕ k) from rfl, aeval_C, map_zero]
      exact ⟨hk _, (map_ne_zero _).mpr hc, h0 _⟩
    | step m i ih =>
      rw [monomial_add_single, pow_one, map_mul, aeval_X, map_add,
        Finsupp.linearCombination_single, one_smul]
      refine ⟨P.mul_mem ih.1 (huP i), mul_ne_zero ih.2.1 (hu0 i), ?_⟩
      rw [hm _ ih.1 _ (huP i) ih.2.1 (hu0 i), ih.2.2, hσ]
  intro p hp
  by_contra hp0
  rw [p.as_sum, map_sum] at hp
  let t m := aeval u (monomial m (p.coeff m))
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun m => v (t m))
    (by simpa [Finset.nonempty_iff_ne_empty] using hp0)
  have ht (l) (hl : l ∈ p.support) := term l _ (mem_support_iff.mp hl)
  have hlt (l) (hl : l ∈ p.support) (hne : l ≠ m) : v (t l) < v (t m) := by
    apply lt_of_le_of_ne (hmax l hl)
    intro h
    apply hne
    apply hli
    rw [← (ht l hl).2.2, ← (ht m hm).2.2]
    exact he _ _ h
  have hv' := hv.apply_sum_eq_of_lt t (fun z => v.map_neg z) hm hlt
  rw [show ∑ l ∈ p.support, t l = 0 from hp, map_zero] at hv'
  exact (v.pos (ht m hm).2.1).ne hv'

end

lemma exists_denominator {J : Type} [Fintype J] (R : Subring F) (y : J → F)
    (hy : ∀ j, y j ∈ Subfield.closure (R : Set F)) (hy0 : ∀ j, y j ≠ 0) :
    ∃ z ∈ R, z ≠ 0 ∧ ∀ j, z * y j ∈ R := by
  classical
  have q (j) : ∃ a ∈ R, ∃ b ∈ R, a / b = y j := by
    simpa using Subfield.mem_closure_iff.mp (hy j)
  choose a ha b hb e using q
  have hn j : b j ≠ 0 := by
    intro h; apply hy0 j
    rw [← e, h, div_zero]
  refine ⟨∏ j, b j, prod_mem (fun j _ => hb j),
    Finset.prod_ne_zero_iff.mpr (fun j _ => hn j), fun j => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc, ← e,
    mul_div_cancel₀ _ (hn j)]
  exact mul_mem (prod_mem (fun j' _ => hb j')) (ha j)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
