module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.BoundedEquations
public import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Universal families of bounded equations

Polynomial preliminaries for the family argument (§3).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Tile
open MvPolynomial

variable {ι κ : Type} {d : ℕ}

/-- Purely for convenience, the type of exponents indexing monomials
of bounded total degree. -/
structure Exponent (ι : Type) (d : ℕ) where
  exp : ι →₀ ℕ
  le : exp.degree ≤ d

instance : DecidableEq (Exponent ι d) := Classical.typeDecidableEq _

instance [Finite ι] : Fintype (Exponent ι d) :=
  @Fintype.ofEquiv _ {f : ι →₀ ℕ // f.degree ≤ d}
    (Finsupp.finite_of_degree_le d).fintype
    ⟨fun a => ⟨a.val, a.property⟩, fun a => ⟨a.exp, a.le⟩, fun _ => rfl, fun _ => rfl⟩

private theorem exp_injective : Function.Injective (Exponent.exp (ι := ι) (d := d)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

theorem exponent_card_le (ι : Type) [Fintype ι] (d : ℕ) :
    Fintype.card (Exponent ι d) ≤ (d+1)^Fintype.card ι := by
  classical
  let c (e : Exponent ι d) (i : ι) : Fin (d+1) :=
    ⟨e.exp i, Nat.lt_succ_of_le ((Finsupp.le_degree i _).trans e.le)⟩
  simpa using Fintype.card_le_of_injective c (fun e e' h =>
    exp_injective (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))

/-- Crude counting bound for cheap equations. -/
theorem exists_cheap_list (ι : Type) [Fintype ι] (n : ℕ) :
    ∃ L : Finset (MvPolynomial ι ℤ), L.card ≤ (2*n+1)^((n+1)^Fintype.card ι) ∧
      ∀ p, p ∈ L ↔ Cheap n p := by
  classical
  let S := {p : MvPolynomial ι ℤ // Cheap n p}
  let c (p : S) (e : Exponent ι n) : Fin (2*n+1) :=
    ⟨(p.val.coeff e.exp + ↑n).toNat, by
      have := p.property.2 e.exp; omega⟩
  have hc : Function.Injective c := by
    intro p q h
    apply Subtype.ext
    apply MvPolynomial.ext
    intro m
    rcases le_or_gt m.degree n with hm|hm
    · have h' := congrArg Fin.val (congrFun h ⟨m,hm⟩)
      simp only [c] at h'
      have := p.property.2 m
      have := q.property.2 m
      omega
    · exact (coeff_eq_zero_of_totalDegree_lt (p.property.1.trans_lt hm)).trans
        (coeff_eq_zero_of_totalDegree_lt (q.property.1.trans_lt hm)).symm
  let := Fintype.ofInjective c hc
  refine ⟨Finset.univ.image (fun p : S => p.val), ?_, by simp [S]⟩
  apply Finset.card_image_le.trans
  rw [Finset.card_univ]
  apply (Fintype.card_le_of_injective c hc).trans
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) (exponent_card_le ..)

abbrev Param (ι : Type) (d : ℕ) := Exponent ι d × Exponent ι d

section

variable [Finite ι]

/-- Family of common zero loci. -/
def universal (b : Param ι d → ℂ) : Set (ι → ℂ) :=
  {x | ∀ e, ∑ f, b (e,f) * f.exp.prod (fun i n => x i ^ n) = 0}

private theorem eval_eq (x : ι → ℂ) (p : MvPolynomial ι ℂ) (hp : p.totalDegree ≤ d) :
    aeval x p = ∑ e : Exponent ι d, p.coeff e.exp * e.exp.prod (fun i n => x i ^ n) := by
  classical
  have h : ∑ e : Exponent ι d, monomial e.exp (p.coeff e.exp) = p := by
    ext m
    rw [coeff_sum]
    rcases le_or_gt m.degree d with hm|hm
    · rw [Finset.sum_eq_single (⟨m,hm⟩ : Exponent ι d)]
      · simp
      · intro e _ h
        rw [coeff_monomial, ite_eq_right (fun he => h (exp_injective he))]
      · simp
    · rw [Finset.sum_eq_zero]
      · exact (coeff_eq_zero_of_totalDegree_lt (hp.trans_lt hm)).symm
      · intro e _
        have he : e.exp ≠ m := by rintro rfl; exact e.le.not_gt hm
        rw [coeff_monomial, ite_eq_right he]
  conv => lhs; rw [← h, map_sum]
  simp [aeval_monomial]

/-- Bounded degree zero loci are fibers. -/
theorem universal_covers (P : Set (MvPolynomial ι ℂ))
    (hp : ∀ p ∈ P, p.totalDegree ≤ d) :
    ∃ b : Param ι d → ℂ, universal b = {x | ∀ p ∈ P, aeval x p = 0} := by
  let W : Submodule ℂ (Exponent ι d → ℂ) :=
    { carrier := {v | ∀ p ∈ P, ∑ e, p.coeff e.exp * v e = 0}
      add_mem' := fun {a b} ha hb p h => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha p h, hb p h, add_zero]
      zero_mem' := fun p _ => by simp
      smul_mem' := fun c v hv p h => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,
          hv p h, mul_zero] }
  obtain ⟨V,hV⟩ := W.exists_isCompl
  let f := V.projection W hV.symm
  refine ⟨fun (i,j) => LinearMap.toMatrix' f i j, ?_⟩
  ext x
  let v (e : Exponent ι d) := e.exp.prod (fun i n => x i ^ n)
  change (∀ i, ((LinearMap.toMatrix' f).mulVec v) i = (0 : Exponent ι d → ℂ) i) ↔ _
  rw [← funext_iff, LinearMap.toMatrix'_mulVec, ← LinearMap.mem_ker]
  rw [show LinearMap.ker f = W from Submodule.ker_projection _]
  change (∀ p ∈ P, ∑ e, p.coeff e.exp * v e = 0) ↔ ∀ p ∈ P, aeval x p = 0
  exact forall₂_congr (fun p h => by rw [eval_eq x p (hp p h)])

/-- Family equations have bounded cost over the integers, also after
substituting coordinates of a bigger space. -/
theorem universal_cheap (varX : ι → κ) (varB : Param ι d → κ)
    {N : ℕ} (hd : d+1 ≤ N) (hN : Fintype.card (Exponent ι d) ≤ N) :
    ∃ P : Set (MvPolynomial κ ℤ), (∀ p ∈ P, Cheap N p) ∧
      zeros P = {z | z ∘ varX ∈ universal (z ∘ varB)} := by
  classical
  let p (e : Exponent ι d) : MvPolynomial κ ℤ :=
    ∑ f : Exponent ι d, X (varB (e,f)) * rename varX (monomial f.exp 1)
  refine ⟨Set.range p, ?_, ?_⟩
  · rintro _ ⟨e,rfl⟩
    constructor
    · refine totalDegree_finsetSum_le fun f _ => (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      apply le_trans _ hd
      rw [Nat.add_comm d]
      exact Nat.add_le_add_left ((totalDegree_rename_le _ _).trans
        ((totalDegree_monomial_le ..).trans f.le)) _
    · intro m
      unfold p
      rw [coeff_sum]
      apply (Int.natAbs_sum_le ..).trans
      refine (Finset.sum_le_sum (g := fun _ => 1) ?_).trans (by simpa using hN)
      intro f _
      rw [X, rename_monomial, monomial_mul_monomial, coeff_monomial]
      split <;> simp
  · ext z
    simp [p, zeros, aeval_rename, aeval_monomial, universal]

end

end OAI.AlgebraicGeometry.ZilberPink.Tile
