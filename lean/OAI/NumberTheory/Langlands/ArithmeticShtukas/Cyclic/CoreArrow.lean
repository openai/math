module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Envelope
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Orbit
import Mathlib.LinearAlgebra.Lagrange

/-!
# Core contains spike arrows

Key small linear-algebra step in generation for orbit evaluation.
After concentrating the semisimple tuple on one arrow per cycle, with
diagonal matrices, we recover complex conjugates by interpolation
in the monodromy.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open LatticeModifications Step
open scoped Matrix ComplexConjugate

variable {n : ℕ} {E : Type} {F : Family n E} [NeZero n]

private abbrev wt (n : ℕ) [NeZero n] (σ : E) := [thin n σ true]

private def placeMat (σ τ : E) (M : Sq n ℂ) : Mat (wt n σ) (wt n τ) ℂ :=
  M.submatrix (thinIdx τ true).symm (thinIdx σ true).symm

private def hom (F : Family n E) (σ τ : E) : Submodule ℂ (Sq n ℂ) where
  carrier := {M | placeMat σ τ M ∈ F _ _}
  zero_mem' := (F _ _).zero_mem
  add_mem' := (F _ _).add_mem
  smul_mem' c _ := (F _ _).smul_mem c

private lemma place_arrow (θ : Equiv.Perm E) (x : D n E ℂ) (σ) :
    placeMat σ (θ σ) (x σ).val = arrow θ (wt n σ) x := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨i,rfl⟩ := (Idxs.rename θ (wt n σ)).surjective i
  obtain ⟨i,rfl⟩ := (thinIdx σ true).surjective i
  obtain ⟨j,rfl⟩ := (thinIdx σ true).surjective j
  rw [arrow_apply,rho_thin]

  have e : Idxs.rename θ (wt n σ) (thinIdx σ true i) = thinIdx (θ σ) true i :=
    Idxs.coords_injective (by erw [Idxs.coords_rename])
  rw [e,placeMat,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

variable (h : Envelopes F) {σ τ υ : E}
include h

private lemma hom_one : 1 ∈ hom F σ σ := by
  change placeMat σ σ 1 ∈ F _ _
  rw [placeMat,Matrix.submatrix_one _ (Equiv.injective _)]
  exact h.includes intertwines_one

private lemma hom_mul {m l} (hm : m ∈ hom F τ υ) (hl : l ∈ hom F σ τ) :
    m * l ∈ hom F σ υ := by
  change placeMat σ υ (m * l) ∈ F _ _
  rw [placeMat,← Matrix.submatrix_mul_equiv (e₂ := (thinIdx (n := n) τ true).symm)]
  exact h.mul hm hl

open Polynomial in
private lemma hom_interp {d : Fin n → ℂ} (m : Matrix.diagonal d ∈ hom F σ σ) (f : ℂ → ℂ) :
    Matrix.diagonal (f ∘ d) ∈ hom F σ σ := by
  obtain ⟨p,hp⟩ := (exists_eval_eq_iff d (f ∘ d)).mpr (fun _ _ => congrArg f)
  rw [← funext hp]
  clear hp
  induction p using Polynomial.induction_on with
  | C a =>
      rw [show (fun i => (C a).eval (d i)) = a • fun _ => 1 from funext fun i => by simp,
          Matrix.diagonal_smul,Matrix.diagonal_one]
      exact (hom ..).smul_mem _ (hom_one h)
  | add p q hp hq =>
      have := (hom ..).add_mem hp hq
      rw [Matrix.diagonal_add] at this
      simpa only [eval_add] using this
  | monomial k a ih =>
      have := hom_mul h ih m
      rw [Matrix.diagonal_mul_diagonal] at this
      simpa only [pow_succ,← mul_assoc,eval_mul,eval_X] using this

private lemma hom_travel {θ : Equiv.Perm E} (x : D n E ℂ)
    (hx : ∀ i, (x i).val ∈ hom F i (θ i)) (k : ℕ) :
    (travel θ x k σ).val ∈ hom F σ ((θ ^ k) σ) := by
  induction k with
  | zero =>
      rw [Nat.cast_zero,travel_zero,pow_zero,Units.val_one]
      exact hom_one h
  | succ k ih =>
      rw [Nat.cast_succ,add_comm (k : ℤ),travel_step,Units.val_mul,zpow_natCast,pow_succ']
      exact hom_mul h (hx _) ih

private lemma hom_id_paths [Finite E] {θ : Equiv.Perm E}
    (hx : ∀ i, 1 ∈ hom F i (θ i)) (hst : θ.SameCycle σ τ) :
    1 ∈ hom F σ τ := by
  obtain ⟨k,-,rfl⟩ := exists_index θ hst
  clear hst
  induction k with
  | zero =>
      rw [pow_zero]
      exact hom_one h
  | succ k ih =>
      rw [pow_succ']
      have := hom_mul h (hx _) ih
      rwa [one_mul] at this

omit h in
private lemma hom_trans_criterion {m : Sq n ℂ}
    (a : m ∈ hom F σ τ) (b : m.map conj ∈ hom F σ τ)
    (c : mᵀ ∈ hom F τ σ) (d : mᵀ.map conj ∈ hom F τ σ) :
    m ∈ hom (coreMaps F) σ τ :=
  ⟨⟨a,b⟩,c,d⟩

private lemma hom_core_diag {d : Fin n → ℂ} (diag : Matrix.diagonal d ∈ hom F σ σ)
    (a : 1 ∈ hom F σ τ) (b : 1 ∈ hom F τ σ) :
    Matrix.diagonal d ∈ hom (coreMaps F) σ τ := by
  have bar : (Matrix.diagonal d).map conj ∈ hom F σ σ := by
    rw [Matrix.diagonal_map (by simp)]
    exact hom_interp h diag conj
  apply hom_trans_criterion
  · simpa using hom_mul h a diag
  · simpa using hom_mul h a bar
  · rw [Matrix.diagonal_transpose]; simpa using hom_mul h diag b
  · rw [Matrix.diagonal_transpose]; simpa using hom_mul h bar b

private lemma hom_slide {m : InvMat n ℂ} (a : m.val ∈ hom F σ τ)
    (b : m.val ∈ hom F σ σ) (d) (e : m.val = Matrix.diagonal d) :
    1 ∈ hom F σ τ := by
  have nz (i) : d i ≠ 0 := by
    intro z
    have := Matrix.ext_iff.mpr m.val_inv i i
    rw [e, Matrix.diagonal_mul,z,zero_mul,Matrix.one_apply_eq] at this
    exact zero_ne_one this
  rw [e] at a b
  have := hom_mul h a (hom_interp h b (·⁻¹))
  simp only [Matrix.diagonal_mul_diagonal,Function.comp_apply,mul_inv_cancel₀ (nz _),
    Matrix.diagonal_one] at this
  exact this

variable {θ : Equiv.Perm E}

public lemma core_arrow [Finite E] (c : D n E ℂ)
    (hc : ∀ i, ∃ d, (c i).val = Matrix.diagonal d)
    (ha : ∀ i, arrow θ [thin n i true] (spikes θ c) ∈ F _ _)
    (i) : arrow θ [thin n i true] (spikes θ c) ∈ coreMaps F _ _ := by
  classical
  have edge (j) : (spikes θ c j).val ∈ hom F j (θ j) := by
    change placeMat j (θ j) _ ∈ F _ _
    rw [place_arrow]; exact ha j
  have info (j) : (spikes θ c j).val ∈ hom F j j ∧
      ∃ d, (spikes θ c j).val = Matrix.diagonal d := by
    rw [spikes_def]
    split
    · next e =>
        have m := hom_travel (σ := j) h _ edge (Function.minimalPeriod θ j)
        rw [pow_period, ← around, around_spikes, ← e] at m
        exact ⟨m,hc _⟩
    · exact ⟨hom_one h,_, Matrix.diagonal_one.symm⟩
  have out (j) : 1 ∈ hom F j (θ j) :=
    hom_slide h (edge j) (info j).1 _ (info j).2.choose_spec
  have back := hom_id_paths h out (show θ.SameCycle (θ i) i from by
    simp [Equiv.Perm.SameCycle.rfl])
  rw [← place_arrow]
  change _ ∈ hom (coreMaps F) i (θ i)
  obtain ⟨p,d,e⟩ := info i
  rw [e] at p ⊢
  exact hom_core_diag h p (out i) back

omit h
variable {R : Type} [CommRing R]

public lemma twisted_fixed_of_commutes (x g : D n E R)
    (hf : ∀ i, rho (relabel θ [thin n i true]) g * arrow θ [thin n i true] x =
      arrow θ [thin n i true] x * rho [thin n i true] g) :
    twist θ g x = x := by
  funext i
  have e := (arrow_twist θ [thin n i true] g x).trans (hf i)
  apply Units.ext
  have k := congrArg (fun f : Mat [thin n i true] (relabel θ [thin n i true]) R =>
    f * rho [thin n i true] g⁻¹) e
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← rho_mul,mul_inv_cancel,rho_one,
    Matrix.mul_one,Matrix.mul_one] at k
  refine Matrix.ext fun a b => ?_
  have := Matrix.ext_iff.mpr k
    (Idxs.rename θ _ (thinIdx i true a)) (thinIdx i true b)
  rw [arrow_apply,arrow_apply,rho_thin,rho_thin] at this
  exact this

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
