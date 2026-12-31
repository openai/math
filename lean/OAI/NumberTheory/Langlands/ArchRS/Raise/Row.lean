module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Raising equal-rank Rankin integrals: row recurrence

Pure algebra. We want to multiply W(v)(g) := ℓ(ρ(g)v) by the determinant, where ℓ
is a Whittaker functional and v a K-finite vector (v ∈ P). Here matrix coordinates
M(g) are at any embedding.

We use operators Rᵢⱼ, the σ-component of Lie action of Eⱼᵢ (with normalization
using the Whittaker character), satisfying a simple covariance against group
action. And a differentiation rule: a continuous functional that gives a W along
a single root group already satisfies the infinitesimal Whittaker law along that root.

`raise` then says a subspace containing the W and stable by multiplying by last-row
coordinates also contains det · W (some extra generality for iteration).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchRS.Raise
open Matrix

private lemma expand {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (r : Fin n) (c : Fin n → ℂ) :
    A.det * c r = ∑ j, (A.updateRow r (Pi.single j 1)).det * ∑ i, A i j * c i := by
  have h : A.adjugateᵀ *ᵥ (Aᵀ *ᵥ c) = A.det • c := by
    rw [mulVec_mulVec, ← transpose_mul, mul_adjugate,
      transpose_smul, transpose_one, smul_mulVec, one_mulVec]
  simpa only [mulVec, dotProduct, transpose_apply, adjugate_apply] using! congrFun h.symm r

/-! ## Recurrence -/

variable {G V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {n : ℕ}

local notation "ι" => Fin (n + 1)
local notation "d" => Fin.last n

variable (M : G → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (P : Submodule ℂ V)
variable (ρ : G → V →L[ℂ] V) (ℓ : V →L[ℂ] ℂ)

/-- For continuous functionals Fᵢ, the functions with row-mixture coefficients F
can be written as combinations of W times last-row entries. -/
private def Row (F : ι → V →L[ℂ] ℂ) : Prop :=
  ∀ j v, ∃ w : ι → V, (v ∈ P → ∀ k, w k ∈ P) ∧
    ∀ g, ∑ i, M g i j * F i (ρ g v) = ∑ k, M g d k * ℓ (ρ g (w k))

variable (R : Fin (n + 1) → Fin (n + 1) → V →L[ℂ] V)
variable (pres : ∀ i j v, v ∈ P → R i j v ∈ P)
variable (cov : ∀ g v i j, ∑ p, M g p j • R i p (ρ g v) =
  ∑ t, M g i t • ρ g (R t j v))
variable (diff : ∀ i j : Fin (n + 1), j < i → ∀ (F : V →L[ℂ] ℂ) (v w : V),
  (∀ g (x : ℂ), M g = 1 + single j i x → F (ρ g v) = ℓ (ρ g w)) →
    F (R i j v) = if j.val + 1 = i.val then F v else 0)

-- F ↦ F·R preserves Row, by covariance.
include pres cov in
private lemma row_step (F : ι → V →L[ℂ] ℂ) (h : Row M P ρ ℓ F) :
    Row M P ρ ℓ (fun p ↦ ∑ i, (F i).comp (R i p)) := by
  intro j v
  choose w hw e using fun t ↦ h t (R t j v)
  refine ⟨fun k ↦ ∑ t, w t k, fun hv k ↦ P.sum_mem (fun t _ ↦ hw t (pres _ _ _ hv) k), ?_⟩
  intro g
  have hcov (i) :
      ∑ p, M g p j * F i (R i p (ρ g v)) = ∑ t, M g i t * F i (ρ g (R t j v)) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (F i) (cov g v i j)
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hcov]
  rw [Finset.sum_comm]
  simp_rw [e]
  rw [Finset.sum_comm]

-- Also moves the leading position of F by one, preserving the leading entry.
include diff in
private lemma step_apply (F : ι → V →L[ℂ] ℂ) (h : Row M P ρ ℓ F)
    (r : ι) (hf : ∀ i, i < r → F i = 0) (p : ι) (hp : p < r) :
    ∑ i, (F i).comp (R i p) = if p.val + 1 = r.val then F r else 0 := by
  have aux (i) (hi : r ≤ i) :
      (F i).comp (R i p) = if p.val + 1 = i.val then F i else 0 := by
    ext v
    obtain ⟨w, _, e⟩ := h i v
    have test (g) (x : ℂ) (hg : M g = 1 + single p i x) :
        F i (ρ g v) = ℓ (ρ g (w d)) := by
      -- row-mixture evaluated at this root element
      have ne : p ≠ d := (hp.trans_le (Fin.le_last r)).ne
      specialize e g
      rw [hg] at e
      simpa [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply,
        single_apply, ite_mul, hf p hp, ne] using e
    rw [ContinuousLinearMap.comp_apply, diff _ _ (hp.trans_le hi) _ v _ test]
    split <;> rfl
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
  · exact aux r le_rfl
  · intro i _ ne
    rcases lt_or_gt_of_ne ne with hi | hi
    · rw [hf i hi]
      rfl
    · rw [aux i hi.le, ite_eq_right (by omega)]

include pres cov diff

private lemma row (r : ι) :
    ∃ F, Row M P ρ ℓ F ∧ (∀ i, i < r → F i = 0) ∧ F r = ℓ := by
  induction r using Fin.reverseInduction with
  | last =>
    refine ⟨fun i ↦ if i = d then ℓ else 0, ?_, fun i hi ↦ ite_eq_right hi.ne, ite_eq_left rfl⟩
    intro j v
    refine ⟨fun k ↦ if k = j then v else 0, fun hv k ↦ ?_, fun g ↦ ?_⟩
    · dsimp only
      split
      · exact hv
      · exact P.zero_mem
    · simp [apply_ite, ite_apply]
  | cast r ih =>
    have step : r.castSucc.val + 1 = r.succ.val := rfl
    obtain ⟨F, h, hf, hr⟩ := ih
    refine ⟨_, row_step _ _ _ _ _ pres cov F h, ?_, ?_⟩
    · intro i hi
      rw [step_apply _ _ _ _ _ diff F h _ hf _ (hi.trans Fin.castSucc_lt_succ),
        ite_eq_right (by omega)]
    · rw [step_apply _ _ _ _ _ diff F h _ hf _ Fin.castSucc_lt_succ, ite_eq_left step, hr]

/-! ## Determinant step

For each row r, we know how to get that row times our Whittaker function from
the last row and other such functions — modulo errors involving lower rows. Expand
the determinant downwards, so each time we do this, these lower rows are already
in the determinant.
-/

/-- A subspace containing the W and stable by last-row coordinates
contains det times W. The common factor `a` is there for iteration. -/
public lemma raise (u : Submodule ℂ (G → ℂ)) (a : G → ℂ)
    (hz : ∀ k (f : G → ℂ), f ∈ u → (fun g ↦ M g d k * f g) ∈ u)
    (h : ∀ v ∈ P, (fun g ↦ a g * ℓ (ρ g v)) ∈ u) :
    ∀ v ∈ P, (fun g ↦ (M g).det * (a g * ℓ (ρ g v))) ∈ u := by
  let W v g := ℓ (ρ g v)
  -- Allow rows above t already replaced by constants (from some matrix C).
  suffices hs : ∀ t ≤ n + 1, ∀ (A : G → Matrix ι ι ℂ) (C : Matrix ι ι ℂ),
    (∀ g i, A g i = if i.val < t then C i else M g i) →
    ∀ v ∈ P, (fun g ↦ (A g).det * (a g * W v g)) ∈ u from
    hs 0 (Nat.zero_le _) M 0 (by simp)
  intro t ht
  induction ht using Nat.decreasingInduction with
  | self =>
    intro A C hA v hv
    have e : A = fun _ ↦ C := by
      ext g i j
      rw [hA, ite_eq_left i.isLt]
    rw [e]
    exact u.smul_mem _ (h v hv)
  | of_succ t ht ih =>
    intro A C hA v hv
    let r : ι := ⟨t, ht⟩
    have r_val : r.val = t := rfl
    obtain ⟨F, hF, hf, hr⟩ := row _ _ _ _ _ pres cov diff r
    choose w hw e using fun j ↦ hF j v
    -- Row recurrence still holds for A, as rows above r have coefficient zero.
    have e' (g j) : ∑ i, A g i j * F i (ρ g v) = ∑ k, M g d k * W (w j k) g := by
      unfold W
      rw [← e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA]
      split
      · rename_i hi
        simp [hf i hi]
      · rfl
    -- Expand along row r — the adjugate identity automatically kills lower-row terms.
    let repl (j) (B : Matrix ι ι ℂ) := B.updateRow r (Pi.single j 1)
    have idt : (fun g ↦ (A g).det * (a g * W v g)) = ∑ j, ∑ k,
        (fun g ↦ M g d k * ((repl j (A g)).det * (a g * W (w j k) g))) := by
      funext g
      have he : W v g = F r (ρ g v) := by rw [hr]
      rw [he, mul_left_comm, expand _ r (fun i ↦ F i (ρ g v))]
      simp only [e', Finset.mul_sum, Finset.sum_apply, repl]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    -- Now row r replaced too; so apply the induction hypothesis to each term.
    rw [idt]
    refine u.sum_mem fun j _ ↦ u.sum_mem fun k _ ↦
      hz k _ (ih (fun g ↦ repl j (A g)) (repl j C) ?_ _ (hw j hv k))
    intro g i
    by_cases hi : i = r
    · simp [hi, repl, r_val]
    · have ek : i.val < t + 1 ↔ i.val < t := by omega
      simp only [repl, updateRow_ne hi, hA, ek]

end OAI.NumberTheory.Langlands.ArchRS.Raise
