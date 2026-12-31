module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.AlgebraicGeometry.Langlands.Stability.Box

/-! Lang-type surjectivity for Cartier operators on finitely generated fields. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime]
  {φ : L →+ L}

omit [Fact p.Prime] in
private lemma smul (h : ∀ a b, φ (a ^ p * b) = a * φ b) (c : K) (z : L) :
    φ ((c ^ p) • z) = c • φ z := by
  rw [Algebra.smul_def, map_pow, h, Algebra.smul_def]

variable [IsAlgClosed K]

private lemma box_step (h : ∀ a b, φ (a ^ p * b) = a * φ b)
    {ι : Type} [Fintype ι] {x : ι → L} {D : L} {N : ℕ}
    (bound : ∀ e : ι → Fin p, D * φ (mon x (fun i ↦ (e i).val)) ∈ box K x N)
    {y} (hy : y ∈ box K x (N + N)) :
    D * φ y ∈ box K x (N + N) := by
  have hp := (Fact.out : p.Prime).pos
  unfold box at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨e, he, rfl⟩ := hz
    rw [mon_mod x p e, h, mul_left_comm]
    refine box_mul (box_mon K x _ (fun i ↦ ?_)) (bound fun i ↦ ⟨_, Nat.mod_lt _ hp⟩)
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
    have := Nat.mul_le_mul_left N (Fact.out : p.Prime).two_le
    have := he i
    omega
  | zero => simp
  | add _ _ _ _ a b =>
    rw [map_add, mul_add]
    exact add_mem a b
  | smul c _ _ a =>
    obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp
    rw [smul h, mul_smul_comm]
    exact Submodule.smul_mem _ _ a

lemma cartier_dependence [Algebra.EssFiniteType K L]
    (h : ∀ a b, φ (a ^ p * b) = a * φ b) (z : L) :
    ¬ LinearIndependent K (fun n : ℕ ↦ φ^[n] z) := by
  classical
  obtain ⟨u, hu⟩ := fg_top K L
  let x : u → L := Subtype.val
  have hx : adjoin K (Set.range x) = ⊤ := by simpa [x] using hu
  let f (e : u → Fin p) := φ (mon x (fun i ↦ (e i).val))
  obtain ⟨N, d, hn, hd, hs⟩ :=
    clearBox hx (insert z (Finset.univ.image f)) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  have dp : d ^ (p - 1) * d = d ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have mem (n : ℕ) : d ^ p * φ^[n] z ∈ box K x (N+N) := by
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply, ← dp, mul_comm _ d, mul_assoc]
      exact box_mul hd (hs z (by simp))
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← dp, mul_assoc, ← h]
      exact box_step h (fun e ↦ hs (f e) (by simp)) ih
  let V := box K x (N+N)
  let v (n : ℕ) : V := ⟨_, mem n⟩
  let g := (LinearMap.mulLeft K ((d ^ p)⁻¹)).comp V.subtype
  have he : g ∘ v = fun n ↦ φ^[n] z := by
    funext n
    exact inv_mul_cancel_left₀ (pow_ne_zero p hn) _
  rw [← he]
  exact fun lin ↦ Infinite.not_finite (LinearIndependent.of_comp g lin).finite

open Polynomial in
private lemma scalar (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (g : ℕ → K)
    {j} (hj : j ∈ s) (hn : g j ≠ 0) : ∃ t, ∑ i ∈ s, (g i * t) ^ p ^ i = 1 := by
  let f := ∑ i ∈ s, C (g i ^ p ^ i) * X ^ p ^ i
  have hp := (Fact.out : p.Prime)
  have h : f.coeff (p ^ j) ≠ 0 := by
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow,
      (pow_right_strictMono₀ hp.one_lt).injective.eq_iff]
    simp [hj, hn]
  have hd := (pow_pos hp.pos j).trans_le (le_natDegree_of_ne_zero h)
  obtain ⟨t, ht⟩ := IsAlgClosed.eval_surjective hd.ne' 1
  exact ⟨t, by simpa [f, eval_finsetSum, mul_pow] using ht⟩

variable (K)

/-- Lang surjectivity for a Cartier operator. Take a dependence on the
iterates of `z`, multiply by a scalar, and read in the additive cokernel;
one nonconstant polynomial's values times z all vanish in that cokernel. -/
lemma cartier_lang [Algebra.EssFiniteType K L]
    (h : ∀ a b, φ (a ^ p * b) = a * φ b) (z : L) : ∃ y, y - φ y = z := by
  have dep := cartier_dependence (K := K) h z
  rw [linearIndependent_iff'] at dep
  push Not at dep
  obtain ⟨s, g, he, j, hj, hn⟩ := dep
  obtain ⟨t, ht⟩ := scalar p s g hj hn
  let H := (AddMonoidHom.id L - φ).range
  have mem (i : ℕ) (c : K) : (c ^ p ^ i) • z - c • φ^[i] z ∈ H := by
    induction i generalizing c with
    | zero => simp
    | succ i ih =>
      let x := (c ^ p) • φ^[i] z
      have a : x - φ x ∈ H := ⟨x, rfl⟩
      rw [Function.iterate_succ_apply', pow_succ', pow_mul, ← smul h]
      simpa [x] using add_mem (ih (c ^ p)) a
  change z ∈ H
  have sec : (∑ i ∈ s, (g i * t) • φ^[i] z) = 0 := by
    simp_rw [mul_comm _ t, mul_smul]
    rw [← Finset.smul_sum, he, smul_zero]
  rw [← one_smul K z, ← ht, Finset.sum_smul, ← sub_zero (∑ _ ∈ s, _), ← sec,
    ← Finset.sum_sub_distrib]
  exact sum_mem (fun i _ ↦ mem i _)

end OAI.AlgebraicGeometry.Langlands.Stability
