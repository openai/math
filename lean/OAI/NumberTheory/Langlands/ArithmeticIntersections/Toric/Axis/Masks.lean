module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Single
public import OAI.LinearAlgebra.Langlands.BinaryJet.Mask

/-!
# Archimedean row masks

Transfer the integral masking construction to any tensor product of
our bases. Allows modularity of costs in the angular argument `toric:add`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
open _root_.NumberField LinearAlgebra.Langlands.BinaryJet

variable {R : Type} [CommRing R] {α : Type} [Fintype α] [DecidableEq α] [Preorder α]

private def Phased (A B : Matrix α α R) : Prop :=
  ∃ a b : Matrix α α ℝ, a * b = 1 ∧ Adapted a b ∧
    ∀ f : R →+* ℂ, ∃ c d : α → ℂ, (∀ i, ‖c i‖ = 1) ∧ (∀ i, ‖d i‖ = 1) ∧
      (∀ i j, f (A i j) = a i j * c j) ∧
      ∀ i j, f (B i j) = d i * b i j

private lemma phased_tensors {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [∀ i, Preorder (m i)]
    {A B : ∀ i, Matrix (m i) (m i) R}
    (h : ∀ i, Phased (A i) (B i)) : Phased (kron A) (kron B) := by
  choose a b hab ha t using h
  refine ⟨kron a, kron b, by simp_rw [← kron_mul, hab, kron_one], adapted_kron ha, fun f => ?_⟩
  choose c d hc hd h₁ h₂ using (fun i => t i f)
  refine ⟨fun j => ∏ i, c i (j i), fun j => ∏ i, d i (j i), ?_, ?_, ?_, ?_⟩
  · intro j; simp [hc]
  · intro j; simp [hd]
  · intros; simp [kron_apply, h₁, Finset.prod_mul_distrib]
  · intros; simp [kron_apply, h₂, Finset.prod_mul_distrib]

variable {F : LField}

private lemma phased_site {x : Apple} (hx : x.Over F) (cl : x.Classic) (d) :
    Phased (mat F x d) (back F x d) := by
  obtain ⟨P,rfl⟩ := cl
  have h : P.Over F := by simpa [Site.galois_one] using Apple.over_old.mp hx 1
  let a := (sym d P.plain).map (Int.castRingHom ℝ)
  let b := (sym d P.unplain).map (Int.castRingHom ℝ)
  have hab : a * b = 1 := by
    rw [← Matrix.map_mul, ← sym_mul, P.plain_mul_unplain, sym_one, Matrix.map_one] <;> simp
  refine ⟨a, b, hab, adapted_linear hab, fun f => ?_⟩
  refine ⟨fun i => f (P.zeta F) ^ i.val, fun i => f (P.zinv F) ^ i.val, ?_, ?_, ?_, ?_⟩
  · simp [h.norm_zeta]
  · simp [h.norm_zinv]
  · intro i j
    rw [mat, Apple.basis_site, Site.basis, sym_mul, Site.sym_twist, Matrix.mul_diagonal, ← map_sym]
    simp [a]
  · intro i j
    rw [back, Apple.dual_site, Site.dual, sym_mul, Site.sym_twist, Matrix.diagonal_mul, ← map_sym]
    simp [b]

local notation "inc" => Int.castRingHom

omit [DecidableEq α] [Preorder α] in
private lemma norm_middle (A B : Matrix α α R) (a b : Matrix α α ℝ)
    (M : Matrix α α ℤ) (f : R →+* ℂ) (c d : α → ℂ)
    (hc : ∀ i, ‖c i‖ = 1) (hd : ∀ i, ‖d i‖ = 1)
    (ha : ∀ i j, f (A i j) = a i j * c j)
    (hb : ∀ i j, f (B i j) = d i * b i j)
    (i j) :
    ‖f ((B * M.map (inc R) * A) i j)‖ = |(b * M.map (inc ℝ) * a) i j| := by
  have e : f ((B * M.map (inc R) * A) i j) = d i * ((b * M.map (inc ℝ) * a) i j) * c j := by
    simp [Matrix.mul_apply, ha, hb, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [e]
  simp [hc, hd]

/-- Can split any scalar as two well-scaled endomorphisms that in the
given row basis have complementary triangular support. -/
@[expose] public def Masks (A B : Matrix α α R) : Prop :=
  ∀ (f₀ : R →+* ℂ) {x : ℝ}, (∀ i j, ‖f₀ (A i j)‖ ≤ x) → (∀ i j, ‖f₀ (B i j)‖ ≤ x) →
  ∀ (s : Set α) (z : ℤ), ∃ P Q : Matrix α α R, P + Q = z • 1 ∧
    Covers s (A * P * B) ∧ Covers sᶜ (A * Q * B) ∧
    (∀ (f : R →+* ℂ) i j,
      ‖f (P i j)‖ ≤ (Fintype.card α : ℝ)^2 * (|(z:ℝ)| + x*x)) ∧
    ∀ (f : R →+* ℂ) i j,
      ‖f (Q i j)‖ ≤ (Fintype.card α : ℝ)^2 * (|(z:ℝ)| + x*x)

private lemma masks_of_phased {A B : Matrix α α R}
    (hab : A * B = 1) (h : Phased A B) : Masks A B := by
  intro f x hx hy s z
  obtain ⟨a, b, inv, adap, u⟩ := h
  have small : Small x a ∧ Small x b := by
    obtain ⟨c, d, hc, hd, h₁, h₂⟩ := u f
    constructor
    · intro i j; simpa [h₁, hc] using hx i j
    · intro i j; simpa [h₂, hd] using hy i j
  obtain ⟨M, N, eq, hM, hN, hm, hn⟩ := intMasks inv adap s z small.1 small.2
  have cov {t : Set α} {X : Matrix α α ℤ} (ht : Covers t X) :
      Covers t (A * (B * X.map (inc R) * A) * B) := by
    rw [← mul_assoc A, ← mul_assoc A, hab, one_mul, mul_assoc, hab, mul_one]
    exact fun i j ne => ht i j fun e => ne (by simp [e])
  refine ⟨_, _, ?_, cov hM, cov hN, ?_, ?_⟩
  · have e : M.map (inc R) + N.map (inc R) = z • 1 := by
      rw [← Matrix.map_add, eq]
      · ext
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, map_zsmul,
          Matrix.one_apply, Matrix.one_apply]
        split <;> simp
      · exact map_add _
    rw [← add_mul, ← mul_add, e, mul_smul_comm, mul_one, smul_mul_assoc, mul_eq_one_comm.mp hab]
  · intro g i j
    obtain ⟨_, _, hc, hd, h₁, h₂⟩ := u g
    exact (norm_middle A B a b M g _ _ hc hd h₁ h₂ i j).le.trans (hm i j)
  · intro g i j
    obtain ⟨_, _, hc, hd, h₁, h₂⟩ := u g
    exact (norm_middle A B a b N g _ _ hc hd h₁ h₂ i j).le.trans (hn i j)

public lemma masks {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Apple}
    (h : ∀ i, (P i).Over F) (cl : ∀ i, (P i).Classic) (d : ι → ℕ) :
    Masks (kron (fun i => mat F (P i) (d i))) (kron (fun i => back F (P i) (d i))) := by
  refine masks_of_phased ?_ (phased_tensors fun i => phased_site (h i) (cl i) _)
  simp_rw [← kron_mul, mat_back (h _), kron_one]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
