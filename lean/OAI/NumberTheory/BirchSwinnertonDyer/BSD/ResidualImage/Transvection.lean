module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Two-dimensional image from unipotents
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Module Function

section

variable {R : Type*} [CommRing R]

private abbrev upper (a : R) : Matrix (Fin 2) (Fin 2) R := !![1, a; 0, 1]
private abbrev lower (a : R) : Matrix (Fin 2) (Fin 2) R := !![1, 0; a, 1]

private lemma sl_local [IsLocalRing R] (P : Matrix (Fin 2) (Fin 2) R → Prop)
    (hm : ∀ {M N}, P M → P N → P (M * N))
    (hu : ∀ a, P (upper a)) (hl : ∀ a, P (lower a))
    (M : Matrix (Fin 2) (Fin 2) R) (hd : M.det = 1) : P M := by
  have aux (N : Matrix (Fin 2) (Fin 2) R) (h : N.det = 1) (hc : IsUnit (N 1 0)) : P N := by
    obtain ⟨x, hx⟩ := (show _ ∣ N 0 0 - 1 from hc.dvd)
    obtain ⟨y, hy⟩ := (show _ ∣ N 1 1 - 1 from hc.dvd)
    rw [Matrix.det_fin_two] at h
    convert hm (hm (hu x) (hl (N 1 0))) (hu y)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, upper, lower]
    · linear_combination hx
    · apply hc.mul_left_cancel
      linear_combination -h + (N 1 0 * y + 1) * hx + N 0 0 * hy
    · linear_combination hy
  rw [Matrix.det_fin_two] at hd
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show
      (M 0 0 + M 1 0) * M 1 1 + M 1 0 * (-M 0 1 - M 1 1) = 1 by linear_combination hd) with h|h
  · have hc : IsUnit ((lower (1 : R) * M) 1 0) := by
      simpa [lower, Matrix.mul_apply, Fin.sum_univ_two] using (IsUnit.mul_iff.mp h).1
    have hl' := aux (lower (1 : R) * M) (by
      rw [Matrix.det_mul]; simp [Matrix.det_fin_two, lower, hd]) hc
    convert hm (hl (-1)) hl'
    rw [← mul_assoc, show lower (-1 : R) * lower (1 : R) = 1 from ?_, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, lower]
  · exact aux M (by rwa [Matrix.det_fin_two]) ((IsUnit.mul_iff.mp h).1)

private def shear (i : Fin 2) (a : R) := if i = 0 then upper a else lower a

private lemma shear_pow (i : Fin 2) (a : R) (k : ℕ) :
    shear i a ^ k = shear i (a * k) := by
  have hmul (s t : R) : shear i s * shear i t = shear i (s + t) := by
    ext j k
    unfold shear
    split <;> fin_cases j <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, upper, lower, add_comm]
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero]
    ext j k
    unfold shear
    split <;> fin_cases j <;> fin_cases k <;> simp [upper, lower]
  | succ k ih => rw [pow_succ, ih, hmul, Nat.cast_succ, mul_add, mul_one]

private lemma shear_of_fixed
    (M : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) (hd : M.det = 1)
    (hf : ∀ j, M j i = if i = j then 1 else 0) :
    ∃ a, M = shear i a := by
  have h0 := hf 0
  have h1 := hf 1
  rw [Matrix.det_fin_two] at hd
  fin_cases i
  · refine ⟨M 0 1, ?_⟩
    simp at h0 h1
    simp [h0, h1] at hd
    ext j k; fin_cases j <;> fin_cases k <;> simp [shear, upper, h0, h1, hd]
  · refine ⟨M 1 0, ?_⟩
    simp at h0 h1
    simp [h0, h1] at hd
    ext j k; fin_cases j <;> fin_cases k <;> simp [shear, lower, h0, h1, hd]

private lemma shear_smul (i : Fin 2) (a b : R) (h : a * b = 0) :
    b • shear i a = b • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [mul_comm] at h
  ext j k
  unfold shear
  split <;> fin_cases j <;> fin_cases k <;> simp [upper, lower, h]

end

/-- Two primitive unipotents fixing complementary directions supply SL₂. -/
theorem sl_of_basis {n : ℕ} [NeZero n] [IsLocalRing (ZMod n)]
    {V : Type*} [AddCommGroup V] [Module (ZMod n) V]
    (b : Basis (Fin 2) (ZMod n) V) (Γ : Subgroup (V ≃ₗ[ZMod n] V))
    (h : ∀ i, ∃ g ∈ Γ, LinearEquiv.det g = 1 ∧ g (b i) = b i ∧
      ∀ a : ZMod n, (∀ x, a • g x = a • x) → a = 0)
    (f : V ≃ₗ[ZMod n] V) (hd : LinearEquiv.det f = 1) : f ∈ Γ := by
  let P (M) := ∃ g ∈ Γ, LinearMap.toMatrix b b g.toLinearMap = M
  have hm {M N} (hM : P M) (hN : P N) : P (M * N) := by
    obtain ⟨g, hg, rfl⟩ := hM
    obtain ⟨k, hk, rfl⟩ := hN
    exact ⟨_, Γ.mul_mem hg hk, LinearMap.toMatrix_comp ..⟩
  have hdet {g : V ≃ₗ[ZMod n] V} (hg : LinearEquiv.det g = 1) :
      (LinearMap.toMatrix b b g.toLinearMap).det = 1 :=
    by rw [LinearMap.det_toMatrix, ← LinearEquiv.coe_det, hg]; rfl
  have hs i t : P (shear i t) := by
    obtain ⟨g, hg, hdg, hfix, hprim⟩ := h i
    obtain ⟨a, ha⟩ := shear_of_fixed _ i (hdet hdg) (fun j => by
      simp [LinearMap.toMatrix_apply, hfix, Finsupp.single_apply])
    have hai : Injective (a * ·) := by
      intro x y he
      apply sub_eq_zero.mp
      have e : (x-y) • g.toLinearMap = (x-y) • (LinearMap.id : V →ₗ[ZMod n] V) := by
        apply (LinearMap.toMatrix b b).injective
        rw [map_smul, map_smul, ha, LinearMap.toMatrix_id]
        exact shear_smul _ _ _ (by rw [mul_sub]; exact sub_eq_zero.mpr he)
      exact hprim _ (fun z => LinearMap.congr_fun e z)
    obtain ⟨x, hx : a * _ = t⟩ := Finite.surjective_of_injective hai t
    have hp : ∀ k : ℕ, P (shear i a ^ k) := by
      intro k
      induction k with
      | zero => exact ⟨1, Γ.one_mem, by simp⟩
      | succ k ih => rw [pow_succ]; exact hm ih ⟨_, hg, ha⟩
    simpa only [shear_pow, ZMod.natCast_zmod_val, hx] using hp x.val
  obtain ⟨g, hg, he⟩ := sl_local P hm (hs 0) (hs 1) _ (hdet hd)
  have e : g = f := LinearEquiv.ext (LinearMap.congr_fun ((LinearMap.toMatrix b b).injective he))
  exact e ▸ hg

variable {p : ℕ} [Fact p.Prime]
  {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

private lemma fixed [Nontrivial V] (g : V ≃ₗ[ZMod p] V) (hg : g ^ p = 1) :
    ∃ x : V, x ≠ 0 ∧ g x = x := by
  let T : End (ZMod p) V := g.toLinearMap
  have h : T ^ p = 1 := by
    apply DFunLike.coe_injective
    rw [End.coe_pow]
    change (⇑g)^[p] = _
    rw [← LinearEquiv.coe_pow, hg]; rfl
  have hz : (T - 1) ^ p = 0 := by
    have : CharP (End (ZMod p) V) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
    rw [sub_pow_char_of_commute p (Commute.one_right T), h, one_pow, sub_self]
  by_contra! hh
  have hi : Injective ⇑(T - 1) := (injective_iff_map_eq_zero _).mpr (fun x hx => by
    by_contra hx'
    exact hh x hx' (sub_eq_zero.mp hx))
  replace hi := hi.iterate p
  rw [← End.coe_pow, hz] at hi
  obtain ⟨x, y, hne⟩ := exists_pair_ne V
  exact hne (hi rfl)

/-- A transvection, a conjugator moving its fixed line, and all determinants
imply full image. -/
theorem gl_of_transvection (Γ : Subgroup (V ≃ₗ[ZMod p] V))
    (hdim : finrank (ZMod p) V = 2)
    (g : V ≃ₗ[ZMod p] V) (hg : g ∈ Γ) (hg1 : g ≠ 1) (hgd : LinearEquiv.det g = 1)
    (x : V) (hx : x ≠ 0) (hgx : g x = x)
    (u : V ≃ₗ[ZMod p] V) (hu : u ∈ Γ) (hux : u x ∉ Submodule.span (ZMod p) {x})
    (hd : ∀ z, ∃ g ∈ Γ, LinearEquiv.det g = z) : Γ = ⊤ := by
  have hli : LinearIndependent (ZMod p) ![u x, x] :=
    linearIndependent_fin2.mpr ⟨hx, fun a ha => hux <| Submodule.mem_span_singleton.mpr ⟨a, ha⟩⟩
  have prim (k : V ≃ₗ[ZMod p] V) (hk : k ≠ 1) (a : ZMod p)
      (ha : ∀ y, a • k y = a • y) : a = 0 := by
    by_contra hn
    exact hk <| LinearEquiv.ext (fun y => smul_right_injective _ hn (ha y))
  refine top_unique fun f _ => ?_
  obtain ⟨k, hk, hkd⟩ := hd (LinearEquiv.det f)
  apply (Γ.mul_mem_cancel_right (Γ.inv_mem hk)).mp
  refine sl_of_basis (basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]))
    Γ ?_ _ (by simp [hkd])
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
  intro i
  fin_cases i
  · refine ⟨_, Γ.mul_mem (Γ.mul_mem hu hg) (Γ.inv_mem hu),
      by simp [hgd], ?_, prim _ ?_⟩
    · simp [LinearEquiv.mul_apply, hgx]
    · simpa [mul_inv_eq_one] using hg1
  · exact ⟨g, hg, hgd, hgx, prim _ hg1⟩

/-- No invariant line, order divisible by p, and all determinants imply full image. -/
theorem gl_of_prime (Γ : Subgroup (V ≃ₗ[ZMod p] V))
    (hdim : finrank (ZMod p) V = 2)
    (hirr : ∀ x : V, x ≠ 0 → ∃ g ∈ Γ, g x ∉ Submodule.span (ZMod p) {x})
    (hp : p ∣ Nat.card Γ)
    (hd : ∀ z, ∃ g ∈ Γ, LinearEquiv.det g = z) : Γ = ⊤ := by
  have hpos : 0 < finrank (ZMod p) V := by omega
  have := finite_of_finrank_pos hpos
  have : Nontrivial V := finrank_pos_iff.mp hpos
  have : Finite V := Module.finite_of_finite (ZMod p)
  have : Finite (V ≃ₗ[ZMod p] V) := Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨⟨g, hg⟩, hgord⟩ := exists_prime_orderOf_dvd_card' p hp
  rw [Subgroup.orderOf_mk] at hgord
  have hg1 : g ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hgord
    exact (Fact.out : p.Prime).ne_one hgord.symm
  have hgp : g ^ p = 1 := by simpa only [hgord] using pow_orderOf_eq_one g
  have hgd : LinearEquiv.det g = 1 := by
    apply Units.ext
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p)
    rw [sub_pow_char, ← Units.val_pow_eq_pow_val, ← map_pow, hgp]
    simp
  obtain ⟨x, hx, hgx⟩ := fixed _ hgp
  obtain ⟨u, hu, hux⟩ := hirr x hx
  exact gl_of_transvection Γ hdim g hg hg1 hgd x hx hgx u hu hux hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
