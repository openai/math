module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Residue.Residue

/-!
# Residue-consistent extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Residue

open scoped TensorProduct
open WittVector
open Algebra.TensorProduct

variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [Field K] [CharP K p]
variable [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]

local notation "W" => WittVector p K
local notation "τ" => teichmuller p
local notation "D" => W ⊗[ℤ] W

variable {R : Type*} [Ring R] {X Y : WittVector p K →+* R}


section Field
variable {F : Type*} [CommRing F] [IsDomain F]
variable (U V : WittVector p K →+* F)

omit [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K] in
private theorem teich_add (hp : (p : F) = 0) (r s : K) :
    U (τ (r+s)) = U (τ r) + U (τ s) := by
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  let x := τ (r+s) - (τ r + τ s)
  have hx : constantCoeff x = 0 := by unfold x; rw [map_sub,map_add constantCoeff]; exact sub_self (r+s)
  let y := WittVector.mk p fun n => x.coeff (n+1)
  have he : x = verschiebung y := by
    ext (_|n)
    · rw [verschiebung_coeff_zero]
      exact hx
    · rw [verschiebung_coeff_succ]
      rfl
  have hz : U x * U x = 0 := by
    rw [← map_mul, he, ← verschiebung_mul_frobenius, frobenius_verschiebung,
      ← mul_assoc, mul_comm (y * y), ← nsmul_eq_mul, map_nsmul, map_nsmul, nsmul_eq_mul, hp,
      zero_mul]
  exact mul_self_eq_zero.mp hz

private theorem teich_match (r : K) : ∃ s : K, U (τ r) = V (τ s) := by
  by_contra! h
  have h0 (s) : eq U V r s = 0 := by
    have e := eq_mul (X := U) (Y := V) (fun _ _ => .all ..) r s
    by_contra h'
    exact h s (mul_left_cancel₀ h' e)
  simpa [h0] using sum_eq U V r


/-- In an augmented residue field of characteristic p the two
embeddings must differ by a field automorphism. -/
theorem exists_conjugator (hp : (p : F) = 0) :
    ∃ f : K ≃+* K, ∀ r s, f r = s ↔ U (τ r) = V (τ s) := by
  choose f hf using teich_match U V
  choose g hg using teich_match V U
  have inj (Z : W →+* F) {r s} (e : Z (τ r) = Z (τ s)) : r = s := by
    by_contra ne
    exact ((unit_sub p ne).map Z).ne_zero (by rw [map_sub,e,sub_self])
  let e : K ≃+* K :=
    { toFun := f
      invFun := g
      left_inv := fun r => inj U ((hf r).trans (hg _)).symm
      right_inv := fun r => inj V ((hg r).trans (hf _)).symm
      map_add' := fun r s => inj V (by rw [← hf, teich_add _ hp, teich_add _ hp, hf, hf s])
      map_mul' := fun r s => inj V (by rw [← hf, map_mul, map_mul, hf, hf s, map_mul, map_mul]) }
  exact ⟨e, fun r s => ⟨by rintro rfl; exact hf r, fun h => inj V ((hf r).symm.trans h)⟩⟩

end Field


section
omit [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
private theorem pair_LT : pair (L p (K := K)).toRingHom (T p).toRingHom = LinearMap.id := by
  ext x y; simp [L,T]

private theorem pair_augment {F : Type*} [CommRing F] (π : D →+* F) (z : D) :
    pair (π.comp (L p).toRingHom) (π.comp (T p).toRingHom) z = π z := by
  rw [← pair_map, pair_LT]
  rfl
end

private theorem extend_aux (h : ∀ a b, Commute (X a) (Y b))
    (hp : IsNilpotent (p : R)) (S : Finset (K × K)) (z : R)
    {F : Type*} [CommRing F] [IsDomain F] (π : D →+* F)
    (vanish : ∀ a : D, pair X Y a * (tests X Y S * z) = 0 → π a = 0) :
    ∃ f : K ≃+* K, (∀ r s, (r,s) ∈ S → f r = s) ∧
      ∀ S' : Finset (K × K), (∀ r s, (r,s) ∈ S' → f r = s) → tests X Y S' * z ≠ 0 := by
  let w := tests X Y S * z
  let U := π.comp (L p).toRingHom
  let V := π.comp (T p).toRingHom
  have hp' : (p : F) = 0 := by
    obtain ⟨n, hn⟩ := hp
    apply eq_zero_of_pow_eq_zero (n := n)
    rw [← map_natCast U, ← map_pow]
    apply vanish
    change pair X Y (includeLeft (S := ℤ) _) * w = 0
    rw [pair_left, map_pow, map_natCast, hn, zero_mul]
  obtain ⟨f, hf⟩ := exists_conjugator (p:=p) (K:=K) (F:=F) U V hp'
  refine ⟨f, ?_, ?_⟩
  · intro r s hm
    apply (hf ..).mpr
    rw [show U _ = π (includeLeft (S := ℤ) (τ r)) from rfl,
      show V _ = π (includeRight (τ s)) from rfl,
      ← sub_eq_zero, ← map_sub]
    apply vanish
    rw [map_sub, pair_left, pair_right, sub_mul, sub_eq_zero]
    exact (tests_mul_iff h S w).mp (by
      unfold w
      rw [← mul_assoc, (tests_idem h S).eq]) r s hm
  · intro S' e he
    have h1 : tests U V S' * 1 = 1 :=
      (tests_mul_iff (fun _ _ => .all ..) S' _).mpr fun r s hm =>
        by rw [(hf ..).mp (e _ _ hm)]
    rw [mul_one, tests, pair_augment] at h1
    apply (one_ne_zero : (1:F) ≠ 0)
    rw [← h1]
    apply vanish
    rw [← (tests_mul_comm h S _).left_comm]
    change tests X Y S * (tests X Y S' * z) = 0
    rw [he, mul_zero]

/-- Extend any nonzero finite set of tests to a field automorphism, all of whose
finite traces keep the tested right-hand factor nonzero. -/
theorem exists_extend_nilpotent (h : ∀ a b, Commute (X a) (Y b))
    (hp : IsNilpotent (p : R)) (S : Finset (K × K)) (z : R)
    (hne : tests X Y S * z ≠ 0) :
    ∃ f : K ≃+* K, (∀ r s, (r,s) ∈ S → f r = s) ∧
      ∀ S' : Finset (K × K), (∀ r s, (r,s) ∈ S' → f r = s) → tests X Y S' * z ≠ 0 := by
  let w := tests X Y S * z
  let I : Ideal D := {
    carrier := {a | pair X Y a * w = 0}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      change pair X Y (a+b) * w = 0
      rw [map_add, add_mul, ha, hb, add_zero]
    smul_mem' := by
      intro a b hb
      change pair X Y (a*b) * w = 0
      rw [pair_mul h, mul_assoc, hb, mul_zero] }
  have hI : I ≠ ⊤ := fun hi =>
    hne (by simpa using (show pair X Y 1 * w = 0 from (show 1 ∈ I by rw [hi]; trivial)))
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hI
  exact extend_aux h hp S z (F := D ⧸ M) (Ideal.Quotient.mk M)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Residue
