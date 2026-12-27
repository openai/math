module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs

/-!
# Cyclotomic characters at places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open scoped BSD.LocalNorm ComplexConjugate

section Restrict
variable {K : Type*} [Field K] [CharZero K]
variable (n : ℕ) [NeZero n]

theorem cycMod_conjugation (g : GalAbs K) (i : AlgebraicClosure K →+* ℂ)
    (h : ∀ x, i (g x) = conj (i x)) :
    cycMod K n g = -1 := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  have hi : (i ζ) ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have hn : 1 ≤ n := NeZero.pos n
  apply Units.ext
  have H : (-1 : (ZMod n)ˣ).val = (↑(n-1) : ZMod n) := by simp [Nat.cast_sub hn]
  rw [H, cycMod_unique_nat g hζ]
  apply i.injective
  rw [h, map_pow, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hi (NeZero.ne _))]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel hn, hi])

theorem cyc_conjugation (ℓ : Nat.Primes) (g : GalAbs K) (i : AlgebraicClosure K →+* ℂ)
    (h : ∀ x, i (g x) = conj (i x)) :
    cyc K ℓ g = -1 := by
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.mp fun j ↦ ?_
  rw [cyc_toZModPow, cycMod_conjugation _ _ i h]
  simp

variable {L : Type*} [Field L] [CharZero L] [Algebra K L]
variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

theorem cycMod_galRestrict (g : GalAbs L) :
    cycMod K n (GalAbs.restrict i g) = cycMod L n g :=
  (cycMod_restrict _ _ i.toRingHom (fun x ↦ (GalAbs.restrict_apply i g x).symm)).symm

theorem cyc_galRestrict (ℓ : Nat.Primes) (g : GalAbs L) :
    cyc K ℓ (GalAbs.restrict i g) = cyc L ℓ g :=
  (cyc_restrict _ _ _ i.toRingHom (fun x ↦ (GalAbs.restrict_apply i g x).symm)).symm

end Restrict

variable {K : Type} [Field K] [NumberField K] [Places K]

section Infinite
variable (v : IPlace K)

theorem arch_local_conj {g : GalAbs v.Completion} (hg : g ≠ 1)
    (x : AlgebraicClosure v.Completion) :
    v.toComplex (g x) = conj (v.toComplex x) := by
  let f := v.toComplex.symm.trans ((g.restrictScalars ℝ).trans v.toComplex)
  have hh (y) : f.toAlgHom (v.toComplex y) = v.toComplex (g y) := by simp [f]
  rcases Complex.real_algHom_eq_id_or_conj f.toAlgHom with h|h
  · exfalso; apply hg
    exact AlgEquiv.ext fun y ↦ v.toComplex.injective (by rw [← hh, h]; rfl)
  · rw [← hh, h]
    rfl

theorem cycMod_loc_arch (n : ℕ) [NeZero n] {g : GalAbs v.Completion} (hg : g ≠ 1) :
    cycMod K n (v.loc g) = -1 :=
  (cycMod_galRestrict _ _ _).trans
    (cycMod_conjugation _ _ v.toComplex.toAlgHom.toRingHom (arch_local_conj v hg))

theorem cyc_loc_arch (ℓ : Nat.Primes) {g : GalAbs v.Completion} (hg : g ≠ 1) :
    cyc K ℓ (v.loc g) = -1 :=
  (cyc_galRestrict _ _ _).trans
    (cyc_conjugation _ _ v.toComplex.toAlgHom.toRingHom (arch_local_conj v hg))

end Infinite

section Ultra
variable {E : Type*} [NormedField E] [IsUltrametricDist E] {n : ℕ} [NeZero n]

theorem root_eq_one (hn : ‖(n : E)‖ = 1) (x : E) (hx : x^n = 1) (h : ‖x-1‖ < 1) :
    x = 1 := by
  have hx' := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos n, hx⟩).norm_eq_one
  have hpow (j : ℕ) : ‖x ^ j - 1‖ < 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← sub_add_sub_cancel (x^j * x) x]
      refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ h)
      rwa [← sub_one_mul, norm_mul, hx', mul_one]
  have hsum (k : ℕ) : ‖(∑ j ∈ Finset.range k, x ^ j) - k‖ < 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ih (hpow _))
  by_contra hne
  specialize hsum n
  rw [geom_sum_eq hne, hx, sub_self, zero_div, zero_sub, norm_neg, hn] at hsum
  exact lt_irrefl _ hsum

theorem roots_eq (hn : ‖(n : E)‖ = 1) {x y : E} (hx : x^n = 1) (hy : y^n = 1) (h : ‖x-y‖ < 1) :
    x = y := by
  have hy' := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos n, hy⟩).norm_eq_one
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy']; exact one_ne_zero)
  rw [← div_eq_one_iff_eq hy0]
  apply root_eq_one hn _ (by rw [div_pow, hx, hy, div_one])
  rwa [div_sub_one hy0, norm_div, hy', div_one]

end Ultra

section Local
variable {F : Type*} [NontriviallyNormedField F] [LocalFld F]
variable {n : ℕ} [NeZero n] {g : GalAbs F}

theorem cycMod_local_power (hn : ‖(n : F)‖ = 1) (m : ℕ)
    (h : ∀ x : AlgebraicClosure F, ‖x‖ ≤ 1 → ‖g x - x ^ m‖ < 1) :
    (cycMod F n g).val = m := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) n
  rw [cycMod_unique_nat _ hζ]
  apply roots_eq (n := n)
  · simpa [hn] using norm_algebraMap (AlgebraicClosure F) (n : F)
  · rw [← map_pow, hζ.pow_eq_one, map_one]
  · rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  · exact h _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, NeZero.pos n, hζ.pow_eq_one⟩).norm_eq_one.le

theorem cyc_local_power {ℓ : Nat.Primes} (hℓ : ‖(ℓ.val : F)‖ = 1) (m : ℕ)
    (h : ∀ x : AlgebraicClosure F, ‖x‖ ≤ 1 → ‖g x - x ^ m‖ < 1) :
    (cyc F ℓ g).val = m := by
  refine PadicInt.ext_of_toZModPow.mp fun j ↦ ?_
  rw [cyc_toZModPow, map_natCast]
  apply cycMod_local_power _ _ h
  rw [Nat.cast_pow, norm_pow, hℓ, one_pow]

theorem cycMod_localInertia (hn : ‖(n : F)‖ = 1) (hg : g ∈ localInertia F) :
    cycMod F n g = 1 := by
  apply Units.ext
  simpa using cycMod_local_power hn 1 (g := g) fun x hx ↦ by rw [pow_one]; exact hg x hx

theorem cyc_localInertia {ℓ : Nat.Primes} (hℓ : ‖(ℓ.val : F)‖ = 1) (hg : g ∈ localInertia F) :
    cyc F ℓ g = 1 := by
  apply Units.ext
  simpa using cyc_local_power hℓ 1 (g := g) fun x hx ↦ by rw [pow_one]; exact hg x hx

end Local

section Finite
variable (v : FPlace K)

theorem norm_nat_one {n : ℕ} (hn : ¬v.p.val ∣ n) :
    ‖(n : v.Completion)‖ = 1 := by
  have h := Padic.norm_natCast_eq_one_iff.mpr (v.p.2.coprime_iff_not_dvd.mpr hn)
  simpa [h] using norm_algebraMap v.Completion (n : ℚ_[v.p])

theorem norm_prime_one {ℓ : Nat.Primes} (h : v.p ≠ ℓ) :
    ‖(ℓ.val : v.Completion)‖ = 1 := by
  apply norm_nat_one
  exact fun d ↦ h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.2 ℓ.2).mp d))

theorem cycMod_loc (n : ℕ) [NeZero n] (g : GalAbs v.Completion) :
    cycMod K n (v.loc g) = cycMod v.Completion n g := cycMod_galRestrict _ _ _

theorem cyc_loc (ℓ : Nat.Primes) (g : GalAbs v.Completion) :
    cyc K ℓ (v.loc g) = cyc v.Completion ℓ g := cyc_galRestrict _ _ _

theorem cycMod_inertia {n : ℕ} [NeZero n] (hn : ¬v.p.val ∣ n) {g : GalAbs K}
    (hg : g ∈ v.inertia) :
    cycMod K n g = 1 := by
  obtain ⟨x,hx,rfl⟩ := hg
  exact (cycMod_loc v n x).trans (cycMod_localInertia (norm_nat_one v hn) hx)

theorem cyc_inertia {ℓ : Nat.Primes} (hℓ : v.p ≠ ℓ) {g : GalAbs K}
    (hg : g ∈ v.inertia) :
    cyc K ℓ g = 1 := by
  obtain ⟨x,hx,rfl⟩ := hg
  exact (cyc_loc v ℓ x).trans (cyc_localInertia (norm_prime_one v hℓ) hx)

end Finite

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
