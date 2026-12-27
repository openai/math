module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCoeffs
import Mathlib.RingTheory.Localization.BaseChange

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.AdicBase
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Proof of adic fit

Exactness from coefficient long exact sequence. The Bockstein detects
lifting modulo powers; the remaining limit via completeness.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

open IsLocalRing
open AdicCompletion (of_surjective of_surjective_iff ofTensorProduct_surjective_of_finite IsAdicCauchy isAdicCauchy_iff)

private theorem prec {R : Type} [CommRing R] (I : Ideal R)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsPrecomplete I R] :
    IsPrecomplete I M := by
  apply of_surjective_iff.mp
  intro x
  obtain ⟨t,rfl⟩ := ofTensorProduct_surjective_of_finite I M x
  induction t with
  | tmul c m =>
    obtain ⟨c,rfl⟩ := of_surjective I R c
    exact ⟨c • m, by simp; exact (algebraMap_smul (AdicCompletion I R) _ _).symm⟩
  | add t u ih jh =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := jh
    exact ⟨m+n, by rw [map_add, hm, hn, map_add]⟩

variable (S : Dia TopCat.{0}) (p : ℕ) [Fact p.Prime]

private theorem fit_of
    (fin : Module.Finite ℤ_[p] (S.B ℤ_[p]))
    (bock : ∀ n, S.B (ZMod (p ^ n)) → S.B ℤ_[p])
    (exact₁ : ∀ n x, S.red p n x = 0 ↔ ∃ y, p ^ n • y = x)
    (exact₂ : ∀ n x, bock n x = 0 → ∃ y, S.red p n y = x)
    (natur : ∀ n x, bock n (S.step p n x) = p • bock (n+1) x)
    (span : ∀ x, ∃ n : ℕ, ∃ y, S.rational p y = p ^ n • x)
    (ker : ∀ x, S.rational p x = 0 → ∃ n : ℕ, p ^ n • x = 0) :
    AdicFit S p := by
  let m := maximalIdeal ℤ_[p]
  let P : Submodule ℤ_[p] (S.B ℤ_[p]) := ⊤
  have cong (x y n) :
      x ≡ y [SMOD m ^ n • P] ↔ S.red p n x = S.red p n y := by
    rw [← sub_eq_zero, ← map_sub, exact₁, SModEq.sub_mem]
    rw [show m = Ideal.span {(p:ℤ_[p])} from PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [P, Submodule.mem_top, true_and, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have sep (x y) (h : ∀ n, S.red p n x = S.red p n y) : x = y :=
    (IsHausdorff.eq_iff_smodEq (I := m)).mpr fun n => (cong ..).mpr (h n)
  refine ⟨fin,sep,exact₁,?_,span,ker⟩
  intro x hx
  have vanish (n) : bock n (x n) = 0 := by
    apply sep
    intro j
    rw [map_zero,exact₁]
    use bock (n+j) (x (n+j))
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ,mul_smul,← Nat.add_assoc,← natur (n+j), hx]
        exact ih
  choose y hy using fun n => exact₂ n _ (vanish n)
  have c : IsAdicCauchy m _ y := by
    apply (isAdicCauchy_iff ..).mpr
    intro n
    apply (cong ..).mpr
    rw [hy, ← step_red, hy, hx]
  obtain ⟨z,hz⟩ := (prec m (S.B ℤ_[p])).prec c
  exact ⟨z,fun n => ((cong ..).mp (hz n)).symm.trans (hy n)⟩

private lemma ratFit {M N : Type} [AddCommGroup M] [Module ℤ_[p] M]
    [AddCommGroup N] [Module ℚ_[p] N] {r : M → N}
    (hr : IsBC (algebraMap ℤ_[p] ℚ_[p]) r) :
    (∀ x, ∃ n : ℕ, ∃ y, r y = p ^ n • x) ∧
    (∀ x, r x = 0 → ∃ n : ℕ, p ^ n • x = 0) := by
  let := Module.compHom N (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] N := .of_algebraMap_smul fun _ _ => rfl
  let f : M →ₗ[ℤ_[p]] N := ⟨⟨r,hr.map_add⟩,hr.map_smul⟩
  let S := nonZeroDivisors ℤ_[p]
  have : IsLocalizedModule S f :=
    (isLocalizedModule_iff_isBaseChange S ℚ_[p] f).mpr (IsBC.isBaseChange hr)
  have c (s : S) : ∃ n : ℕ, ∃ t : ℤ_[p], t * s = (p ^ n : ℕ) := by
    let h : s.1 ≠ 0 := nonZeroDivisors.ne_zero s.2
    refine ⟨s.1.valuation, ((PadicInt.unitCoeff h)⁻¹ : ℤ_[p]ˣ), ?_⟩
    rw [Units.inv_mul_eq_iff_eq_mul, Nat.cast_pow]
    exact PadicInt.unitCoeff_spec h
  constructor
  · intro x
    obtain ⟨⟨y,s⟩,e⟩ := IsLocalizedModule.surj S f x
    change s.1 • x = f y at e
    obtain ⟨n,t,d⟩ := c s
    refine ⟨n,t • y,?_⟩
    change f _ = _
    rw [map_smul, ← e, ← mul_smul, d, Nat.cast_smul_eq_nsmul]
  · intro x hx
    obtain ⟨s,e⟩ := IsLocalizedModule.exists_of_eq (S := S)
      (show f x = f 0 by rw [map_zero]; exact hx)
    rw [smul_zero] at e
    change s.1 • x = 0 at e
    obtain ⟨n,t,d⟩ := c s
    use n
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← d, mul_smul, e, smul_zero]

private abbrev times (n : ℕ) : ℤ_[p] →+ ℤ_[p] := AddMonoidHom.smul (n : ℤ_[p])

private theorem ses (n : ℕ) :
    CoeffSES (times p (p^n)) (PadicInt.toZModPow n).toAddMonoidHom where
  injective := mul_right_injective₀ (show ((p^n : ℕ) : ℤ_[p]) ≠ 0 by
    exact_mod_cast pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  exact := by
    intro x
    change x ∈ RingHom.ker (PadicInt.toZModPow n) ↔ ∃ y, ((p^n : ℕ) : ℤ_[p]) * y = x
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_pow]
    simp_rw [dvd_def, eq_comm (a := x)]
  surjective x := ⟨x.val,(map_natCast (PadicInt.toZModPow n) x.val).trans (ZMod.natCast_zmod_val x)⟩

private lemma coeff_times (n : ℕ) (x) : S.coeff (times p n) x = n • x := by
  rw [times, coeff_scale, Nat.cast_smul_eq_nsmul]


theorem fit {S : Dia TopCat.{0}} (h : S.FiniteType) (p : ℕ) [Fact p.Prime] :
    AdicFit S p := by
  have flat : (algebraMap ℤ_[p] ℚ_[p]).Flat := by
    rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat _ (nonZeroDivisors ℤ_[p])
  have rat := ratFit p (h.extB_bc _ flat)
  refine fit_of S p (h.finite_self _) (fun n => (ses p n).δ S) ?_
    (fun n x => (((ses p n).les S).right x).mp) ?_ rat.1 rat.2
  · intro n x
    refine (((ses p n).les S).middle x).trans ?_
    exact exists_congr fun y => by rw [coeff_times]
  · intro n x
    rw [← coeff_times]
    unfold step extB
    refine (ses p (n+1)).natural S (ses p n) _ (.id _) _ ?_ ?_ x
    · intro a
      change ((p^n : ℕ) : ℤ_[p]) * (p * a) = ((p^(n+1) : ℕ) : ℤ_[p]) * a
      rw [pow_succ, Nat.cast_mul, mul_assoc]
    · let r := ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
      exact DFunLike.congr_fun (GalTag.probes (PadicInt.toZModPow n)
        (r.comp (PadicInt.toZModPow (n+1))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
