module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Defect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Present
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension

/-!
The local Euler characteristic.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler

open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex CRep

variable {F L : Type} [NontriviallyNormedField F] [LocalFld F]
    [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra F L]
    (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] F]

private def cost (n : ℕ) : ℝ := Real.log ‖(n : ℚ_[q])‖

private lemma cost_mul (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    cost q (m*n) = cost q m + cost q n := by
  unfold cost
  rw [Nat.cast_mul,norm_mul,Real.log_mul (by simpa) (by simpa)]

private lemma cost_pow (m n : ℕ) :
    cost q (m^n) = n * cost q m := by
  unfold cost
  rw [Nat.cast_pow,norm_pow,Real.log_pow]

private lemma cost_prime (p : ℕ) [Fact p.Prime] :
    cost q p = if p = q then -Real.log p else 0 := by
  unfold cost
  split_ifs with h
  · subst p; rw [Padic.norm_p,Real.log_inv]
  · rw [Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes Fact.out Fact.out).mpr
      (Ne.symm h)),Real.log_one]


private lemma cost_card (p : Nat.Primes) {A : Type} [AddCommGroup A] [Finite A]
    (k : KilledBy p.val A) :
    cost q (Nat.card A) = if p.val = q then -lc A else 0 := by
  obtain ⟨d,hd⟩ := (k.admissible (.prime (Finset.mem_singleton_self p))).supported.singleton
  rw [lc,hd,cost_pow,cost_prime,Nat.cast_pow,Real.log_pow]
  split_ifs <;> simp

private def ld (M : CRep ℤ (GalAbs F)) : ℝ :=
  e3 (-1) M.cochains - Module.finrank ℚ_[q] F * cost q (Nat.card M)

omit [LocalFld F] in
private lemma ld_eq (M : CRep ℤ (GalAbs F)) :
    ld q M = lc (M.H 0) - lc (M.H 1) + lc (M.H 2) -
      Module.finrank ℚ_[q] F * cost q (Nat.card M) := rfl

private lemma ld_addOn (S : Finset Nat.Primes) :
    AddOn S (ld (F := F) q) where
  congr {M N} e := by
    rw [ld,ld,e3_iso _ ((cochainsFunctor ℤ _).mapIso e),
      Nat.card_congr (linearEquiv e).toEquiv]
  ses := by
    intro M N P _ _ _ hm hn hp f g e
    have := hm.finite; have := hn.finite; have := hp.finite
    have e' : IsSES (forgetModule.map f) (forgetModule.map g) :=
      .of_module e.injective e.exact e.surjective
    have card : Nat.card N = Nat.card M * Nat.card P := card_ses e'
    rw [ld,ld,ld,e3_ses e.cochains _ M.finite_H_local N.finite_H_local P.finite_H_local
      (P.subsingleton_H_neg _ (by decide)) (M.subsingleton_H_local _ (by decide)),
      card,cost_mul _ _ _ Nat.card_pos.ne' Nat.card_pos.ne']
    ring

variable [FiniteDimensional F L]

private lemma ld_coind [NormedAlgebra ℚ_[q] L] [IsScalarTower ℚ_[q] F L]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure L) (N : CRep ℤ (GalAbs L)) :
    ld q (N.coind (GalAbs.restrict i) (GalAbs.restrict_isOpenEmbedding i)) = ld q N := by
  let φ := GalAbs.restrict i
  have hφ := GalAbs.restrict_isOpenEmbedding i
  have := φ.toMonoidHom.range.quotient_finite_of_isOpen hφ.isOpen_range
  have card : Nat.card (N.coind φ hφ) = Nat.card N ^ Module.finrank F L := by
    rw [Nat.card_congr (coindHomeo φ hφ N (.standard _)).toEquiv,Nat.card_fun,
      ← GalAbs.index_range_restrict i]
    rfl
  have h (j) : lc ((N.coind φ hφ).H j) = lc (N.H j) := lc_iso (shapiroH ..)
  rw [ld_eq,ld_eq,h,h,h,card,cost_pow, ← Module.finrank_mul_finrank ℚ_[q] F L,Nat.cast_mul]
  ring

private lemma ld_passes (p : Nat.Primes) :
    IsAdditive.Passes p.val (muRep F p) (ld q) := by
  intro V hn ho hc hy M _ _ k hm
  obtain ⟨E,_,_,_,_,i,he,hgal⟩ := GalAbs.exists_local_extension V ho
  have := hgal.mp hn
  rw [← he] at hc hy hm
  rw [GalAbs.index_range_restrict] at hc
  have h := low_local q i hc M k hm hy
  have ht : lc (M.H 2) = lc ((M.cartier (muRep F p)).H 0) :=
    congrArg (fun n : ℕ ↦ Real.log n) (M.card_H_local_two k)

  rw [ld_eq,ht,cost_card q p k]
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  split_ifs <;> ring

private lemma ld_zero (M : CRep ℤ (GalAbs F)) [Finite M] [DiscreteTopology M] :
    ld q M = 0 := by
  obtain ⟨S,hs⟩ := (eventually_admissible M).exists
  have h := ld_addOn (F := F) q S
  refine h.zero ?_ M hs
  intro p hp N _ _ k
  refine (h.isAdditive (.prime hp)).zero (muRep.card F p) ?_ N k
  intro U ho
  obtain ⟨E,_,_,_,_,i,hi,-⟩ := GalAbs.exists_local_extension U ho
  refine ⟨GalAbs E, inferInstance,inferInstance,inferInstance,
    GalAbs.restrict i,GalAbs.restrict_isOpenEmbedding i,hi,?_⟩
  intro V hn ho hc hy X _ _ k hx
  let := NormedAlgebra.restrictScalars ℚ_[q] F E
  have : IsScalarTower ℚ_[q] F E := .of_algebraMap_eq fun _ ↦ rfl
  refine (ld_coind q i X).trans ?_
  exact ld_passes q p V hn ho hc (hy.trans (ker_iso (muRep.restrictIso p i))) X k hx

public theorem eulerLocal (M : CRep ℤ (GalAbs F)) [DiscreteTopology M] [Finite M] :
    (Nat.card (M.H 0) : ℝ) * Nat.card (M.H 2) =
      ‖(Nat.card M : F)‖ ^ Module.finrank ℚ_[q] F * Nat.card (M.H 1) := by
  have e := norm_algebraMap F (Nat.card M : ℚ_[q])
  rw [map_natCast,norm_one,mul_one] at e
  rw [e]
  have h := ld_zero q M
  rw [ld_eq,cost,lc,lc,lc] at h

  have pos (j) : 0 < (Nat.card (M.H j) : ℝ) :=
    have := M.finite_H_local j
    lc_posarg _
  have pn : 0 < ‖(Nat.card M : ℚ_[q])‖ ^ Module.finrank ℚ_[q] F :=
    pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) _
  refine Real.log_injOn_pos (mul_pos (pos _) (pos _)) (mul_pos pn (pos _)) ?_
  rw [Real.log_mul (pos _).ne' (pos _).ne', Real.log_mul pn.ne' (pos _).ne',Real.log_pow]
  linear_combination h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
