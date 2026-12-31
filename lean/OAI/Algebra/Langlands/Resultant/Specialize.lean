module

public import OAI.Algebra.Langlands.Resultant.Incidence
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Nullstellensatz

/-!
# Specializing projective roots, via valuations
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant

open MvPolynomial
variable {ι : Type} [Finite ι] {q : ℕ}
variable {k : Type} [Field k]

open IsLocalRing

private lemma bad_of_map [IsAlgClosed k] {L : Type} [Field L] (φ : k →+* L)
    (b : Idx ι q → k) (h : Bad (φ ∘ b)) : Bad b := by
  obtain ⟨x,hx,hr⟩ := h
  let := φ.toAlgebra
  let I := RingHom.ker (aeval (R := k) x)
  by_contra n
  have zero (y) (hy : y ∈ zeroLocus k I) : y = 0 := by
    by_contra h
    apply n
    refine ⟨y,h, fun i => ?_⟩
    rw [run, ← aeval_eq_eval]
    refine mem_zeroLocus_iff.mp hy _ ?_
    change aeval x (form _) = 0
    have h' : run ((algebraMap k L) ∘ row b i) x = 0 := hr i
    simpa [run, form, eval_monomial, aeval_monomial] using h'
  apply hx
  funext i
  have h : X i ∈ I := by
    have h : I.IsPrime := RingHom.ker_isPrime _
    rw [← h.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    exact mem_vanishingIdeal_iff.mpr fun y hy => by rw [aeval_X, zero y hy]; rfl
  simpa using (RingHom.mem_ker.mp h)

variable {L : Type} [Field L]

private lemma bad_residue (V : ValuationSubring L)
    (a : Idx ι q → V) (h : Bad (V.toSubring.subtype ∘ a)) :
    Bad (residue V ∘ a) := by
  obtain ⟨x,hx,h⟩ := h
  have ⟨i,hi⟩ := Function.ne_iff.mp hx
  let := Fintype.ofFinite ι
  obtain ⟨j,-,hj⟩ := Finset.exists_max_image Finset.univ (V.valuation ∘ x)
    ⟨i, Finset.mem_univ i⟩
  choose y hy using fun k => (V.valuation_le_iff _ _).mp (hj k (Finset.mem_univ k))
  have hj0 : x j ≠ 0 := fun hh => hi (by rw [← hy i, hh, mul_zero]; rfl)
  have hyj : y j = 1 := Subtype.ext (mul_right_cancel₀ hj0 ((hy j).trans (one_mul _).symm))
  let v := V.toSubring.subtype
  have he : v ∘ y = (x j)⁻¹ • x := funext fun k =>
    (eq_inv_mul_iff_mul_eq₀ hj0).2 ((mul_comm ..).trans (hy k))
  have hr : Root a y := fun k => by
    apply show Function.Injective v from Subtype.val_injective
    rw [map_run, map_zero, he, run_scale]
    exact mul_eq_zero_of_right _ (h k)
  refine ⟨_, ?_, hr.map (residue V)⟩
  intro hh
  exact one_ne_zero (by simpa only [Function.comp_apply, hyj, map_one, Pi.zero_apply] using congrFun hh j)

private theorem factor {R : Type} [CommRing R] (f : R →+* L)
    (p : Ideal R) [p.IsPrime] (h : RingHom.ker f ≤ p) :
    ∃ (V : ValuationSubring L) (g : R →+* V),
      V.toSubring.subtype.comp g = f ∧ p ≤ RingHom.ker ((residue V).comp g) := by
  let l := algebraMap R (Localization.AtPrime p)
  have U : ∀ x : p.primeCompl, IsUnit (f x) :=
    fun x => isUnit_iff_ne_zero.mpr fun hx => x.prop (h (RingHom.mem_ker.mpr hx))
  let t : Localization.AtPrime p →+* L := IsLocalization.lift U
  obtain ⟨V,G,H⟩ := exists_factor_valuationRing t
  let j : Localization.AtPrime p →+* V := t.codRestrict _ G
  let : IsLocalHom j := H
  refine ⟨V, j.comp l, RingHom.ext (fun _ => IsLocalization.lift_eq U _), ?_⟩
  intro x hx
  refine RingHom.mem_ker.mpr ((residue_eq_zero_iff (j (l x))).mpr ?_)
  exact (not_congr (isUnit_map_iff j _)).mpr
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p x).mpr hx)

lemma specialize [IsAlgClosed k] {R : Type} [CommRing R] [IsDomain R] [Algebra k R]
    (a : Idx ι q → R) (ha : Bad a)
    (b : Idx ι q → k) (h : RingHom.ker (aeval (R := k) a) ≤ RingHom.ker (eval b)) : Bad b := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective ..
  have := RingHom.ker_isPrime (eval b)
  obtain ⟨V,g,gf,hg⟩ := factor (f.comp (aeval a).toRingHom) (RingHom.ker (eval b))
    (fun x hx => h (RingHom.mem_ker.mpr (hf (by rw [map_zero]; exact hx))))
  have hv : Bad (V.toSubring.subtype ∘ g ∘ X) := by
    rw [show V.toSubring.subtype ∘ g ∘ X = f ∘ a from funext fun i => by
      change (V.toSubring.subtype.comp g) (X i) = _
      simp [gf]]
    obtain ⟨x,hx,hr⟩ := ha
    exact ⟨_,fun e => hx (funext fun i => hf ((congrFun e i).trans (map_zero f).symm)), hr.map f⟩
  let t := (residue V).comp g
  apply bad_of_map (t.comp C)
  rw [show (t.comp C) ∘ b = residue V ∘ g ∘ X from funext fun i => by
    change t (C (b i)) = t (X i)
    rw [← sub_eq_zero, ← map_sub]
    exact RingHom.mem_ker.mp (hg (RingHom.mem_ker.mpr (by simp)))]
  exact bad_residue V _ hv

lemma exists_prime_bad (ι : Type) [Finite ι] [Nonempty ι] (q : ℕ) (k : Type) [Field k]
    [IsAlgClosed k] :
    ∃ I : Ideal (MvPolynomial (Idx ι q) k), I.IsPrime ∧
      ∀ b, Bad b ↔ I ≤ RingHom.ker (eval b) := by
  obtain ⟨R,_,_,_,a,ha,h⟩ := generic_bad ι q k
  refine ⟨RingHom.ker (aeval a), RingHom.ker_isPrime _, fun b => ⟨fun hb => ?_, specialize a ha b⟩⟩
  obtain ⟨g,rfl⟩ := h b hb
  intro f hf
  apply RingHom.mem_ker.mpr
  rw [← aeval_eq_eval, Function.comp_def, ← comp_aeval, AlgHom.comp_apply,
    RingHom.mem_ker.mp hf, map_zero]

end OAI.Algebra.Langlands.Resultant
