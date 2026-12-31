module

public import OAI.NumberTheory.Langlands.AddCharacter.GlobalCharacterProduct
public import OAI.NumberTheory.Langlands.TraceNorm
import OAI.NumberTheory.Langlands.TraceNormProperties
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.RatComp
import OAI.NumberTheory.Langlands.PadicLocalField
import OAI.NumberTheory.Langlands.LocalFieldReal
import Mathlib.Tactic.FieldSimp

/-!
# Global standard character and product formula
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace Adele

open Langlands

theorem stdCharacter_loc (v : Place K) :
    (stdCharacter K).loc v = Langlands.stdCharacter v.Comp :=
  stdCharacter_loc_of_exists K (AddCharacter.exists_loc _
    (Place.eventually_iff_finite.mpr (Eventually.of_forall
      fun _ _ hx => stdCharacter_eq_one_of_norm_le hx))) v

theorem stdCharacter_ne_one (K : Type) [Field K] [NumberField K] :
    stdCharacter K ≠ 1 := by
  let v : Place K := .infinite (Classical.arbitrary _)
  intro h
  apply Langlands.stdCharacter_ne_one v.Comp
  rw [← stdCharacter_loc v, h, AddCharacter.one_loc]

variable {L : Type} [Field L] [NumberField L]

theorem stdCharacter_comp_trace (f : K →+* L) :
    (stdCharacter K).comp (trace f) = stdCharacter L := by
  refine AddCharacter.ext_loc fun w => AddCharacter.ext fun x => ?_
  rw [← AddCharacter.apply_single, AddCharacter.comp_apply, trace_single f rfl,
    AddCharacter.apply_single, stdCharacter_loc, stdCharacter_loc]
  exact stdCharacter_trace (Place.isometry_map _ _).continuous x

theorem stdCharacter_trace (f : K →+* L) (x : Adele L) :
    stdCharacter K (trace f x) = stdCharacter L x := by
  rw [← stdCharacter_comp_trace f]; rfl

private theorem primePow (p : Nat.Primes) (n : ℕ) (z : ℤ) :
    stdCharacter ℚ (algebraMap ℚ _ (z / (p.val : ℚ)^n)) = 1 := by
  classical
  let v : FinPlace ℚ := FinPlace.ratEquiv.symm p
  let w : InfinitePlace ℚ := default
  rw [← AddCharacter.tprod_loc]
  simp only [stdCharacter_loc, algebraMap_apply, map_div₀, map_intCast, map_pow, map_natCast]
  rw [tprod_eq_prod (s := {v.toPlace, w.toPlace})]
  · let e := v.ratCompEquiv p.val
    let f := w.ratCompEquiv
    rw [Finset.prod_pair (by simp),
      ← stdCharacter_iso (e := e.toAlgEquiv.toRingEquiv) e.continuous,
      ← stdCharacter_iso (e := f.toAlgEquiv.toRingEquiv) f.continuous,
      stdCharacter_real]
    simp only [map_div₀, map_intCast, map_pow, map_natCast]
    rw [(stdCharacter_isStd _).padic p.val _ n z, ← AddChar.map_add_eq_mul,
      neg_add_cancel, AddChar.map_zero_eq_one]
    simp [Algebra.trace_self]
  · rintro (u | u) hu
    · have hn : 1 ≤ ‖(p.val : u.Comp)‖ := by
        by_contra! hl
        apply hu
        have : u = v := FinPlace.p_injective (by
          rw [← FinPlace.resChar_comp, (resChar_eq_iff _ p).mpr hl,
            FinPlace.p_ratEquiv_symm])
        simp [this]
      apply stdCharacter_eq_one_of_norm_le
      rw [norm_div, norm_pow]
      exact div_le_one_of_le₀ ((IsUltrametricDist.norm_intCast_le_one _ _).trans
        (one_le_pow₀ hn)) (by positivity)
    · exact (hu (by rw [Subsingleton.elim u w]; simp)).elim

private theorem rational_aux (n : ℕ) (z : ℤ) :
    stdCharacter ℚ (algebraMap ℚ _ (z / (n : ℚ))) = 1 := by
  induction n using Nat.recOnPrimeCoprime generalizing z with
  | zero => simp
  | prime_pow p n hp =>
    rw [Nat.cast_pow]
    exact primePow ⟨p, hp⟩ n z
  | coprime a b ha hb h ih ih' =>
    obtain ⟨u, v, huv⟩ := h.isCoprime
    have huv' : (u : ℚ) * a + v * b = 1 := by exact_mod_cast huv
    have : z / ((a * b : ℕ) : ℚ) = ((z * v : ℤ) : ℚ) / a + ((z * u : ℤ) : ℚ) / b := by
      have := Nat.zero_lt_of_lt ha
      have := Nat.zero_lt_of_lt hb
      push_cast
      field_simp
      linear_combination - (z : ℚ) * huv'
    rw [this, map_add, AddCharacter.map_add, ih, ih', mul_one]

private theorem rational (x : ℚ) : stdCharacter ℚ (algebraMap ℚ _ x) = 1 := by
  rw [← Rat.num_div_den x, rational_aux]

theorem stdCharacter_algebraMap (x : K) :
    stdCharacter K (algebraMap K _ x) = 1 := by
  rw [← stdCharacter_trace (algebraMap ℚ K), trace_algebraMap, rational]

theorem stdCharacter_isGlobal (K : Type) [Field K] [NumberField K] :
    (stdCharacter K).IsGlobal :=
  ⟨stdCharacter_ne_one K, stdCharacter_algebraMap⟩

end Adele
end OAI.NumberTheory.Langlands
