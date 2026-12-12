module

import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ApproximateOrbit

/-!
# Finite-run formula for mw
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

@[expose] def stringPart (N : Mat n) (a : ℤ) (j : ℕ) :=
  LinearMap.range (N ^ j).mulVecLin ⊓ LinearMap.ker (N ^ (a+j+1).toNat).mulVecLin

lemma mwString (N : Mat n) (a : ℤ) :
    mw N a = ⨆ j, stringPart N a j := by
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun k => iSup_le fun hj => le_iSup_of_le j ?_
    rintro x ⟨p,q⟩
    refine ⟨p,?_⟩
    change _ *ᵥ _ = 0 at q ⊢
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ (a+j+1).toNat by omega)
    rw [e,add_comm,pow_add, ← mulVec_mulVec,q,mulVec_zero]
  · refine iSup_le fun j => ?_
    rintro x ⟨⟨w,rfl⟩,q⟩
    change _ *ᵥ _ = 0 at q
    cases e : (a+j+1).toNat with
    | zero =>
      rw [e,pow_zero,one_mulVec] at q
      rw [q]
      exact zero_mem _
    | succ k =>
      rw [e] at q
      exact mem_mw (by omega) q

@[expose] def strings (N : Mat n) (a : ℤ) (k : ℕ) := ⨆ j < k, stringPart N a j

variable {N : Mat n} {d : ℕ}

lemma strings_zero (N : Mat n) (a : ℤ) : strings N a 0 = ⊥ := by simp [strings]

lemma strings_succ (N : Mat n) (a : ℤ) (k : ℕ) :
    strings N a (k+1) = strings N a k ⊔ stringPart N a k := by
  refine le_antisymm (iSup₂_le fun j h => ?_)
    (sup_le (iSup₂_le fun j h => le_iSup₂_of_le j (by omega) le_rfl)
      (le_iSup₂_of_le k k.lt_succ_self le_rfl))
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with lt|rfl
  · exact le_sup_of_le_left (le_iSup₂_of_le j lt le_rfl)
  · exact le_sup_right

lemma nil_arrays (nil : IsNilpotent N) (hd : Fintype.card n ≤ d) :
    N^d = 0 :=
  pow_eq_zero_of_le hd (Groups.isNilpotent_iff_pow_card.mp nil)

lemma all_strings (z : N^d = 0) (a : ℤ) : strings N a d = mw N a := by
  rw [mwString]
  refine le_antisymm (iSup₂_le fun j _ => le_iSup _ j) (iSup_le fun j => ?_)
  rcases lt_or_ge j d with h|h
  · exact le_iSup₂_of_le j h le_rfl
  · rw [stringPart,pow_eq_zero_of_le h z]
    simp

lemma strings_bot (z : N^d = 0) {a : ℤ} (h : a ≤ -(d:ℤ)) : mw N a = ⊥ := by
  rw [← all_strings z]
  refine bot_unique (iSup₂_le fun j hj => ?_)
  rintro x ⟨_,q⟩
  change _ *ᵥ _ = 0 at q
  rwa [show (a+j+1).toNat = 0 by omega, pow_zero,one_mulVec] at q

lemma strings_top (z : N^d = 0) {a : ℤ} (h : (d:ℤ) ≤ a) : mw N a = ⊤ := by
  refine top_unique (fun x _ => ?_)
  rw [← one_mulVec x, ← pow_zero N]
  refine mem_mw (k := d) (by omega) ?_
  rw [pow_succ,z,zero_mul,zero_mulVec]

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
