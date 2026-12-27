module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRExpansion

/-!
# Expansion for a geometric map with Gaussian sign

This is the sign argument of `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/Melody.lean` in a general form, also used
for the CM calibration.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap

open Common Hodge

lemma expansion_i {A B : Coeff} (f : GeoMap A B)
    (plus : ∀ g : GalAbs ℚ, g iQbar = iQbar → f.conj g = f.matrix)
    (minus : ∀ g : GalAbs ℚ, g iQbar ≠ iQbar → f.conj g = -f.matrix)
    {p : Nat.Primes} (x : DR (base p) (A.localRep p).V) :
    ∃ y : DR (base p) (B.localRep p).V,
      f.DRFormula x (fun _ : Unit => iQbar) (fun _ => y) := by
  have ii : iQbar * -iQbar = 1 := by rw [mul_neg, ← pow_two, iQbar_sq, neg_neg]
  let t := emb p (-iQbar) • f.atConj x 1
  have bent (g : GalAbs ℚ) : f.atConj x g = emb p (g iQbar) • t := by
    unfold t
    rw [smul_smul, ← map_mul]
    apply Periods.col_injective p B.ι
    rw [map_smul, atConj, atConj, col_conjV, col_conjV, conj_one]
    by_cases h : g iQbar = iQbar
    · rw [plus _ h, h, ii, map_one, one_smul]
    · have e : g iQbar = -iQbar :=
        (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, iQbar_sq]; simp)).resolve_left h
      rw [minus _ h, e, neg_mul, ii]
      simp [Matrix.neg_mulVec]
  have ht : t ∈ DR.space (base p) (B.localRep p).V := by
    refine (mem_DR ..).mpr fun k => ?_
    calc
      _ = emb p ((ratPlace p).loc k (-iQbar)) • f.atConj x ((ratPlace p).loc k) := by
        unfold t
        rw [Periods.gal_smul, smul_emb, gal_conj, mul_one]
        rfl
      _ = t := by
        rw [bent, smul_smul, ← map_mul, ← map_mul,
          show -iQbar * iQbar = 1 from (mul_comm ..).trans ii,
          map_one, map_one, one_smul]
  refine ⟨⟨_, ht⟩, (f.DRFormula_iff_periods ..).mpr (fun g => ?_)⟩
  rw [Fintype.sum_unique]
  exact bent g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
