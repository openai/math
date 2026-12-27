module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.ToV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.RealizationMark

/-!
# A marked realization locally

The maps and cocycles in a local realization of a 1-motive.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix

namespace BSD.Common.OneMotive

open P4

variable {Y : GS ℚ} [Y.IsSemiAV] {a : Shape} (M : OneMotive Y a) (p ℓ : Nat.Primes)

lemma ι_atPrimeV (x : (Y.cof.atPrime p ℓ).V) : M.ι.atPrimeV p ℓ x = M.incl x := by
  rw [Coeff.Hom.atPrimeV_apply, ι_matrix, castInt_inclMat, mulVec_inclMat]

lemma π_atPrimeV (x : (M.cof.atPrime p ℓ).V) : M.π.atPrimeV p ℓ x = M.proj x := by
  rw [Coeff.Hom.atPrimeV_apply, π_matrix, castInt_projMat, mulVec_projMat]

lemma injective_ι_atPrimeV : Function.Injective (M.ι.atPrimeV p ℓ).hom :=
  fun x y h => M.incl_injective (by simpa -index only [ι_atPrimeV] using h)

lemma exact_atPrimeV : Function.Exact (M.ι.atPrimeV p ℓ).hom (M.π.atPrimeV p ℓ).hom := by
  intro x
  change _ ↔ ∃ y, _
  simp -index only [π_atPrimeV, ι_atPrimeV]
  exact M.exact_incl_proj x

lemma surjective_π_atPrimeV : Function.Surjective (M.π.atPrimeV p ℓ).hom :=
  fun x => ⟨M.lift x, by rw [π_atPrimeV, proj_lift]⟩

lemma π_atPrimeV_mark (i : a) :
    M.π.atPrimeV p ℓ (Pi.single (M.right i) 1) = Pi.single i 1 := by
  rw [π_atPrimeV]
  exact M.proj_single_right i _

lemma atPrimeV_zero : M.ι.atPrimeV p ℓ ≫ M.π.atPrimeV p ℓ = 0 := by
  rw [← Coeff.comp_atPrimeV, ι_π, Coeff.zero_atPrimeV]

/-- The integral cocycle at a mark. -/
def markCocycle (i : a) (g : GalAbs ℚ_[p]) : (Y.cof.atPrime p ℓ).toCRep :=
  M.diff ℓ (Pi.single (M.right i) 1) ((ratPlace p).loc g)

lemma mark_shift (i : a) (g : GalAbs ℚ_[p]) :
    (M.cof.atPrime p ℓ).toCRep.ρ g (Pi.single (M.right i) 1) - Pi.single (M.right i) 1
      = M.incl (M.markCocycle p ℓ i g) :=
  (M.incl_diff ..).symm

lemma isKummerLoc_mark (i : a) :
    Y.IsKummerLoc ℓ (L := ℚ_[p]) (ratPlace p).prolong (Y.extend ℚ ℚ_[p] (M.point i))
      (fun g => Y.tateCofEquiv ℓ (M.markCocycle p ℓ i g)) := by
  obtain ⟨t, h0, hs, h⟩ := M.diff_single_isKummer ℓ i
  let f : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] := (ratPlace p).prolong
  refine ⟨fun n => Y.mapPts f (t n), ?_, ?_, ?_⟩
  · dsimp only
    rw [h0, GS.mapPts_extend, GS.extend_extend]
  · intro n
    dsimp only
    erw [← map_nsmul, hs]
  · intro g n
    erw [h, map_sub, GS.mapPts_galRestrict]
    rfl

def markCocycleV (i : a) (g : GalAbs ℚ_[p]) : (Y.cof.atPrime p ℓ).V :=
  fun j => M.markCocycle p ℓ i g j

lemma mark_shiftV (i : a) (g : GalAbs ℚ_[p]) :
    (M.cof.atPrime p ℓ).V.ρ g (Pi.single (M.right i) 1) - Pi.single (M.right i) 1
      = M.ι.atPrimeV p ℓ (M.markCocycleV p ℓ i g) := by
  let f := algebraMap ℤ_[ℓ] ℚ_[ℓ]
  rw [ι_atPrimeV]
  change (((M.cof.atPrime p ℓ).act g).map f *ᵥ _ : M.shape → ℚ_[ℓ]) - _
    = M.incl (f ∘ M.markCocycle p ℓ i g)
  rw [← map_incl, ← mark_shift]
  change _ = f ∘ ((M.cof.atPrime p ℓ).act g *ᵥ _ - _ : M.shape → ℤ_[ℓ])
  rw [mulVec_single_one, mulVec_single_one]
  ext j
  rw [Function.comp_apply, Pi.sub_apply, Pi.sub_apply, map_sub, Pi.single_apply, Pi.single_apply]
  split
  · rw [map_one]; rfl
  · rw [map_zero]; rfl

end BSD.Common.OneMotive

end OAI.NumberTheory.BirchSwinnertonDyer
