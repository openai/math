module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Offdiag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.DiagonalImpl

/-!
# Local compatibility for the sample seeds

The comparison on the diagonal, `ℓ=p`. Besides the factor, deliver
the finer information of `EllKit` needed for the slope computation.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Common Common.Hodge

/-- Local compatibility, finer version. -/
theorem Common.EC.ellKit (E : EC ℚ) (p : Nat.Primes) :
    EllKit p (fun ℓ => (E.cof.atPrime p ℓ).V) := by
  exact E.ellKitProof p

namespace P6.SampleSeed

variable (Y : SampleSeed) (p : Nat.Primes)

/-- Local compatibility on the diagonal. -/
theorem diagonal :
    (Cris.phi (base p) (Y.coeff.atPrime p p).V).charpoly =
    (Y.eulerQ p).map (algebraMap ℚ ℚ_[p]) := by
  exact Y.diagonalProof p

open CategoryTheory

/-- Factor of the shifted local representation. -/
lemma det_diagonal (W : CRep ℚ_[p] (Gp p)) (n : ℤ)
    (e : W ≅ (Y.coeff.atPrime p p).V.tateTwist p n) :
    LinearMap.det (1 - Cris.phi (base p) W) = (Y.pFactor p n : ℚ_[p]) := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  rw [map_pFactor, ← Y.diagonal, eval_charpoly_reverse _ (zpow_ne_zero _ hp)]
  let V := (Y.coeff.atPrime p p).V
  let j : Cris (base p) V ≃ₗ[ℚ_[p]] Cris (base p) W :=
    (Cris.twist (base p) V n).trans (D.mapIso .cris (base p) e.symm)
  have hj (x) :
      Cris.phi (base p) W (j x) = (p : ℚ_[p]) ^ (-n) • j (Cris.phi (base p) V x) := by
    change Cris.map (base p) e.inv (Cris.phi (base p) _ (Cris.twist (base p) V n x)) = _
    rw [Cris.phi_twist, LinearMap.map_smul_of_tower]
    rfl
  rw [← LinearMap.det_conj _ j]
  congr 1
  ext x : 1
  obtain ⟨x,rfl⟩ := j.surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    j.symm_apply_apply]
  change j x - _ = j (x - (p : ℚ_[p]) ^ (-n) • _)
  rw [hj, map_sub, map_smul]

lemma det_obj_diagonal (n : ℕ) :
    LinearMap.det (1 - Cris.phi (base p) ((Y.obj n).atPrime p p).V) =
    (Y.δ n p : ℚ_[p]) :=
  Y.det_diagonal p _ n (Y.coeff.shiftIso n p p)

end P6.SampleSeed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
