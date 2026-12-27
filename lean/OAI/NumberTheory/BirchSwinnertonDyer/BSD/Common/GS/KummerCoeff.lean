module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Travel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BoundedAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateIso

/-!
# Lie comparison for the absolute coefficient

We transport the identification of tangents to the local coefficient
on a semiabelian variety over ℚ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSD.Common

open P4 Hodge

namespace GS

variable (Y : GS ℚ) [Y.IsSemiAV] (p : Nat.Primes)

section
variable (X : Coeff) (e : (X.matRep p).toCRep ≅ Y.TpRep p)

/- Base change of the given comparison of representations; cf.
`tpCofIsoOver`, `vpCofIsoOver` for the Betti realization. -/
section
variable {L : Type} [Field L] [CharZero L] (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L)

def atTpOver :
    ((X.matRep p).res (GalAbs.restrict i)).toCRep ≅ (Y.bc (algebraMap ℚ L)).TpRep p :=
  (CRep.resFunctor (GalAbs.restrict i)).mapIso e ≪≫ Y.resTpRep p i

def atVpOver :
    ((X.matRep p).res (GalAbs.restrict i)).V ≅ (Y.bc (algebraMap ℚ L)).VpRep p :=
  OneMotive.extendIso _ (Y.atTpOver p X e i)

lemma atVpOver_coe (x : X.ι → ℤ_[p]) :
    (Y.atVpOver p X e i).hom (fun j => x j) =
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Y.atTpOver p X e i).hom x :=
  OneMotive.extendIso_hom _ _ _

end

def atTp : (X.localRep p).toCRep ≅ (Y.bc (algebraMap ℚ ℚ_[p])).TpRep p :=
  Y.atTpOver p X e (L := ℚ_[p]) (ratPlace p).prolong

def atVp : (X.localRep p).V ≅ (Y.bc (algebraMap ℚ ℚ_[p])).VpRep p :=
  Y.atVpOver p X e (L := ℚ_[p]) (ratPlace p).prolong

include Y e

/-- Transport to any coefficient presentation, given its comparison at p. -/
def atChart :
    Tangent (base p) (X.localRep p).V ≃ₗ[ℚ_[p]] Y.LieOver ℚ_[p] :=
  (Tangent.mapIso (base p) (Y.atVp p X e)).trans
    ((Y.bc (algebraMap ℚ ℚ_[p])).lieChart (base p))

theorem at_noCrisFixed : NoCrisFixed (base p) (X.localRep p).V :=
  (lieComparison (base p) _).noCrisFixed.iso (Y.atVp p X e).symm

theorem at_isDR : IsDR (base p) (X.localRep p).V :=
  (lieComparison (base p) _).isDR.iso (Y.atVp p X e).symm

theorem at_isPotST : IsPotST (base p) (X.localRep p).V :=
  (lieComparison (base p) _).isPotST.iso (Y.atVp p X e).symm

private theorem at_convert (v : (X.localRep p).toCRep) :
    (Y.atVp p X e).inv ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Y.atTp p X e).hom v)
      = (fun i => (v i : ℚ_[p])) := by
  have h := Y.atVpOver_coe p X e (L := ℚ_[p]) (ratPlace p).prolong v
  change (Y.atVp p X e).hom _ =
    (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Y.atTp p X e).hom v at h
  rw [← h]
  rw [← LinearMap.comp_apply, ← CRep.hom_comp, Iso.hom_inv_id]; rfl

/-- Primitive logarithm for a cocycle in coefficient coordinates. -/
theorem at_hasLog (x : Y.boundedOver ℚ_[p]) (z : Gp p → (X.localRep p).toCRep)
    (hz : Y.IsKummerLoc p (L := ℚ_[p]) (ratPlace p).prolong x.val
      (fun σ => e.hom (z σ))) :
    HasLog (base p) (X.localRep p).V (fun σ i => z σ i)
      ((Y.atChart p X e).symm (Y.padicLogOver ℚ_[p] x)) := by
  have h := ((Y.bc (algebraMap ℚ ℚ_[p])).hasLog (base p) x
    (fun σ => (Y.atTp p X e).hom (z σ)) hz).map (Y.atVp p X e).inv
  simp -index only [at_convert] at h
  exact h

/-- Semistable-period primitive for general point. -/
theorem at_hasPrimitive_st (x : Y.pts ℚ_[p]) (z : Gp p → (X.localRep p).toCRep)
    (hz : Y.IsKummerLoc p (L := ℚ_[p]) (ratPlace p).prolong x
      (fun σ => e.hom (z σ))) :
    HasPrimitive .st (base p) (X.localRep p).V (fun σ i => z σ i) := by
  have h := ((lieComparison (base p) (Y.bc (algebraMap ℚ ℚ_[p]))).hasPrimitive_st x
    (fun σ => (Y.atTp p X e).hom (z σ)) hz).map (Y.atVp p X e).inv
  simp -index only [at_convert] at h
  exact h

end

/-- Specializing `atChart` via Betti realization. -/
def cofLieChart :
    Tangent (base p) (Y.cof.localRep p).V ≃ₗ[ℚ_[p]] Y.LieOver ℚ_[p] :=
  (Tangent.mapIso (base p) (Y.vpCofIsoAt p p)).trans
    ((Y.bc (algebraMap ℚ ℚ_[p])).lieChart (base p))

theorem cof_noCrisFixed : NoCrisFixed (base p) (Y.cof.localRep p).V :=
  Y.at_noCrisFixed p Y.cof (Y.tpCofIso p)

theorem cof_isDR : IsDR (base p) (Y.cof.localRep p).V :=
  Y.at_isDR p Y.cof (Y.tpCofIso p)

theorem cof_isPotST : IsPotST (base p) (Y.cof.localRep p).V :=
  Y.at_isPotST p Y.cof (Y.tpCofIso p)

theorem cof_hasLog (x : Y.boundedOver ℚ_[p]) (z : Gp p → (Y.cof.localRep p).toCRep)
    (hz : Y.IsKummerLoc p (L := ℚ_[p]) (ratPlace p).prolong x.val
      (fun σ => Y.tateCofEquiv p (z σ))) :
    HasLog (base p) (Y.cof.localRep p).V (fun σ i => z σ i)
      ((Y.cofLieChart p).symm (Y.padicLogOver ℚ_[p] x)) :=
  Y.at_hasLog p Y.cof (Y.tpCofIso p) x z hz

theorem cof_hasPrimitive_st (x : Y.pts ℚ_[p]) (z : Gp p → (Y.cof.localRep p).toCRep)
    (hz : Y.IsKummerLoc p (L := ℚ_[p]) (ratPlace p).prolong x
      (fun σ => Y.tateCofEquiv p (z σ))) :
    HasPrimitive .st (base p) (Y.cof.localRep p).V (fun σ i => z σ i) :=
  Y.at_hasPrimitive_st p Y.cof (Y.tpCofIso p) x z hz

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
