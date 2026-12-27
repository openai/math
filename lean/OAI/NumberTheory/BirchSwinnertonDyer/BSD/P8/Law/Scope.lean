module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Big
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Often
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Kills
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CrossPolar
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ResidualImageAPI

/-!
# Applicability to elliptic curves
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set


theorem elliptic_hypotheses (A : AV ℚ) (ha : A.spec.dim = 1) :
    (∃ P, AutoDual A.spec P ∧ P.IsPolarization (-𝟙 A.spec)) ∧
    (NonCM A.spec → ∀ᶠ ℓ in cofinite,
      ∀ P, AutoDual A.spec P → Hypotheses A.spec ℓ P) := by
  have hd := A.spec_dim.symm.trans ha
  obtain ⟨P,h⟩ := EC.exists_seal ⟨A, hd⟩
  constructor
  · refine ⟨P.spec, autoDual_spec.mpr ⟨h.dual,h.symmetric⟩,
      (P.spec_isPolarization_linear (-𝟙 A.toGS) P.linear_isAdjoint).mpr ?_⟩
    simpa using h.polar
  intro hnc
  let X := (A.bc (algebraMap ℚ (AlgebraicClosure ℚ))).toGS
  have hm (f : End X) : ∃ m : ℤ, f = m • 1 := by
    obtain ⟨m,e⟩ := hnc f.spec
    exact ⟨m, (Points.homEquiv X X).symm.injective e⟩
  filter_upwards [often_odd, A.eventually_componentUnit, often_clean A,
    A.eventually_surjective_ρₙ hd hm] with p hp hc hs hg Q hQ
  exact ⟨A.spec_isAV, by omega, hQ, hp, (A.spec_componentUnit_iff _).mpr hc,
    (shaClean_spec ..).mpr hs,
    fullImage_of_isometries (by omega) h.dual h.symmetric (fun L _ => hg L)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
