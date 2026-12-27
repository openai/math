module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACStock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACMatching
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACRefinements
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral.Spectral


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open CategoryTheory

structure Solution {w} (A : Stock w) : Prop where
  -- Background for the constants and recovery statements.
  artin : Artin.Holomorphy ∧ Artin.OrderSpec
  energy (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    Spectral.Formula w K
  thresholds : HasThresholds w
  kernels : Spectral.Kernels
  -- More properties of the section system.
  sharp : Sharp w A.W
  /-- Joint lengths agree with counting in the ordinary model, uniformly
  in the choice of free ultrafilter on the factorial terms. -/
  jets (u : Ultrafilter ℕ) : u.toFilter ≤ Filter.atTop → Ordinary.Laws u w A.jets
  entropy : EntropyLaw A.jets
  sensors : SensorClosure A
  localValues : LocalValues w A.W
  -- Its cohomology theory.
  cohomology :
    ∃ (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms)
      (R : Cohomology A.C),
      RiemannRoch w A.W R ∧
      Refinements w R ∧
      Categorifies R ∧
      MatchingFormulas w R ∧
      Spectral.Zeta w R ∧
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
        Spectral.Recovery w R K ∧ Spectral.Isolation w R K

def Theorem : Prop :=
  ∃ (w : Weights) (A : Stock w), Solution A

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
