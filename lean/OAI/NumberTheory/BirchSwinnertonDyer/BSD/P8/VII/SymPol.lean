module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BiPrimitive

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSD.Common CategoryTheory

variable {K : Type} [Field K]

/-- Polarization induced by a symmetric ample line bundle. -/
structure SymPol (A : AV K) where
  φ : A.Hom A.dual
  L : LineBundle A.space
  polarization : AV.IsPolarization φ
  ample : L.IsAmpleClosed
  symmetric : (-𝟙 A.toGS).space.pullCls L.cl = L.cl
  cross : A.crossCls L.cl =
    (Sch.prodLift (Sch.prodFst ..) (Sch.prodSnd .. ≫ φ.space)).pullCls A.poincare.line.cl

/-- Degree (used in characteristic zero). -/
def SymPol.degree {A : AV K} (p : SymPol A) : ℕ :=
  Nat.card (p.φ.app (algebraMap K (AlgebraicClosure K))).ker

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
