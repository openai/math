module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Garden
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.AntiBasis

/-!
# Data for a Sky
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

/-- A seed on the punctured line and field-coefficient coordinates
on anti Betti in every fiber, marked by paths. -/
structure SkyData {L : Latch} {n : ℕ} (F : Flower L (2*n))
    (t : Tip L.U) (a : Arc t.base L.one) where
  pos : 0 < n
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  seed : Seed L t a ι
  basis (A : Type) [Field A] [CharZero A] {z : L.U} (p : Arc t.base z) :
    AntiBasis A ι (bPull (F.deck.pt (L.minus.atPoint z)).hom.continuous A)
  eval_coeff {A K : Type} [Field A] [CharZero A] [Field K] [CharZero K]
      {z : L.U} (p : Arc t.base z) (c : A →+ K) (v) :
    bCoeff _ c ((basis A p).eval v) = (basis K p).eval (c ∘ v)
  eval_deg (A : Type) [Field A] [CharZero A] {z : L.U} (p : Arc t.base z) (v) :
    (Betti (F.Y.pt (L.minus.atPoint z)) A).Deg (↑(2*n : ℕ)) ((basis A p).eval v)
  eval_M (A : Type) [Field A] [CharZero A] (g : Loop t.base)
      {z : L.U} (p : Arc t.base z) (v) :
    (basis A p).eval (extendMat A (seed.M g) *ᵥ v) =
      (basis A (g⁻¹ • p)).eval v
  omega : Univ t.base → ι → ℂ
  top (x) : seed.F x n = ℂ ∙ omega x

attribute [instance] SkyData.finite SkyData.dec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
