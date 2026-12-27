module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower.FlowerThread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Woven.Tread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CyclTwo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tangent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.SkyAccessor

/-!
# Tangent Galois compatibility
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

namespace Sky

variable {L : Latch} {n : ℕ} {F : Flower L (2*n)}
  {t : Tip L.U} {a : Arc t.base L.one}

variable (S : Sky F t a)

theorem eval_gal (g : L.G) (v) :
    (S.basis ℚ_[2] (.refl _)).eval (extendMat ℚ_[2] (S.seed.gal g) *ᵥ v) =
      cycl₂ g.val ^ n • F.woven.tread L.webBase ℚ_[2] (L.tangent t g)
        ((S.basis ℚ_[2] (.refl _)).eval v) := by
  apply S.laws.eval_gal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
