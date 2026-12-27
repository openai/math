module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.SkyAccessor

/-!
# Volume column
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

namespace Sky

variable {L : Latch} {n : ℕ} {F : Flower L (2*n)}
  {t : Tip L.U} {a : Arc t.base L.one}

variable (S : Sky F t a)

theorem eval_omega {z : L.U} (p : Arc t.base z) :
    (S.basis ℂ p).eval (S.omega ⟨z,p⟩) = (F.spec_good z).volClass := by
  exact S.laws.eval_omega p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
