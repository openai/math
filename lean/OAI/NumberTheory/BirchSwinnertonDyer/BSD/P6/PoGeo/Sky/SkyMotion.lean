module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.MotionOne
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower.FlowerThread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.SkyAccessor

/-!
# Parallel Sky basis
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

namespace Sky

variable {L : Latch} {n : ℕ} {F : Flower L (2*n)}
  {t : Tip L.U} {a : Arc t.base L.one}

variable (S : Sky F t a)

theorem eval_motion (A : Type) [Field A] [CharZero A] {z z' : L.U}
    (p : Arc t.base z) (q : Arc z z') (v) :
    F.threaded.motionQ A q ((S.basis A p).eval v) =
      (S.basis A (p.trans q)).eval v := by
  apply S.laws.eval_motion

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
