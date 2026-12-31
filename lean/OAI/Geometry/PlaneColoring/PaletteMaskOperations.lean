module

/-! Small word operations for masks in finite certificates. -/

@[expose] public section

namespace OAI.Geometry.PlaneColoring

/-- Population count on six bits. -/
def maskCount (m : BitVec 6) : BitVec 3 :=
  let a := (0#1 ++ m.extractLsb' 0 1) +
           (0#1 ++ m.extractLsb' 1 1) + (0#1 ++ m.extractLsb' 2 1)
  let b := (0#1 ++ m.extractLsb' 3 1) +
           (0#1 ++ m.extractLsb' 4 1) + (0#1 ++ m.extractLsb' 5 1)
  (0#1 ++ a) + (0#1 ++ b)

/-- Singleton bit on indices < 6, zero otherwise. -/
def maskOne (i : BitVec 3) : BitVec 6 := 1#6 <<< i

end OAI.Geometry.PlaneColoring
