module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class SolarGrouping (R : Arith) [HaveSun] [Full R] : Prop extends SystemGrouping R where
  res_canSun {u v : R.Place} (h : v.SectorOf u) {A} (x : R.generic A) :
    u.res v (u.canSun x) = v.canSun x

class HaveSolarGrouping : Prop where
  groups (R : Arith) [HaveSun] [Full R] [GroupingKit R] : SolarGrouping R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

