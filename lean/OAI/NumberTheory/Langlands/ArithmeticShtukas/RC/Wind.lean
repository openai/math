module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Blow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProvisionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompassAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ThawAPI

/-!
Comparison and despecialization inputs imply the rich simulation setup.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
open ArithmeticIntersections Arith Law

theorem wind [PowerAPI] [ProvisionAPI] [CompassAPI] [ThawAPI]
    [Map.SpecAPI] [NarrowAPI] [JoinAPI] [AttainAPI] [ModelAPI] : WindAPI where
  round R _ :=
    blow R (CompassAPI.comparison R) (Rich.hasSeed R)
      (Rich.batteryRich R) (Rich.compresses_nG R) ThawAPI.reflects
  escaped _ _ _ _ _ _ _ _ l := CompassAPI.escaped l

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
