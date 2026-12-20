module

public import OAI.ArithmeticGeometry.FunctionField.BirchSwinnertonDyer
import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.BirchSwinnertonDyer
import OAI.AlgebraicGeometry.FunctionFieldBSD.Assembly.BirchSwinnertonDyer

public section

namespace OAI.ArithmeticGeometry.FunctionField

open OAI.AlgebraicGeometry.FunctionFieldBSD

theorem birch_swinnerton_dyer : Birch :=
  @StatementComparison.birch
    StatementComparison.LocalSetup.functionBSD
    ProperHeights.functionBSD
    TheoremA.functionBSD

end OAI.ArithmeticGeometry.FunctionField
