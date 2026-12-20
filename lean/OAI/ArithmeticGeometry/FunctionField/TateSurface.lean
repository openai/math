module

public import OAI.ArithmeticGeometry.FunctionField.TateForDivisors
import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.TateForDivisors
import OAI.AlgebraicGeometry.FunctionFieldBSD.Assembly.TateSurface

public section

namespace OAI.ArithmeticGeometry.FunctionField

open OAI.AlgebraicGeometry.FunctionFieldBSD

theorem tate_divisors_surface : Surface :=
  StatementComparison.TateForDivisors.surface Mu.FinishSurface.functionBSD.theoremB

end OAI.ArithmeticGeometry.FunctionField
