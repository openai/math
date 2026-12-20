module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVFamily

public section

open OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

instance [UVBC] [AGp.RigidTheory] [AVLower] : UVExists where
  nonempty a := a.nonempty_uve (FFree.pid _)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
