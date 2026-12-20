module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs

/-! # Dimension of coherent H¹ of an abelian variety -/

@[expose] public section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

class AVUpper : Prop where
  bound {k : Type} [Field k] {A : AGp (Sp k)} (hA : A.AbVar) (x : A.alg.X) :
    A.alg.X.𝒪.self.h A.alg.π 1 ≤ A.alg.π.rdim x

class AVLower : Prop where
  bound {k : Type} [Field k] {A : AGp (Sp k)} (hA : A.AbVar) (x : A.alg.X) :
    A.alg.π.rdim x ≤ A.alg.X.𝒪.self.h A.alg.π 1

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
