module

public import OAI.NumberTheory.Transcendence.Deep.Et.EtO
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

/-!
# Additive group acyclicity
-/

@[expose] public section
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

class QCEt : Prop where
  vanish (X : Scheme.{0}) [IsAffine X] {i : ℤ} (hi : 0 < i) :
    Subsingleton ((EtO X).toAbSh.H i)

end OAI.AlgebraicGeometry.FunctionFieldBSD
