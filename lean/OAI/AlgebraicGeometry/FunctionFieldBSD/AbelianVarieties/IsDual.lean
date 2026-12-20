module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product


@[expose] public section

open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

abbrev Bi {S : Scheme.{0}} (A D : AGp S) : Type _ :=
  (A.prod D).alg.X.Pic

structure IsDual {k : Type} [Field k] (A D : AGp (Sp k)) (P : Bi A D) : Prop where
  left : A.AbVar
  right : D.AbVar
  rep : OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.RepresentsZero A.alg A.zeroHom D P

end OAI.NumberTheory.Transcendence.AGp
