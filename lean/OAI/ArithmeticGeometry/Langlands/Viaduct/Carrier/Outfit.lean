module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Shipment
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.LevelScalar

/-!
# Rig for base arithmetic
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.Valid] [B.R.NeutralTensor]

structure Rig (B : Base) [B.Valid] [B.R.NeutralTensor] where
  S : Scalar B.R
  store {X : B.R.N} (x : (B.R.ofN X).Cut) :
    (B.D.sub.mem (X := X) x ↔ S.Has x)
  valid : B.P.Valid
  ships : Shipping S B.P (1/50)

class Outfit : Prop where
  issued (B : Base) [B.Valid] [B.R.NeutralTensor] : Nonempty (Rig B)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
