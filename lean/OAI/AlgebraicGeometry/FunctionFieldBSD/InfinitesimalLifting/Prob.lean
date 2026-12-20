module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Cube
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Obstruction

/-! # Single and cubic embedding problems. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open Cb SFT

namespace Prob

variable {B A k : Type} [CommRing B] [CommRing A] [Field k] [IsLocalRing B]
    {s : Step B A k} {X : SchFT A} {Y : SchFT B}

variable [Smooth X.π] [Smooth Y.π] {i : X.X ⟶ Y.X} [IsClosedImmersion i]
    (e : i ≫ Y.π = X.π ≫ Sp.map s.q) (G : AGp (Sp k))
    (a : Cart (Sp.map s.r) G.alg X) (m : sq X ⟶ X)

@[implicit_reducible] def one : Emb s where
  X := X
  Y := Y
  Z := G.alg
  i := i
  sq := e
  red := a

@[implicit_reducible] def three : Emb s where
  X := sq X
  Y := cube Y
  Z := sq G.alg
  i := graph e m
  sq := graph_over e m
  red := a.prod a

end Prob
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
