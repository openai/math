module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Yaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LocalData

/-! Binding a word pencil to ambient yaw operators. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED

open Spindle
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X : C}

variable [Division] {w : Tree}

/-- Unary yaw: the image of the down-step pencil, into width-zero squared,
is the graph of the yaw operator. Characterized via the two legs.
We also keep invertibility of the first leg everywhere. -/
structure Pitch (y : Yaw X) (A : Diagram w.channel C)
    (i : IsoA (A 0) (w.eval X)) : Prop where
  mask (n : Channel w) (hn : n ≠ 0) (W) :
    (i₀ A W (fun j => n j)).IsIso
  slope (n : Channel w) (hn : n ≠ 0) (W)
      (e : W + twice (fun j => (n j : GaussRat)) = 0) :
    let f := ((IsoA.ofEq (congrArg A e)).trans i).hom
    i₀ A W (fun j => n j) ≫ₐ f ≫ₐ y.y w n = i₁ A W (fun j => n j) ≫ₐ f

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
