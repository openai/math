module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Smooth ample sections and connectedness
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

/-- A regular hyperplane section with smooth nonempty zero scheme. -/
structure GoodCut {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Sp k)
    (L : X.Line) (s : X.Raw) : Prop where
  reg : L.Reg s
  regular (x : X) : IsRegular (s x)
  nonempty {Y : Scheme.{0}} {i : Y ⟶ X} (hi : i.IsHypersurface s) : Nonempty Y
  smooth {Y : Scheme.{0}} {i : Y ⟶ X} (hi : i.IsHypersurface s) : Smooth (i ≫ f)
  rdim {Y : Scheme.{0}} {i : Y ⟶ X} (hi : i.IsHypersurface s) (y : Y) :
    (i ≫ f).rdim y + 1 = f.rdim (i y)

class Bertini : Prop where
  connected {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Sp k)
    [IsProjective f] [Smooth f] [GeometricallyConnected f]
    (hd : 2 ≤ Order.krullDim X)
    {L : X.Line} (hL : L.IsAmple) {s : X.Raw} (hs : L.Reg s)
    (regular : ∀ x : X, IsRegular (s x))
    {Y : Scheme.{0}} {i : Y ⟶ X} (hi : i.IsHypersurface s) :
    GeometricallyConnected (i ≫ f)

  exists_goodCut {k : Type} [Field k] [Infinite k]
    {X : Scheme.{0}} {f : X ⟶ Sp k}
    [IsProjective f] [Smooth f] [GeometricallyConnected f]
    (hd : 1 ≤ Order.krullDim X)
    {L : X.Line} (hL : L.IsVeryAmple f) :
    ∃ s, GoodCut f L s

  pointed {k : Type} [Field k] [Infinite k]
    {X : Scheme.{0}} {f : X ⟶ Sp k}
    [IsProjective f] [Smooth f] [GeometricallyConnected f]
    (hd : 1 ≤ Order.krullDim X)
    {L : X.Line} (hL : L.IsVeryAmple f)
    {x : Sp k ⟶ X} (hx : x ≫ f = 𝟙 _)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ s, GoodCut f (L ^ n) s ∧
      ∃ y, y ≫ X.cutι s = x

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
