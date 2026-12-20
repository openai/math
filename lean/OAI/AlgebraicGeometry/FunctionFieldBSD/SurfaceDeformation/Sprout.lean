module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Gauge

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {X S T Y : Scheme.{0}}

/-- Dilation. Scheme Y over T obtained from X → S by base change along
r : T → S and adjoining a section y such that δ·y = x.
Here x a section of L on X and δ a gauge on T.
-/
structure Sprout (L : X.Line) (x : X.Raw) (s : X ⟶ S) (r : T ⟶ S) (δ : Gauge T)
    (f : Y ⟶ X) (b : Y ⟶ T) (y : Y.Raw) : Prop where
  w : f ≫ s = b ≫ r
  eq : f.rawMap x = b.rawMap δ.t * y
  reg : (f.lineMap L / b.lineMap δ.L).Reg y
  ext {Z} {a a' : Z ⟶ Y} :
    a ≫ f = a' ≫ f → a ≫ b = a' ≫ b → a.rawMap y = a'.rawMap y → a = a'
  lift {Z} (a : Z ⟶ X) (c : Z ⟶ T) (u : Z.Raw)
    (w : a ≫ s = c ≫ r) (e : a.rawMap x = c.rawMap δ.t * u)
    (reg : (a.lineMap L / c.lineMap δ.L).Reg u) :
    ∃ g : Z ⟶ Y, g ≫ f = a ∧ g ≫ b = c ∧ g.rawMap y = u

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
