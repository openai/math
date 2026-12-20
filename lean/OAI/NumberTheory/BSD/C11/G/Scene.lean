module
public import OAI.NumberTheory.BSD.C11.G.Frames
public import OAI.NumberTheory.BSD.C11.G.Broadcast
public import OAI.NumberTheory.BSD.C11.G.Plane
public import OAI.NumberTheory.BSD.C11.Script.QWindows
public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs

/-! # Initial and final frames for energy transfer -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open ShaFiniteness Stage Palette.Window

variable {C : Stage} [C.Full] {W : C.Obj}
variable {J : Type} [Fintype J]

/-- Initial frames around a prescribed number of copies. -/
structure Seed (b : Wiring) (r : ℕ) (D : QColumn (J × Fin 2) W) where
  R : (Palette.sheets W).Domain
  h : R ≤ D.domain
  f : Frames b R (C.copies (Fin r) W)
  valid (x) : f.Valid (full R (Sheet.copies W (Fin r)))
    ((D.chart.windows h).probe (broadcast J x))
  zero (i j x) : ((D.copies (b.I i j)).probe (broadcast J x)).d (f.mark i j) = 0

/-- Final frames on a window of the same mass. -/
structure Scene (b : Wiring) (r : ℕ) (D : QColumn (J × Fin 2) W) (flip : Bool) where
  R : (Palette.sheets W).Domain
  h : R ≤ D.domain
  Y : C.Obj
  vol : Y.vol = r
  y : R.Win Y
  f : Frames b R Y
  valid (x) : f.Valid y ((D.chart.windows h).probe (broadcast J x))
  zero (i j) :
    ((D.copies (b.I i j)).probe (broadcast J (Plane.transverse flip i j))).d (f.mark i j) = 0

/-- Score label on a scene. -/
@[expose]
def Scene.Scored {b : Wiring} {r : ℕ} {D : QColumn (J × Fin 2) W} {flip : Bool}
    (s : Scene b r D flip) {Ω : Type} [MeasurableSpace Ω]
    (z : Label s.Y.Cut Ω) (g : Ω → Plane) : Prop :=
  ∀ x, (((D.chart.windows s.h).probe (broadcast J x)).d s.y.expr).Resolved z
    (fun ω => (g ω).quad x)

end OAI.NumberTheory.BSD.C11.G
