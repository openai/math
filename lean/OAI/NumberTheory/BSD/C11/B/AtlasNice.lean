module
public import OAI.NumberTheory.BSD.C11.B.Atlas
public import OAI.NumberTheory.BSD.C09.Chart.SheetTensor
public import OAI.NumberTheory.BSD.C09.Quaternion.Schur

/-! # Spectator laws for atlas pressures -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Atlas
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open MeasureTheory

variable {G : Stage} [G.Tensor] [G.Full]
variable {X : G.Obj} {ι : Type} (A : Atlas X ι)

abbrev spectSheet (w v : Word X ι) (s : Sheet w.obj) : Sheet (w.add v).obj :=
  s.tens (.one v.obj) (.refl _)

abbrev spectCut (w v : Word X ι) (s : Sheet w.obj) (a : s.obj.Cut) :
    (spectSheet w v s).obj.Cut :=
  a ⊗ₛ (⊤ : v.obj.Cut)

structure Horizontal : Prop extends A.Base where
  spectW (w v : Word X ι) (s : Sheet w.obj)
      (x : QCol w.axis) (y : QCol v.axis) (t : ℝ) (p : Penalty s.obj.Cut) :
    (∀ a ∈ p, ((A.col w).d s).reg a) →
    A.W (w.add v) (spectSheet w v s) (Matrix.fromRows x y) t (p.push (spectCut w v s)) =
      ∫ u, A.W w s x (t + u) p ∂(A.bLaw v y ⊥ ⊤).μ

structure Nice : Prop extends A.Horizontal where
  spectPressure (w v : Word X ι) (s : Sheet w.obj)
      (Y : QHerm w.axis) (h : 0 ≤ Y) (t : ℝ) (p : Penalty s.obj.Cut) :
    (∀ a ∈ p, ((A.col w).d s).reg a) →
    (((A.col (w.add v)).d (spectSheet w v s)).scalar (Y.block 0 0)
      (QHerm.block_zero_nonneg.mpr ⟨h, le_rfl⟩)).pressure t (p.push (spectCut w v s)) =
      (((A.col w).d s).scalar Y h).pressure t p * v.obj.vol

end OAI.NumberTheory.BSD.C11.Atlas
