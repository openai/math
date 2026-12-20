module
public import OAI.NumberTheory.BSD.C05.TensorWall.Rat
public import OAI.NumberTheory.BSD.C05.TensorWall.Mark
public import OAI.NumberTheory.BSD.C05.Env.Ext

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.TensorWall
open C05

class ExtendGap : Prop where
  extend {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ Filter.atTop)
      {A B : Env} (e : A.Ext B u) (W : TensorWall ℚ A.C) :
    ∃ V : TensorWall ℝ B.C, Nonempty (W.Link e.F V.rat) ∧
      (W.Triangle → V.Triangle) ∧
      ∀ {M : MarkAlg}, W.Mark M A.scalars → Nonempty (V.Mark M B.scalars)

end OAI.NumberTheory.BSD.TensorWall
