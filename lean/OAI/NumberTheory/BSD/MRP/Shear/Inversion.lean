module
public import OAI.NumberTheory.BSD.MRP.Toll
public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs

/-! # Shear inversion interface -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness

/-- In a category with the catalyst property, cheap pair endomorphisms
have cheap inner inverses after enlargement, with uniform control. -/
class ShearInversion : Prop where
  inner {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {C : Stage} [C.Tensor] [C.TensorVol] [C.Strict] [C.TensorFlat] [Catalyst C]
        {ι : Type} [Finite ι] {B : Bank C ι} (T : Toll C ι) (x : B.End),
        T.bit ≤ δ → T.gauge x ≤ δ →
        ∃ (B' : Bank C ι) (e : Enlarge B B') (y : B'.End),
          e.push x * y * e.push x = e.push x ∧ T.gauge y ≤ ε

end OAI.NumberTheory.BSD.MRP
