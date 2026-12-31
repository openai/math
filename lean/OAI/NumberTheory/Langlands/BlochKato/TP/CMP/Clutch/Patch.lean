module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Pinch

/-! # Exact square on slot cohomology -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {R : Type} [Ring R]
variable {D : Type} [AddCommGroup D] [PartialOrder D]
  {F : Fabric R D}

/-- A bicartesian square on the indicated cohomology group. -/
structure Patch (F : Fabric R D) (A B C D' : Post D) (n : ℤ) : Prop where
  ab : Inc F A B
  ac : Inc F A C
  bd : Inc F B D'
  cd : Inc F C D'
  left (x) : ab.map.H n x = 0 → ac.map.H n x = 0 → x = 0
  mid (y z) : bd.map.H n y = cd.map.H n z →
    ∃ x, ab.map.H n x = y ∧ ac.map.H n x = z
  right (w) : ∃ y z, bd.map.H n y - cd.map.H n z = w

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
