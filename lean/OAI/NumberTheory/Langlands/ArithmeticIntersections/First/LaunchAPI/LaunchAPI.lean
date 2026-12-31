module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Press
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Mirror
public import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Availability of pairing with access to Gaussian lift

This API is post-bootstrap: `Launch.offer` items themselves precede
the price upgrade, but full `Launch` gives a switching law for slots at
all widths fitting the horizontal and vertical mass. Do not use full
`Launch` for upgrade.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Arith

class LaunchAPI : Prop where
  machine [HaveSun] {o : OrdFrame} {T : PlaceTower} {B : Base}
      {C : GField → ℝ} {N : Sky o.kit B.R} [B.Valid] (G : GLift N) [G.Good] [N.Mirror]
      (S : Sky.Screen B N (narrow o T C)) (h : S.Valid Set.univ o.labScale.rate 1) :
    ∃ M : Machine o T, M.Launch G.press S

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
