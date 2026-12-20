module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Wall

/-!
# Horizontal singleton literal wall image
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet LitMult

class AxisImageAPI : Prop where
  act_wall_singleton (W : Coh) [W.Coords] (E : Curve)
      {a : Color} {i : ℕ} {w r : ℚ} {P} :
    color i = a → IsOfFinAddOrder P → 0 ≤ r → r < w →
    (W.act E ((w-r) • HMat.diagId {i}) (w • HMat.diagId {i})
      (wall E a (QMat.unitRow i) P r)).im =
      W.jet (a.curve E) i w P r

export AxisImageAPI (act_wall_singleton)

end OAI.NumberTheory.BSD.RADCOM.Coh
