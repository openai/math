module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Subobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sash.Sash


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped Pointwise

namespace BSD.P2.Tape

open H

universe u

variable {A : Arith.{u}} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]
variable {F : Level} {w : ℝ}

/-- The two-box tile bound after any prior profile.
Vertical shifts are literal. -/
theorem tile
    {d p q : Profile} {X Y : Strip F} {h k : ℝ} {V : Pole}
    (hd : d.Regular F) (hp : p.Regular F) (hq : q.Regular F)
    (hX : ∀ t, p.down F t ≠ 0 → t ∈ X.set)
    (hY : ∀ t, q.down F t ≠ 0 → t ∈ Y.set)
    (hh : ∀ t, p.down F t ≤ h) (hk : ∀ t, q.down F t ≤ k)
    (hXY : Disjoint X.set Y.set)
    (hV : 0 ≤ V) (pV : V.IsPin) (lV : V.AtLevel F)
    (rate : ∀ v, (h+k) * Real.exp X.b * (gamma F v).real (X.set⁻¹ * Y.set) ≤ V.down F v)
    (hw : (d+p+q).mu < w) :
    (A.depth V).onSub (sat (T.kernel w d)) ≤
      sat (T.kernel w (d+p)) ⊔ sat (T.kernel w (d+q)) := by
  exact Wild.tile T (Wild.trueLight T) hd hp hq hX hY hh hk hXY hV pV lV rate hw

/-- General place-budget bound after any prior. -/
theorem Square.budget {D P Q : Rx} (sq : Square F w D P Q) {v : Place F} {s : ℝ}
    (b : Guard.Budget v P Q (ENNReal.ofReal s)) :
    (A.shiftAt F v).localGap ((A.shiftAt F v s).onSub (T.lat w D))
      (T.sumKernel w D P Q) = 0 := by
  exact Wild.Sash.budget T sq b

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
