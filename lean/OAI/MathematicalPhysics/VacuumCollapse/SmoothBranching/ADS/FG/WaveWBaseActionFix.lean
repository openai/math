module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory

/-!
# Reading the quadratic FG adjustment from the equation

Formula used for wall compatibility of the echo solver (ADS qecho).
This complements the statements: roughly,
the missing part of the quadratic metric coefficient is obtained by
reading the quadratic term in the Ricci defect, rather than directly
computing a Schouten tensor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG

set_option autoImplicit false

@[expose] public section

open Collar Cal Ext WAction

class FixTheory : Prop where
  fix2_N {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [Streets F] [Spots F F] [City F] [Laws F F]
      {E : Type} [Field E] [Algebra F E] [Algebra ℚ E]
      [Spots F E] [Laws F E] [Factor F E]
      {k : Disk F E} {t w} (_hw : w ⬝ᵥ w = 1)
      (_hk : MetricSide k (put t w))
      (_rk : Here t w (Radial3 k))
      (_one : Here t w (fun t w => coef 1 k t w = 0)) :
    fix2 k t w =
      let C := coef 2 (N z k) t w
      let b := wall k t w
      (-C) + (EE.pair b⁻¹ C / 4) • b

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG
