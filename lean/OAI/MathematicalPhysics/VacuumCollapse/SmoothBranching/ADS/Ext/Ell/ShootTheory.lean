module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face.Boundary

/-!
# Centered linear existence

After the global estimates, shooting in finite angular bands (with
an initial jet construction at the regular bolt).
Cf. ADS ttorus and qscreen, on the linear inverses at Schwarzschild.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section

open Engine

/-- Existence with *some* solution bound. Quantitative bounds then
come again from a priori estimates. -/
class ShootTheory : Prop where
  bolt {α : ℝ} {f} :
    Goodα α → BOK .m 0 f → (∃ C, BBdY α 1 0 C f) →
    ∃ u, BOK .m 0 u ∧ BEq .m 0 u f ∧ ∃ C, BBdX α 1 0 C u
  screen {k : Rank} {α p : ℝ} {f} {d : Face.Door k} :
    Goodα α → GoodP p → SOK k 0 f → (∃ C, SBdY α p 0 C f) → Face.OK k d →
    ∃ u a, SOK k 0 u ∧ SEq k 0 u f ∧ Face.bc k u a = d ∧ ∃ C, SBdX α p 0 C u

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
