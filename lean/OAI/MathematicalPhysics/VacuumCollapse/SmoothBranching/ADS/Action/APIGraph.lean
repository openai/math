module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Graph norm calculus

Although X uses the evolution operator, its graph endpoint is
equivalently described by the half-wave operator of the reduction,
the latter belonging to our symbolic calculus (ADS X local, X flat).
This is useful in proving boundedness of operators on X.

Here is a criterion. We ask for a bounded operator on Sobolev spaces
whose commutator with the reduction operator is also bounded.
This works, in particular, for smooth operators with principal symbol
block-diagonal in sign — the commutator gains an order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section

open RM Ultra Micro Front

variable [Request] [Design] [Scene] [Kit]

/-- Operator preserving graph regularity via commutator. -/
structure Steady (b : Budget) (A : Hy ℝ) (T : Hy (COp WaveIx WaveIx)) : Prop where
  shift : Shift b A 0 .F .F T
  comm : Shift b A 0 .F .F (opPi ⊚ T - T ⊚ opPi)

class GraphAPI : Prop where
  shift_path : Shift .base 1 1 .F .F opPath
  graph_equiv (R : Hy ℝ) {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    Xgraph opPath R x ≐[.base] Xgraph opPi R x
  X_equiv (R : Hy ℝ) {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    Xr opPath R x ≐[.base] Xr opPi R x

  comm_path_cone {a d : ℝ} (ha : 0 < a) (had : a < d) (hd : d ≤ 0.8) :
    Rough .base 1 0 .F .F (opPath ⊚ coneBump a d - coneBump a d ⊚ opPath)
  graph_off_cone {a d : ℝ} (ha : 0 < a) (had : a < d) (hd : d ≤ 0.8)
      {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    OBall .base (full 1) (x - coneBump a d x) (Xgraph opPath 1 x)

  of_principal {b : Budget} {A : Hy ℝ} {T : Hy (COp WaveIx WaveIx)} {a : Hy (FSym WaveIx WaveIx)}
    (h : Principal b A 0 T a)
    (ha : Ev (∀ q ζ, 1 < ‖ζ‖ → ∀ i j : WaveIx, i.1 ≠ j.1 → a q ζ i j = 0)) :
    Steady b A T

  steady_scalar {b : Budget} {A : Hy ℝ} {f : Hy (ESU → ℂ)}
    (h : Coeff b A f) : Steady b A (scalarOp f)
  steady_cone {a d : ℝ} (ha : 0 < a) (had : a < d) (hd : d < 1) :
    Steady .base 1 (coneBump a d)
  steady_projectTT : Steady .base 1 projectTT
  steady_reflect (r : Reflection) : Steady .base 1 (reflectWave r)
  steady_film (i : HPane) : Steady .base 1 (film i)
  steady_pane (i : HPane) : Steady .base 1 (pane i)
  steady_Wide (i : HPane) : Steady .base 1 (Wide i)

  dag {b : Budget} {A : Hy ℝ} {T : Hy (COp WaveIx WaveIx)} (h : Steady b A T) :
    Steady b A T†
  mul {b : Budget} {A B : Hy ℝ} {T U : Hy (COp WaveIx WaveIx)} (h : Steady b A T)
    (g : Steady b B U) : Steady b (A * B) (T ⊚ U)

  graph {b : Budget} {A : Hy ℝ} {T : Hy (COp WaveIx WaveIx)} (h : Steady b A T)
    (R : Hy ℝ) {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    Xgraph opPath R (T x) ≲[b] A * Xgraph opPath R x
  bound {b : Budget} {A : Hy ℝ} {T : Hy (COp WaveIx WaveIx)} (h : Steady b A T)
    (R : Hy ℝ) {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    Xr opPath R (T x) ≲[b] A * Xr opPath R x
  dual {b : Budget} {A : Hy ℝ} {T : Hy (COp WaveIx WaveIx)} (h : Steady b A T)
    (R : Hy ℝ) {x : Hy Wave} (hx : Ev (Fits 1 x)) :
    XdualR opPath R (T x) ≲[b] A * XdualR opPath R x

export GraphAPI (shift_path graph_equiv X_equiv comm_path_cone graph_off_cone
  steady_scalar steady_cone steady_projectTT steady_reflect steady_film steady_pane steady_Wide)

namespace Steady
export GraphAPI (of_principal dag mul graph bound dual)
end Steady

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
