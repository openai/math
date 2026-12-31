module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Cartan algebra for the Kerr estimates

We work on four-space with a compactifying coordinate as **fixed**
scale. A shared language for estimates (Paper VI, exterior
stability): CEFE "raw" fields, measuring Weyl curvature in the
current frame, and a version of the Killing connection adapted to
this bookkeeping. All definitions in this file are pointwise.

We use `Two` (the six alternating pairs), `TAlg` (conformal
Lie algebra), etc. of `SmoothBranching.CEFE.Basic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Extensions.Matrix

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

noncomputable section
namespace BlackHoleFormation.Kerr
open scoped SmoothBranching.PolyFamily
open SmoothBranching.CEFE

@[expose] public section
open SmoothBranching

/-- Standard basis vector in `V 4`. -/
def e4 (i : Fin 4) : V 4 := Pi.single i 1

def on₂ {E : Type} [AddCommGroup E] [Module ℝ E]
    (r : Two E) (v u : V 4) : E :=
  sum4 fun i => sum4 fun j => v i • u j • r.get i j

/-! ## Weyl curvature -/

/-- Algebraic Bianchi and Einstein conditions in frame indices. -/
def IsWeyl (w : Two LorAlg) : Prop := hWedge e4 w = 0

/-- Rescaled curvature evaluated in the moving frame. -/
def weyl (r : Raw) : Two LorAlg := pull₂ r.cof⁻¹ r.r

/-- Infinitesimal Lorentz action on the curvature representation. -/
def infrot (m : LorAlg) (w : Two LorAlg) : Two LorAlg :=
  two fun i j => m.br (w.get i j)
    - on₂ w (m.act (e4 i)) (e4 j)
    - on₂ w (e4 i) (m.act (e4 j))

/-- Action including the scale weight −3. -/
def twist (a : TAlg) (w : Two LorAlg) : Two LorAlg :=
  infrot a.γ w - (3 * a.lam) • w

/-! ## Killing connection -/

/-- Killing connection coefficient K at tangent v with A(v) = a.
The correction term is insertion in curvature along the displacement
represented by z. -/
def kw (I : Tcr) (w : Two LorAlg) (a z : TAlg) : TAlg :=
  a.br z + insertJ I (on₂ w z.e a.e)

def kwA (r : Raw) (i : Fin 4) : TAlg → TAlg :=
  kw r.I (weyl r) (r.A i)

/-! ## Physical gauge

In the interior, pass to the connection of the physical metric and
the ten-component Poincaré-algebra description.
-/

/-- Physical coframe θ. -/
def pcof (r : Raw) (i : Fin 4) : V 4 :=
  r.I.Ω⁻¹ • (r.A i).e

/-- Physical spin connection. -/
def pconn (r : Raw) (i : Fin 4) : LorAlg :=
  (r.A i).γ - skew (pcof r i) r.I.n

/-- Physical curvature. -/
def pweyl (r : Raw) : Two LorAlg := r.I.Ω ^ 3 • weyl r

abbrev PA := V 4 × LorAlg

/-- From the stabilizer algebra of I to Poincaré variables. -/
def pproj (I : Tcr) (z : TAlg) : PA :=
  let v := I.Ω⁻¹ • z.e
  (v, z.γ - skew v I.n)

/-- Inverse lift. -/
def plift (I : Tcr) (q : PA) : TAlg :=
  let e := I.Ω • q.1
  let γ := q.2 + skew q.1 I.n
  (mdot q.1 I.n, e, I.Ω⁻¹ • (-(γ.act I.n) - I.s • e), γ)

/-- Physical Killing connection. -/
def pkw (r : Raw) (i : Fin 4) (q : PA) : PA :=
  ((pconn r i).act q.1 - q.2.act (pcof r i),
   (pconn r i).br q.2 + on₂ (pweyl r) q.1 (pcof r i))

end -- public

poly_compile [
  on₂, weyl, infrot, twist, kw,
  pcof, pconn, pweyl, pproj, plift
]

end BlackHoleFormation.Kerr

end

end OAI.MathematicalPhysics.VacuumCollapse
