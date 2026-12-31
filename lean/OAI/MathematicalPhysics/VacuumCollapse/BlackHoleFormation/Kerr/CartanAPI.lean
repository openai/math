module

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrCartanDefs

/-!
# Cartan equations in frame form and physical gauges

The interface derives component identities (including the
twisted exterior derivative of curvature), estimates-oriented
difference formulas for the Killing connection, and the equivalent
formulation of that connection as physical Killing transport.
This file states a pointwise contract (`CartanAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

open scoped Extensions.Matrix

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

noncomputable section

open SmoothBranching.CEFE

@[expose] public section
open SmoothBranching
open scoped SmoothBranching.PolyFamily

/-- Pointwise Cartan vacuum equations and regularity. -/
structure RawVac (u : V 4 → Raw) (z : V 4) : Prop where
  diff : DifferentiableAt ℝ u z
  det : (u z).cof.det ≠ 0
  eqn : unsplitAt u z 0 = 0
  null : (u z).I.dot (u z).I = 0

section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def connPd (K : V n → Fin n → (E →L[ℝ] E))
    (i : Fin n) (f : V n → E) (z : V n) : E :=
  pd i f z + K z i (f z)

def connCurl (K : V n → Fin n → (E →L[ℝ] E))
    (i j : Fin n) (α : V n → Fin n → E) (z : V n) : E :=
  connPd K i (fun y => α y j) z - connPd K j (fun y => α y i) z
end

def kconn (r : Raw) (i : Fin 4) : TAlg →L[ℝ] TAlg :=
  (plin% (kwA r i)).mk' _ |>.toContinuousLinearMap

def pkconn (r : Raw) (i : Fin 4) : PA →L[ℝ] PA :=
  (plin% (pkw r i)).mk' _ |>.toContinuousLinearMap

def bw (u : V 4 → Raw) (z : V 4) (i : Fin 4) : Two LorAlg :=
  pd i (weyl ∘ u) z + twist ((u z).A i) (weyl (u z))

def pbw (u : V 4 → Raw) (z : V 4) (i : Fin 4) : Two LorAlg :=
  pd i (pweyl ∘ u) z + infrot (pconn (u z) i) (pweyl (u z))

lemma cd_kconn {r : Raw} (h : r.cof.det ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n kconn r := by
  have co : Continuous (fun r : Raw => r.cof.det) := by poly_fam
  refine contDiffAt_pi.mpr fun i => ?_
  apply ContDiffOn.contDiffAt _ (co.continuousAt.eventually_ne h)
  refine contDiffOn_clm_apply.mpr fun v y hy => ?_
  change ContDiffWithinAt ℝ n (fun r => kwA r i v) _ _
  apply ContDiffAt.contDiffWithinAt
  poly_fam
  exact hy

lemma cd_pkconn {r : Raw} (h : r.cof.det ≠ 0) (hx : r.I.Ω ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n pkconn r := by
  have co : Continuous (fun r : Raw => r.cof.det) := by poly_fam
  have cx : Continuous (fun r : Raw => r.I.Ω) := by poly_fam
  refine contDiffAt_pi.mpr fun i => ?_
  apply ContDiffOn.contDiffAt _ ((co.continuousAt.eventually_ne h).and (cx.continuousAt.eventually_ne hx))
  refine contDiffOn_clm_apply.mpr fun v y hy => ?_
  change ContDiffWithinAt ℝ n (fun r => pkw r i v) _ _
  apply ContDiffAt.contDiffWithinAt
  poly_fam <;> first | exact hy.1 | exact hy.2

class CartanAPI : Prop where
  par {u : V 4 → Raw} {z : V 4} (h : RawVac u z) (i : Fin 4) :
    pd i (fun y => (u y).I) z + ((u z).A i).act (u z).I = 0

  curvature {u : V 4 → Raw} {z : V 4} (h : RawVac u z) (i j : Fin 4) :
    pd i (fun y => (u y).A j) z - pd j (fun y => (u y).A i) z +
      ((u z).A i).br ((u z).A j) =
      insertJ (u z).I (on₂ (weyl (u z)) ((u z).A i).e ((u z).A j).e)

  isWeyl {u : V 4 → Raw} {z : V 4} (h : RawVac u z) :
    IsWeyl (weyl (u z))

  bianchi {u : V 4 → Raw} {z : V 4} (h : RawVac u z) (i j k : Fin 4) :
    let e := legs (u z).A
    on₂ (bw u z i) (e j) (e k) +
      on₂ (bw u z j) (e k) (e i) +
      on₂ (bw u z k) (e i) (e j) = 0

  /-- Difference torsion-curvature equation in the Killing connection of u.
  No derivative of the difference on the right; the term linear in
  curvature aside, the error is quadratic in undifferentiated connection
  differences. -/
  difference {u u' : V 4 → Raw} {z : V 4}
      (h : RawVac u z) (h' : RawVac u' z) (hI : (u' z).I = (u z).I)
      (i j : Fin 4) :
    let α := fun y => (u' y).A - (u y).A
    let e' := legs (u' z).A
    connCurl (kconn ∘ u) i j α z =
      insertJ (u z).I
        (on₂ (weyl (u' z) - weyl (u z)) (e' i) (e' j) +
         on₂ (weyl (u z)) (α z i).e (α z j).e) - (α z i).br (α z j)

  /-- Killing connection preserves the stabilizer algebra. -/
  kconn_act {u : V 4 → Raw} {z : V 4} (h : RawVac u z) (i : Fin 4) (v : TAlg) :
    (kconn (u z) i v).act (u z).I =
      ((u z).A i).act (v.act (u z).I) + v.act (pd i (fun y => (u y).I) z)

  ptorsion {u : V 4 → Raw} {z : V 4} (h : RawVac u z)
      (hx : (u z).I.Ω ≠ 0) (i j : Fin 4) :
    pd i (fun y => pcof (u y) j) z + (pconn (u z) i).act (pcof (u z) j) =
    pd j (fun y => pcof (u y) i) z + (pconn (u z) j).act (pcof (u z) i)

  pcurvature {u : V 4 → Raw} {z : V 4} (h : RawVac u z)
      (hx : (u z).I.Ω ≠ 0) (i j : Fin 4) :
    pd i (fun y => pconn (u y) j) z - pd j (fun y => pconn (u y) i) z +
      (pconn (u z) i).br (pconn (u z) j) =
      on₂ (pweyl (u z)) (pcof (u z) i) (pcof (u z) j)

  pbianchi {u : V 4 → Raw} {z : V 4} (h : RawVac u z)
      (hx : (u z).I.Ω ≠ 0) (i j k : Fin 4) :
    let θ := pcof (u z)
    on₂ (pbw u z i) (θ j) (θ k) +
      on₂ (pbw u z j) (θ k) (θ i) +
      on₂ (pbw u z k) (θ i) (θ j) = 0

  /-- Physical identification intertwines the Killing connections. -/
  pproj_conn {u : V 4 → Raw} {z : V 4} (h : RawVac u z)
      (hx : (u z).I.Ω ≠ 0) {v : V 4 → TAlg} (dv : DifferentiableAt ℝ v z)
      (hv : (v z).act (u z).I = 0) (i : Fin 4) :
    pproj (u z).I (connPd (kconn ∘ u) i v z) =
      connPd (pkconn ∘ u) i (fun y => pproj (u y).I (v y)) z

end -- public

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
