module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ShellEdgeTank
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.SliceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs

/-!
# Interface to the physical geometry

The `Geometry` record connects propagation of the edge front through
the compact tank to actual outgoing null paths, using the same AP
Cartesian coordinates as for the physical metric (using its conformal representative here).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Kerr (polar x ang)

def Front.event (f : Front) (v : ℝ) (y : V 3) : V 4 :=
  polar v (f y).2.1⁻¹ (f y).1

variable (F : ℝ → Front)

/-- Positive strictly on retained side, zero at the front (opposite sign to `gap`). -/
def lag (z : V 4) : ℝ :=
  (F (z 0)).depth (ang z) - x z

/-- Label of the front at this time and angle. -/
def tag (z : V 4) : V 3 :=
  (F (z 0)).label (ang z)

/-- Trajectory of a fixed label. -/
def path (y : V 3) (v : ℝ) : V 4 :=
  (F v).event v y

/-- Path tangent is also dual to the conormal. -/
def Normal (h : V 4 → Mat 4 4) (v : ℝ) (y : V 3) : Prop :=
  let z := path F y v
  let u := deriv (path F y) v
  u 0 = 1 ∧ fderiv ℝ (lag F) z u = 0 ∧ fderiv ℝ (tag F) z u = 0 ∧
  ∃ c : ℝ, 0 < c ∧ ∀ w, bil (h z) u w = c * fderiv ℝ (lag F) z w

/-- Geometric information about a family of slices and their tracks, at a
parameter value. Includes normality in the given metric, angle-label
regularity, depth bound, initial labeling, and joint smoothness. -/
structure Geometry (lo hi δ : ℝ) (W : ℝ → ℝ) (w : V 3 → ℝ)
    (s : Param → Slice) (h : V 4 → Mat 4 4) (p : Param) : Prop where
  good : (s p).Good δ
  regular {v} : v ∈ Icc lo hi → ((s p).track v).Regular
  depth {v} : v ∈ Icc lo hi → ∀ n,
    ((s p).track v).depth n ∈ Ioo 0.4 0.6 ∧ ((s p).track v).depth n < W v
  initial {n} : rad n = 1 →
    ((s p).track lo).depth n = w n ∧ ((s p).track lo).label n = n

  normal {v y} : v ∈ Icc lo hi → rad y = 1 → Normal (s p).track h v y

  path_cd {v y} : v ∈ Icc lo hi → rad y = 1 →
    ContDiffAt ℝ 8 (fun z => path (s z.1).track z.2.1 z.2.2) (p,y,v)
  depth_cd {v n} : v ∈ Icc lo hi → rad n = 1 →
    ContDiffAt ℝ 8 (fun z => ((s z.1).track z.2.1).depth z.2.2) (p,v,n)
  label_cd {v n} : v ∈ Icc lo hi → rad n = 1 →
    ContDiffAt ℝ 8 (fun z => ((s z.1).track z.2.1).label z.2.2) (p,v,n)

  edge_cd {n} : rad n = 1 → ContDiffAt ℝ 8 (fun z => (s z.1).edge z.2) (p,n)
  address_cd {n} : rad n = 1 → ContDiffAt ℝ 8 (fun z => (s z.1).address z.2) (p,n)

class GeometryAPI : Prop where
  geometry {k : ℕ} (hk : 9 ≤ k) {Z : ℝ} (hZ : 5 ≤ Z)
    {T : Tank} {i : Inlet} {C : Param → Chest} (hr : T.Runs k Z i C)
    {w : V 3 → ℝ} (hw : ∀ n, rad n = 1 → 0 < w n ∧ ContDiffAt ℝ 9 w n)
    {δ : ℝ} {a : V 3}
    (hs : T.Rides Z δ a (.seed w) C)
    {p : Param} (hp : p ∈ params) :
      Geometry T.a Z δ T.W w (fun q => T.slice a (.seed w) (C q))
        (AP.cg (AP.Scri.lapse T.L) (C p).u) p

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
