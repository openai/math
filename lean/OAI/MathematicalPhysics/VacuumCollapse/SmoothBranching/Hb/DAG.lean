module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Slot

/-!
# Bridge graph

The geometric requirements on trapped rays (Hb5) and on their possible
intersections (Hc3.2). Also Hc3 geometric requirements on marked gate and
link rays. This part does **not** include reading their jets, spin,
or the requirements on ports.

Work in chamber coordinates (normalized metric, growing time is the
shrinking direction). We use a closed disk through the rim. Complete
trapping refers only to rays staying in this disk. However some definitions
do not require mentioning the disk: e.g., to test for a bridge end we can
simply ask for convergence of the direction on that end. This is due to
outflow at the rim. We specify noncentrality intrinsically by not approaching
faster than `1/t` along the end; this is the peeled condition on any
representing address.

We use `DAG` at systems where the bridges are parabolic. The latter condition
is imposed separately. The allowed directed edges are given by the circuit.
We do not assert that all edges are used (`MarkedGeo` will ensure this via
the links).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar hiding Phase
open Code Geometry Filter Topology

/-! ## Rays and their ends -/

def End.limit : End → Filter ℝ
  | .stable => atTop
  | .unstable => atBot

/-- Normalized direction returning with unit multiplier. -/
structure RoundTrip (P : ℝ) (g : Met) (b : Bichar.Phase) : Prop where
  unit : rad b.2 = 1
  lives : Lives g 0 b P
  fixed : ray g 0 b P = b

/-- On side `s`, ray `(t,e)` has infinite life and approaches the ray of
`b`. Here `e` need not have normalized momentum. Thus e.g. the `O_j` rays
in a disk comprise the ray states based in the disk and satisfying
`EndsAt g .unstable (B j) t e`, where `B j` marks bridge `j` at the seam. -/
structure EndsAt (g : Met) (s : End) (b : Bichar.Phase) (t : ℝ) (e : Bichar.Phase) : Prop where
  lives : ∀ u, signed s t ≤ signed s u → Lives g t e u
  tends : Tendsto (fun u => dist (pRay g t e u) (pRay g 0 b u)) s.limit (𝓝 0)

/-- A noncentral end. -/
structure Peeled (g : Met) (s : End) (b : Bichar.Phase) (t : ℝ) (e : Bichar.Phase) :
    Prop extends EndsAt g s b t e where
  slow : ¬ Tendsto (fun u => u * dist (pRay g t e u) (pRay g 0 b u)) s.limit (𝓝 0)

/-- Allowed transition. -/
def Adjacent (c : Circuit) (x y : Node) : Prop :=
  ∃ w ∈ c.links, w.src = x ∧ w.dst = y

/-! ## Trapping classification -/

/-- Bridge list with DAG geometry on the closed disk of radius `R`. -/
structure DAG (c : Circuit) (P R : ℝ) (g : Met) (h : Sheet) (B : Node → Bichar.Phase) :
    Prop where
  setting : h.Setting g P 0 R
  gentle : ∃ ξ, h.Gentle g (-1) ξ
  bridge : ∀ x ∈ c.nodes, RoundTrip P g (B x)
  distinct : Set.InjOn B c.nodes
  inside : ∀ x ∈ c.nodes, ∀ t, h.gap (tx t (pRay g 0 (B x) t).1) < 0
  past : ∀ (t : ℝ) (e : Bichar.Phase), rad e.2 = 1 →
    (∀ u ≤ t, Through g (shell 0 R) t e u) →
    h.Approaches g t e ∨ ∃ x ∈ c.nodes, EndsAt g .unstable (B x) t e
  future : ∀ (t : ℝ) (e : Bichar.Phase), rad e.2 = 1 →
    (∀ u ≥ t, Through g (shell 0 R) t e u) →
    h.defect t e = 0 ∨ ∃ x ∈ c.nodes, EndsAt g .stable (B x) t e
  links : ∀ (t : ℝ) (e : Bichar.Phase), rad e.2 = 1 →
    ∀ x ∈ c.nodes, ∀ y ∈ c.nodes,
      EndsAt g .unstable (B x) t e → EndsAt g .stable (B y) t e →
      (x = y ∧ e = pRay g 0 (B x) t) ∨
      (Adjacent c x y ∧ Peeled g .unstable (B x) t e ∧ Peeled g .stable (B y) t e)

/-- First isolation condition of Hc3.2. Test at a common lifted time
(both ray sets allow echoing). -/
def Isolated (c : Circuit) (g : Met) (B : Node → Bichar.Phase) : Prop :=
  ∀ (t : ℝ) (e f : Bichar.Phase), rad e.2 = 1 → rad f.2 = 1 →
    ∀ x ∈ c.nodes, ∀ y ∈ c.nodes,
      EndsAt g .unstable (B x) t e → EndsAt g .stable (B y) t f →
      ((∃ z ∈ c.nodes, EndsAt g .stable (B z) t e) ∨
        (∃ z ∈ c.nodes, EndsAt g .unstable (B z) t f)) →
      e.1 = f.1 → c.Reaches x y

/-! ## Marked geometry -/

abbrev inCord (i : Terminal) : Cord := .arm (.into i)
abbrev outCord (k : Gate) : Cord := .arm (.away k)

namespace Program

variable (p : Program) (g : Met)

/-- Normalized propagation of a marked ray, to a time (on the same lift). -/
def along (w : Cord) (t : ℝ) : Bichar.Phase :=
  pRay g (p.time w) (p.ray w) t

abbrev followsTo (w : Cord) (t : ℝ) : Prop := Lives g (p.time w) (p.ray w) t

/-- A time when the marked ray is on the sheet. -/
structure OnSheet (h : Sheet) (w : Cord) (t : ℝ) : Prop where
  lives : p.followsTo g w t
  gap : h.gap (tx t (p.along g w t).1) = 0

/-- Select time for an input ray. -/
def crossTime (h : Sheet) (i : Terminal) : ℝ :=
  Classical.epsilon (p.OnSheet g h (inCord i))

end Program

/-- Geometric facts available from optical calibration on a periodic metric.
These are not open conditions; in transferring `MarkedGeo` they are furnished
again. -/
structure RayMarks (c : Circuit) (P : ℝ) (g : Met) (p : Program) : Prop where
  trip : ∀ x ∈ c.nodes, RoundTrip P g (p.bridge x)
  red_unit : rad p.source.2 = 1
  red_lives : Lives g 0 p.source P
  red_fixed : pRay g 0 p.source P = p.source
  ray_unit : ∀ w ∈ c.cords, rad (p.ray w).2 = 1
  socket : ∀ x ∈ c.sockets, Peeled g x.side (p.bridge (x.bridge c))
    (p.time x.cord) (p.ray x.cord)
  gate : ∀ a ∈ c.arms, ∀ a' ∈ c.arms, a.gate = a'.gate →
    p.event (.arm a) = p.event (.arm a')
  write : ∀ i ∈ c.terms, i.gate.kind = .write →
    (p.ray (inCord i)).1 = (pRay g 0 p.source (p.gateTime i.gate)).1

/-- Pole hypotheses used for the targets. -/
structure TwoPoles (P : ℝ) (g : Met) (h : Sheet) (src sink : ℝ → V 3) : Prop where
  ns : h.NS g 1 src sink
  periodic_src : Function.Periodic src P
  periodic_sink : Function.Periodic sink P

/-- Geometric requirements on a marked configuration (Hc3). This comprises
both isolation conditions here; the other marked-ray requirements here
include target approach to the sheet with nonpolar label, and logic input
crossing off source (logic = emitting gate). Not included are spin,
projection regularity through crossing, and ports. Since input tips never
reach target starts, the second isolation condition below applies to every
such pair. `R` is implicit in all these requirements except `dag`. For
example, meetings in the second isolation condition are tested on the
common lifetime; this entails that both meeting points lie in the disk
because the target ray has its future end at a bridge. -/
structure MarkedGeo (c : Circuit) (P R : ℝ) (g : Met) (h : Sheet)
    (src sink : ℝ → V 3) (p : Program) : Prop where
  valid : c.Valid
  dag : DAG c P R g h p.bridge
  isolated : Isolated c g p.bridge
  poles : TwoPoles P g h src sink
  source : p.source = h.phase 0 (src 0)
  marks : RayMarks c P g p
  target : ∀ k ∈ c.emitters, let t := p.gateTime k; let e := p.ray (outCord k)
    h.Approaches g t e ∧ h.label g t e ≠ src t ∧ h.label g t e ≠ sink t
  input : ∀ i ∈ c.terms, ∃ t, p.OnSheet g h (inCord i) t ∧
    (i.gate.Emits → (p.along g (inCord i) t).1 ≠ (h.phase t (src t)).1)
  distinct_crossing : ∀ i ∈ c.terms, ∀ j ∈ c.terms, ∀ (n : ℤ) (t : ℝ),
    p.OnSheet g h (inCord i) t → p.OnSheet g h (inCord j) (t + n * P) →
    (p.along g (inCord i) t).1 = (p.along g (inCord j) (t + n * P)).1 →
    i = j ∨ (i.gate = j.gate ∧ i.gate.kind = .write)
  distinct : ∀ w ∈ c.cords, ∀ y ∈ c.cords, ∀ n : ℤ,
    p.followsTo g w (p.time y + n * P) →
    p.along g w (p.time y + n * P) = p.ray y → w = y
  isolated_gate : ∀ i ∈ c.terms, ∀ k ∈ c.emitters, ∀ (n : ℤ) (t : ℝ),
    p.followsTo g (inCord i) t → p.followsTo g (outCord k) (t + n * P) →
    (p.along g (inCord i) t).1 = (p.along g (outCord k) (t + n * P)).1 →
    i.gate = k ∧ t = p.gateTime k ∧ n = 0

/-- Regular projection of each logic input socket at its crossing.
We require visibility at a representing address. For write gates
crossing is at the event so this isn't an extra requirement. -/
def ClearCrossing (c : Circuit) (P : ℝ) (g : Met) (h : Sheet) (p : Program) : Prop :=
  ∀ i ∈ c.terms, i.gate.Emits →
    ∃ (C : Cell) (a : Address),
      C.Pinned P g ∧ C.dir 0 = p.bridge (c.tip i) ∧
      a.Visible C P g .unstable ∧ a.x.1 = p.crossTime g h i ∧
      a.direction C P g .unstable = p.along g (inCord i) (p.crossTime g h i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
