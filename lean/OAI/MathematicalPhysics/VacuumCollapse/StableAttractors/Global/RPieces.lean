module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalRTrim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.RInfinityFarDefs

/-!
# The construction pieces, before joining

This plus `Joined` is the Q0 interface for asymptotically flat
collapse (V Q–R). Along with the early piece there are:

* Middle piece, from fold (λ=0) to gate (λ=1).
* Far piece beyond the gate.

Middle/far coordinates respectively (λ,x), (-Y,x). The radius
`r=|x|` describes their common spatial bands. The principal band `r≥1`
goes through the physical Cauchy horizon CH at r=1. Both pieces are
also used on the expanded band `r>1-d` omitting the temporary boundary.
Here d is the supplied width. A few hypotheses go through that
temporary boundary for convenience (e.g. middle outflow).

The early-middle seam is described using intrinsic coordinates z
for the entire fold (including its continuation out to spatial
infinity). Data regularity at full order J on the *expanded* fold
is asserted with respect to z. It doesn't matter if x coordinates
are not at this full regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Q
open Cyl (rad)

def preBand : Set (X 3) := {x | 1 ≤ len x}
def wideBand (d : ℝ) : Set (X 3) := {x | 1 - d < len x}

/-- Middle piece. -/
structure Middle where
  g : X 4 → Mat 4
  /-- Gives z in terms of x at λ=0. -/
  label : X 3 → X 3
  /-- Gives x in terms of z. -/
  loc : X 3 → X 3

namespace Middle

/-- Middle piece on a band. -/
def region (B : Set (X 3)) : Set (X 4) :=
  {y | y 0 ∈ Icc (0 : ℝ) 1 ∧ X.tail y ∈ B}

/-- Including the temporary boundary itself. -/
def domain (d : ℝ) := region {x | 1 - d ≤ len x}

variable (M : Middle)

abbrev world (B : Set (X 3)) : ST := ST.coord (region B) M.g

/-- Expanded fold labels. -/
def labels (d : ℝ) := M.label '' wideBand d

def start (z : X 3) : X 4 := X.cons 0 (M.loc z)

def foldData : CData (X 3) := induced M.start M.g

structure GoodAt (y : X 4) : Prop where
  reg : MetricAt 100 M.g y
  temporal : Temporal (M.g y)
  vac : ric M.g y = 0
  null : rad y = 1 →
    Lightlike (M.g y) dtCov ((M.g y).inv.mv (fun i => pd i rad y))

/-- Physical middle geometry: temporal, vacuum, with radial speed control,
outflow at the temporary boundary, and a labeling of the expanded fold.
At the gate we give extra collar room to facilitate gluing. -/
structure OK (d : ℝ) : Prop where
  good : ∀ y ∈ domain d, M.GoodAt y
  collar : ∀ x ∈ wideBand d, ∀ᶠ y in 𝓝 (X.cons 1 x), M.GoodAt y
  speed : ∃ C > (0 : ℝ), ∀ y ∈ domain d, ∀ v, Future (M.g y) dtCov v →
    |fderiv ℝ rad y v| ≤ C * rad y * v 0
  out : ∀ y ∈ domain d, rad y = 1 - d →
    IsTime (M.g y) dtCov (-(fun i => pd i rad y) : X 4)
  label_reg : COn 100 M.label (wideBand d)
  loc_reg : COn 100 M.loc (M.labels d)
  loc_label : LeftInvOn M.loc M.label (wideBand d)

end Middle

namespace Far

/-- Physical far piece on a band (omitting Scri). -/
def region (F : Far) (B : Set (X 3)) : Set (X 4) :=
  {y | y 0 ∈ Ico (-F.gate) 0 ∧ X.tail y ∈ B}

abbrev world (F : Far) (B : Set (X 3)) : ST := ST.coord (F.region B) F.g

end Far

/-- Q0 pieces, raw. -/
structure Pieces where
  d : ℝ
  early : EarlySlab
  mid : Middle
  far : Far

namespace Pieces

variable (P : Pieces)

abbrev band := wideBand P.d

/-- Requirements other than matching the prescribed data. -/
structure Sound (J : ℕ) : Prop where
  early : P.early.Sound 0 J
  mid : P.mid.OK P.d
  far : P.far.OK P.d
  face : P.early.face = P.mid.label '' preBand
  edge : ∀ z ∈ P.early.face,
    len (P.mid.loc z) = 1 ↔ P.early.sEdge (ang z) = Fold.s z
  fold : ∀ z ∈ P.early.face, Fold.s z ≤ 0.01 →
    P.early.foldData.eval z = P.mid.foldData.eval z
  gate : ∀ x ∈ P.band,
    (induced (X.cons 1) P.mid.g).eval x =
    (induced (X.cons (-P.far.gate)) P.far.g).eval x
  level : ∀ z ∈ P.mid.labels P.d,
    HAt J P.mid.foldData.1 z ∧ HAt (J-1) P.mid.foldData.2 z

/-- Agreement with the prescribed data on the initial surface:
its ball (early) and its tail (on the fold). -/
structure FitsInitial (v : CData (X 3)) : Prop where
  early : ∀ x : X 3, len x ≤ 0.48 → v.eval x = P.early.data.eval x
  late : ∀ z : X 3, Fold.width ≤ Fold.s z →
    (v.pull Fold.launch).eval z = P.mid.foldData.eval z

end Pieces

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
