module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long.ClosedLong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeDefs

/-!
# A seam criterion

In the long-box criterion for the reflecting limit one can use a
wedge and box meeting in spatial data. Use seam charts in temporal
Cartan gauge.

Result: `Seam.Theory`, both the closed and open versions. Then apply
`Long.Theory` as before.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Cartan Static Quiet Filter Set CEFE
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace Region

variable (b : Region)

/-- The box. -/
def north : Set (V 4) := {p ∈ b.K | 0 ≤ p 0}

/-- Wedge: include any seam it abuts, even at points of pinching. -/
def south : Set (V 4) := closure {p ∈ b.K | p 0 < 0}

/-- Horizontal bottom. -/
def foot (x : V 3) := tx (b.H x) x

end Region

namespace Seam

/-- Field regularity at a point. -/
structure Smooth (c : Cap) (p : V 4) : Prop where
  sliced : Sliced (c.g p)
  metric : ContDiffAt ℝ ∞ c.g p
  omega : ContDiffAt ℝ ∞ c.Ω p
  divided : ContDiffAt ℝ ∞ c.d p

/-- Same fields at a point. -/
structure Same (c a : Cap) (p : V 4) : Prop where
  metric : c.g p = a.g p
  omega : c.Ω p = a.Ω p
  divided : c.d p = a.d p

/-- Temporal-gauge collar property at seam point p. `D` is the upper region
on which we require equations (and hence the cut of D is where we require
spatial matching). `D = north` in the closed case, `D = univ` in the
open case (matching on the whole cut through the corner locally).

b.c: box-side fields. a: wedge-side fields.
u, l: unsplit Cartan presentations in the seam chart; temporal Cartan
component on T=(1,v) prescribed in common. -/
def Collar (b : Region) (a : Cap) (D : Set (V 4)) (p : V 4) : Prop :=
  ∃ (u l : V 4 → Raw) (v : V 4 → V 3), ∀ᶠ y in 𝓝 p,
    ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ l y ∧ ContDiffAt ℝ ∞ v y ∧
    applyT (v y) (u y).A = applyT (v y) (l y).A ∧
    (y ∈ D →
      Thread (u y).cof (v y) ∧
      unsplitAt u y 0 = 0 ∧ unsplitAt l y 0 = 0 ∧
      Same (cap u) b.c y ∧ Same (cap l) a y ∧
      (y 0 = 0 → (u y).spatial = (l y).spatial))

def Normal (b : Region) (a : Cap) (p : V 4) : Prop :=
  cot (a.g p) (df b.s p) (df b.s p) < 0 ∧
    cot (a.g p) dt (df b.s p) < 0

/-- The raw pieces, before even spatial matching. See Long for gauges.

Bottom data: on horizontal through radius R (with slight margin) prescribe
given data in Cartesian labels, from a on wedge part (including any point of
bottom in south), b.c elsewhere. In this version choose gap gauge L=1
around any horizontal footprint off south.

`south_shape` uses a seam chart with a through the seam (using only t≤0 here);
thus where the horizontal bottom and seam meet, Ω>0 locally even into a
horizontal margin. -/
structure Pieces (b : Region) (a : Cap) (d : Data) : Prop where
  closed : IsClosed b.K
  compact_part : IsCompact {p ∈ b.K | ρ p ≤ 10 * b.R}
  north_regular {p} : p ∈ b.north → ∀ᶠ y in 𝓝 p, Smooth b.c y
  south_solution {p} : p ∈ b.south → ∀ᶠ y in 𝓝 p, a.Vacuum ∞ y
  south_shape {p} : p ∈ b.south → ∀ᶠ q in 𝓝 p,
    q 0 ≤ 0 → (q ∈ b.K ↔ 0 ≤ b.s q ∧ 0 ≤ a.Ω q)
  south_scri {p} : p ∈ b.south → a.Ω p = 0 → Outflow a a.Ω p
  wedge {p} : p ∈ b.K → p 0 < 0 → NullPair (a.g p)

  cd_H : ContDiff ℝ ∞ b.H
  H_nonpos (x) : b.H x ≤ 0
  cd_L : ContDiff ℝ ∞ b.L
  L_pos (x) : 0 < b.L x
  L_inner (x) : b.foot x ∉ b.south → b.L x = 1
  horizontal (x) : b.foot x ∈ b.K
  free {x} : tx 0 x ∈ b.K → tx 0 x ∉ b.south → b.H x = 0
  normal_south {p} : b.s p = 0 → p ∈ b.south → Normal b a p
  normal_inner {p} : b.s p = 0 → p ∉ b.south → Normal b b.c p
  inner {x} : rad x ≤ b.R → ∀ᶠ y in 𝓝 x,
    (b.foot y ∈ b.south → a.Ω (b.foot y) = 1 ∧
      Coord.sliceData (Coord.pullback b.atHeight a.physical) 0 y = d y) ∧
    (b.foot y ∉ b.south → b.c.Ω (tx 0 y) = 1 ∧ Coord.sliceData b.c.physical 0 y = d y)

  radius : 20000 < b.R
  far_shape {p} : b.R ≤ ρ p →
    (p ∈ b.K ↔ 0 ≤ b.far p 0 ∧ b.far p 0 ≤ F 1 (sp p))
  far_wedge {p} : p ∈ b.K → b.R ≤ ρ p → p 0 < 0
  far_model {p} : p ∈ b.K → b.R ≤ ρ p →
    a.g =ᶠ[𝓝 p] b.farMetric ∧ a.Ω =ᶠ[𝓝 p] b.farΩ

/-- Quiet version with spatial seam. Use for past/cone case of `Long.Theory`. -/
structure ClosedInput (b : Region) (a : Cap) (d : Data) : Prop
    extends Pieces b a d, PastShape b.c b.north b.v where
  equations {p} : p ∈ interior b.north → 0 < b.c.Ω p → b.Solves p
  collar {p} : p ∈ b.south → p 0 = 0 → Collar b a b.north p

/-- Top version with spatial seam through edge (e.g., static germ near
the corner, spatial match on physical parts). -/
structure OpenInput (b : Region) (a : Cap) (d : Data) : Prop
    extends Pieces b a d where
  shape {p} : p ∈ b.north →
    ∀ᶠ q in 𝓝 p, q ∈ b.north ↔ 0 ≤ q 0 ∧ 0 ≤ b.c.Ω q ∧ 0 ≤ b.w q
  scri {p} : p ∈ b.north → b.c.Ω p = 0 → Outflow b.c b.c.Ω p
  smooth {p} : p ∈ b.K → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ b.w q
  before {p} : p ∈ b.south → 0 < b.w p
  top {p} : p ∈ b.north → b.w p = 0 →
    0 < p 0 ∧ 0 < Coord.gradUp b.c.g b.w p 0 ∧
      bil (b.c.g p) (Coord.gradUp b.c.g b.w p) (Coord.gradUp b.c.g b.w p) < 0
  equations {p} : p ∈ b.north → ∀ᶠ y in 𝓝 p, b.c.Vacuum ∞ y
  collar {p} : p ∈ b.south → p 0 = 0 → Collar b a univ p

/-- Spatial seam criterion: the pieces fit, giving exact whole fields of
the kind to which `Long.Theory` applies. -/
class Theory : Prop where
  glueClosed {b : Region} {a d} : ClosedInput b a d →
    ∃ c, Region.Cone { b with c } d ∧
      (∀ p ∈ b.north, Same c b.c p) ∧ (∀ p ∈ b.south, Same c a p)
  glueOpen {b : Region} {a d} : OpenInput b a d →
    ∃ c, Region.Top { b with c } d ∧
      (∀ p ∈ b.north, Same c b.c p) ∧ (∀ p ∈ b.south, Same c a p)

end Seam

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long
