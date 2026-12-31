module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Air
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Prime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTotal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Fit

/-!
# The compensated problem

Contracts for the primary cell solution, and for inversion of the primary
cell system in the axial sector. See ADS, §§H and I (design, synthesis).
The contract puts the scalar delay alongside the packet equation, leaving
one time multiplier (as well as phase multipliers). We need this bordered
problem during station correction; the actual time balance there is global
across cells.

* `PrimeLaws` describes this cell as an equilibrium for the model.
* `LaceTheory` gives the linearized solution, as well as some closure and
  size controls at variable width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Mem

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

open WGeo.Prime (pose stem slice)

/-- Equilibrium conditions for the compensated cell. -/
class PrimeLaws [Through] : Prop where
  valid : pose.Valid
  can : stem.can = pose.can
  ears : stem.ears = pose.ears
  carrier : Pose.CarrierOnly stem.X
  lam : stem.lam = 0
  w : stem.w = primaryβ • Pi.single 2 1
  dormant (i) : ¬ stem.Active i → stem.nu i = 0
  pins (i k) : stem.pins i k = 0
  fits : Sheaf.Fits stem.can false (1-a₀) stem.X
  axial : Sheaf.Axial Pose.wind stem.X
  even : EvenZ0 (1-a₀) stem.W
  axial_W : KS2.Axial stem.W
  price : Price (- (c 29 : ℝ)) stem.toBud
  level : |stem.b| ≤ K.logSize
  pot : EvenZ (1-a₀) stem.pot
  axial_pot : KS2.Axial stem.pot
  pot_price : Price 0 stem.pot
  pot_grad : Price 0 (KS2.grad stem.pot)
  packet : stem.G = 0
  miss : miss stem.toBud = 0

namespace Prime

/-- Range of ordinary widths from primary width itself. -/
def widths : Set ℝ := Set.Icc (1-a₀) (1+a₁)

/-- Correction variables in the axial slice, including columns.
Use only the `1,0` time column, plus phases. -/
structure Allowed (p : ℝ) (a : Aux) : Prop where
  lam : a.y.lam = 0
  w : a.y.w = 0
  fits : Sheaf.Fits stem.can false p a.y.X
  axial : Sheaf.Axial Pose.wind a.y.X
  even : EvenZ0 p a.y.W
  axial_W : KS2.Axial a.y.W
  slice : Prime.slice a.y.X a.y.nu
  time (i k) : i ≠ 1 ∨ k ≠ 0 → a.geo i k = 0
  dormant (i) : ¬ stem.Active i → a.phase i = 0

end Prime

open WGeo.Prime (Allowed widths)

class LaceTheory [Through] : Prop where
  slice_zero : slice 0 0
  slice_add {p} (hp : p ∈ widths) {x y : Sheaf} {r s : Word}
    (hx : Sheaf.Fits stem.can false p x) (hy : Sheaf.Fits stem.can false p y) :
    slice x r → slice y s → slice (x+y) (r+s)
  slice_smul {p} (hp : p ∈ widths) {x : Sheaf} {r : Word}
    (hx : Sheaf.Fits stem.can false p x) (k : K) :
    slice x r → slice (k • x) (k • r)
  slice_limit {p} (hp : p ∈ widths) {x : ℕ → Sheaf} {r : ℕ → Word}
    {y : Sheaf} {s : Word}
    (hx : ∀ n, Sheaf.Fits stem.can false p (x n))
    (hy : Sheaf.Fits stem.can false p y)
    (hs : ∀ n, slice (x n) (r n)) :
    Convs x y → Convs r s → slice y s
  /-- Bordered linearization is onto. -/
  solve {p} (hp : p ∈ widths)
    {g m} (fg : Sheaf.Fits stem.can false p g)
    (ax : Sheaf.Axial Pose.wind g)
    (em : EvenZ p m) (am : KS2.Axial m) :
    ∃ a : Aux, Allowed p a ∧
      stem.dG a.y + stem.cols a = g ∧
      difZ miss stem.toBud a.y = m
  /-- Inverse bound (in particular uniqueness on the slice). -/
  cost {p} (hp : p ∈ widths) {a : Aux} (ha : Allowed p a)
    {q : ℝ}
    (hg : Price q (stem.dG a.y + stem.cols a))
    (hm : Price q (difZ miss stem.toBud a.y)) :
    Price (q - c 34) a
  /-- The primary mass is fixed in slice variations. -/
  mass {p} (hp : p ∈ widths) {y : Bud}
    (lam : y.lam = 0)
    (fit : Sheaf.Fits stem.can false p y.X)
    (hs : slice y.X y.nu) :
    difZ Bud.σ stem.toBud y = 0
  air_cost {p} (hp : p ∈ widths) {x : Sheaf} (hx : Sheaf.Fits stem.can false p x)
    {q : ℝ} (hq : Price q x) :
    Price (2*q - c 29) (air x)
  air_even {p} (hp : p ∈ widths) {x : Sheaf} (hx : Sheaf.Fits stem.can false p x) :
    EvenZ p (air x)
  air_axial {p} (hp : p ∈ widths) {x : Sheaf} (hx : Sheaf.Fits stem.can false p x)
    (ha : Sheaf.Axial Pose.wind x) :
    KS2.Axial (air x)
  air_arc {p} (hp : p ∈ widths) {x : K → Sheaf}
    (hx : ∀ t ∈ delta, Sheaf.Fits stem.can false p (x t)) (ha : Arc x)
    {q : ℝ} (hq : ∀ t ∈ delta, Price q (x t)) :
    Arc (fun t => air (x t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
