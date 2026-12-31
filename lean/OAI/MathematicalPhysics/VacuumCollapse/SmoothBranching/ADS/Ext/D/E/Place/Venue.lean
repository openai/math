module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Material
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall

/-!
# Calendar geometry

Common docket of cells and slots; appointment intervals (`Zone`); layout,
grazing ranges, clearance guarantees (`Venue`). Prices refer to zoom-long
windows and are non-strict at the quotes, e.g., `mesh`. The widths `py` and
`pp` are budgets for strip and pulse radii.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]

namespace Book

def fare (yr : Slip) := yr.x / (yr.page.v 245 : ℝ)^80

def openSet (yr : Slip) (h : Hall K) : Book :=
  ⟨yr, h.ann, fare yr, h.mz, h.lam⟩

variable (b : Book)

abbrev mesh : ℝ := b.f / (b.page.v 242.69 : ℝ)
abbrev postage : ℝ := b.f / (b.page.v 242.55 : ℝ)
abbrev narrow : ℝ := b.f * Rung.narrow b.page
abbrev clock : ℝ := b.f * Rung.clock b.page
abbrev pad : ℝ := b.f * Rung.pad b.page
abbrev pulse : ℝ := b.f * Rung.pulse b.page

/-- Strip and pulse widths. -/
abbrev py (j : ℝ) : ℝ :=
  b.pad + ((Rung.steps b.page : ℝ) + 1 - j) * (b.f / (b.page.v 242.71 : ℝ))

/-- In the pulse budget, keep an extra step of room at sunset (age J+1). -/
abbrev pp (j : ℝ) : ℝ :=
  b.pulse + ((Rung.steps b.page : ℝ) + 2 - j) * (b.f / (b.page.v 242.6 : ℝ))

abbrev timeUnit : K := b.yr.time.inherited * b.ann.pocketUnit * b.ann.red

end Book

namespace Atlas

variable {b : Book} (a : Atlas b)

def Zone (p : Purpose b.page) (d : K) : Prop :=
  match p with
  | .cut => |d| ≤ 0.20
  | .star j =>
    -0.33 ≤ d - j.val ∧
    if j.val = Rung.steps b.page then 0.125 * b.δ^2 ≤ a.depth d else d - j.val ≤ 0.73
  | .loom j => j.val ≠ 0 ∧ d = j.val

/-- Two cells in neighboring windows, modulo angular turns. -/
def Neighbors (c c' : a.Cell) : Prop :=
  ∃ t : K, Turn t ∧ Price b.d (a.y c - (a.y c' + b.ann.a * t))

structure FieldOK : Prop where
  pos : 0 < a.stretch
  long : 1 ≺ₖ a.stretch
  stretch : Price 0 a.stretch
  hush_pos : 0 < a.hush
  hush_long : 1 ≺ₖ a.hush
  hush : Price 0 a.hush
  clear : a.lamp.Clear b.ann b.w b.d
  δ_le : b.δ ≤ a.lamp.D
  D_le : a.lamp.D ≤ 1.0001 * b.δ
  clock : ExactPrice (-b.clock) a.lamp.L
  time : IntK (2 * K.pi * a.lamp.M / b.timeUnit)

structure SheetOK : Prop where
  eye (c) : a.y c ∈ Glass.eyes b.ann
  angle (c) : b.dial.Ap b.ann 600 (a.y c)
  on_day (c) : a.Zone (a.purpose c) (a.rho c)
  purpose {c j} : a.works c j → a.purpose c = j.purpose
  star {c d} (p) : a.purpose c = .star d → a.works c (.star d p)
  loom {c d} : a.purpose c = .loom d → a.works c (.loom d)
  size : Price (-3*b.d) (tabCard a.Cell)
  int (c j) : IntK (a.lane c j)
  lane (c j) : Price (-b.postage) (a.lane c j)
  pulse (c j) : a.pulse c j ∈ Set.Icc 0.2 0.3
  unique_lane {c c' j j'} : a.Neighbors c c' → a.lane c j = a.lane c' j' → c = c' ∧ j = j'
  unique_pulse {c c' j j'} :
    a.Neighbors c c' → High b.postage (a.pulse c j - a.pulse c' j') → c = c' ∧ j = j'
  cover {p d y} : a.Zone p d → b.dial.Ap b.ann 601 y →
    ∃ c, a.purpose c = p ∧ Price b.mesh (a.rho c - d) ∧
      ∃ t : K, Turn t ∧ Price (b.d + b.mesh) (y - (a.y c + b.ann.a * t))

section
variable (c : a.Cell)

/-- Calendar depth based on Penrose flat depth formula. -/
def deep (q : KV 4) : K :=
  a.lamp.D^2 * ((a.lensAt c).α * q 2 - (a.lensAt c).κ * q 3 ^ 2)

def penDay (q : KV 4) : K :=
  a.toFieldData.day b (a.deep c q)

/-- Calendar placement day; unlike the cohort date, this is continuous. -/
def birth (n : Node b.page) : K :=
  if n.prev?.isSome then n.date.val else a.rho c

def center (n : Node b.page) : KV 4 :=
  ![0, 0, a.x c n, a.s c n]

def OnNode (q : KV 4) (w : ℝ) (n : Node b.page) : Prop :=
  Price w (q 2 - a.x c n) ∧ Price w (q 3 - a.s c n)

/-- Claims about one ray. -/
structure LineOK (r : Ray b.page) : Prop where
  z : Price b.narrow (a.line c r).vZ
  x : Price 0 (a.line c r).vX
  /-- Minimum accessed day (up to depth infinitesimal *before* stretch). -/
  born {q} : q ∈ Glass.patch → High 0 (a.intercept c r q) →
    max (a.birth c r.node - a.penDay c q) 0 ≺ₖ a.stretch⁻¹
  /-- Calendar extent. -/
  bounds {q} : q ∈ Glass.patch → High 0 (a.intercept c r q) → - b.δ^2 ≤ a.deep c q →
    q 3 ≺ₖ a.stretch ∧ q 2 ≺ₖ a.stretch^2
  /-- Later chokes: near a child center. -/
  choke (d) (later : r.node.date < d) {q} : q ∈ Glass.patch →
    ∀ {w : ℝ}, 0 < w → Price w (a.intercept c r q) → Price w (a.penDay c q - d.val) →
      ∃ arm, a.OnNode c q w (Node.kid r arm d later)

/-- Claims about one job. -/
structure TurfOK (j : Job b.page) : Prop where
  line {r} : r.node.job = j → a.LineOK c r
  slope {r r' : Ray b.page} : r.node.job = j → r'.node.job = j → r ≠ r' →
    Low 0 ((a.line c r).vX - (a.line c r').vX)
  root : a.s c (.root j) = 0
  center {n : Node b.page} : n.job = j → Price 0 (a.center c n)
  depth {n : Node b.page} : n.job = j → a.deep c (a.center c n) = a.depth (a.birth c n)
  prev {n : Node b.page} : n.job = j → ∀ {r arm}, n.prev? = some (r, arm) →
    a.intercept c r (a.center c n) = 0
  incidence {n : Node b.page} {r : Ray b.page} : n.job = j → r.node.job = j →
    High 0 (a.intercept c r (a.center c n)) → r.node = n ∨ ∃ arm, n.prev? = some (r, arm)
  triple {r r' r'' : Ray b.page} : r.node.job = j → r'.node.job = j → r''.node.job = j →
    r ≠ r' → r' ≠ r'' → r ≠ r'' → ∀ {q w}, 0 < w →
      Price w (a.intercept c r q) → Price w (a.intercept c r' q) → Price w (a.intercept c r'' q) →
        ∃ n : Node b.page, n.job = j ∧ a.OnNode c q w n
  exit {r r' : Ray b.page} : r.node.job = j → r'.node.job = j → ∀ {q}, q ∈ Glass.patch →
    |a.deep c q| ≤ 1e-4 * b.δ^2 →
    High 0 (a.intercept c r q) → High 0 (a.intercept c r' q) → r = r'

end

/-- Calendar geometry assembled. -/
structure Venue : Prop extends a.FieldOK, a.SheetOK where
  read : a.Readable
  turf {c j} : a.works c j → a.TurfOK c j
  lit (c) : (a.lensAt c).Lit b.ann b.w b.d a.lamp
  y_eq (c) : (a.lensAt c).y = a.y c

end Atlas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
