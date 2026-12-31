module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus

/-!
# Calendar

We set out here the scales and lattices of the compact iteration as
functions of its parameters. Arithmetic properties are developed separately.

* `Bell`, `AlmanacTables`: fixed data of the main lane
* `Almanac.make`: yearly parameters at a mark
* `Calendar`, `Calendar.slip`: for use at a desk
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra ZoomCalc Stage

section

variable [Request] [Design] [Block]

/-- Main: slow frequency of the prediction, with denominator. -/
class Bell where
  slow : Hy ℝ
  den : Hy ℝ
  slow_bounds [UIdx] : m^2 ≤ slow ∧ slow ≤ m^(0.5 : ℝ)
  den_bounds [UIdx] : 1 ≤ den ∧ den ≤ (m^4)⁻¹
  int [UIdx] : ∃ z : ℤ, den = z
  int_mul [UIdx] : ∃ z : ℤ, slow * den = z

/-- Main: period multiple and tidal gap scale. -/
class AlmanacTables where
  multiple : Hy ℝ
  gap : Hy ℝ
  multiple_bounds [UIdx] : 1 ≤ multiple ∧ multiple ≤ (m ^ s 225)⁻¹
  int [UIdx] : ∃ z : ℤ, multiple = z
  gap_bounds [UIdx] : m^(2.2 : ℝ) ≤ gap ∧ gap ≤ m^(1.7 : ℝ)

end

variable [Request] [Design] [Forecast] [Block]

namespace Almanac

section
variable [AlmanacTables] [UIdx]

/-- Bridge base sequence. First gentle widths; then a step still
larger than the tidal gap followed by one just below it; finally
the major narrowing for long periods, and a fixed lag. -/
@[expose] def wide (z : Mark) : ℝ :=
  if z.i ≤ 18 then d ^ s (274+z.i)
  else if z.i = 19 then m
  else if z.i = 20 then AlmanacTables.gap * d ^ s 294
  else (z.shift (-19)).X⁻¹

@[expose] def deep (z : Mark) : ℝ :=
  if z.i < 10 then d ^ s (640+z.i)
  else (z.shift (-10)).X⁻¹

/-- Main only. `twin` is a filter scale (outgoing). -/
@[expose] def widths (l : Lane) (z : Mark) : Swatch ℝ :=
  if l = .main then
    { wide := wide z
      past := wide (z.shift (-1))
      narrow := wide (z.shift 4)
      deep := deep z
      finer := deep (z.shift 4)
      pole :=
        if z.i = 0 then d ^ s 299
        else ((z.shift (-1)).X ^ c 84)⁻¹
      twin :=
        if z.i = 0 then (z.X ^ c 78)⁻¹
        else ((z.shift (-1)).X ^ c 80)⁻¹ }
  else ⟨1, 1, 1, 1, 1, 1, 1⟩

end

/-- Round a target denominator: base times a power of two. -/
@[expose] def refined (base target : ℝ) : ℝ :=
  base * 2 ^ ⌈Real.log (target/base) / Real.log 2⌉₊

variable [Bell] [AlmanacTables] [UIdx]

@[expose] def base (l : Lane) (i : ℤ) : ℝ :=
  if l = .main ∧ 0 < i then Bell.den * AlmanacTables.multiple else 1

@[expose] def fine (l : Lane) (z : Mark) : ℝ :=
  (refined (base l z.i) (z.F ^ (3*z.page.v 232.2)))⁻¹

@[expose] def coarse (l : Lane) (z : Mark) : ℝ :=
  (refined (base l z.i) (z.F ^ ((2000:ℝ) / (z.page.v 232.4 : ℝ))))⁻¹

@[expose] def merged (l : Lane) (z : Mark) : ℝ :=
  if l = .main ∧ z.i = 0 then fine l z / Bell.den else fine l z

@[expose] def inherited (l : Lane) (z : Mark) : ℝ :=
  let after := merged l (z.shift (-1))
  if z.i ≤ 0 then 1
  else if l = .main ∧ z.i = 1 then after / AlmanacTables.multiple
  else after

@[expose] def spacings (l : Lane) (z : Mark) : Spacing ℝ where
  inherited := inherited l z
  coarse := coarse l z
  fine := fine l z
  slow := if l = .main ∧ z.i = 0 then Bell.slow else 0
  merged := merged l z

/-- Yearly information. In year zero we use neither the gap nor the
period multiple. -/
@[expose] def make (l : Lane) (z : Mark) : Almanac ℝ where
  page := z.page
  X := z.X
  oldPage := (z.shift (-1)).page
  oldX := (z.shift (-1)).X
  age := ⟨min z.i.toNat 31, by omega⟩
  odd := decide (z.i % 2 = 1)
  time := spacings l z
  width := widths l z

end Almanac

@[expose] def Stage.Input.almanac [Bell] [AlmanacTables] (p : Input) : Almanac ℝ :=
  letI := p.world
  Almanac.make p.lane p.mark

open Desk

/-- A desk set for a year of a lane. Used with the compact speed, bell
and tables. -/
class Calendar [z : Zoom] [Desk] where
  lane : Lane
  world : Hy UIdx
  stage : Ev (0 ≤ here.i)
  start : Ev (here.book.start = @Lane.start _ _ _ lane world)
  first : Ev (here.book.sched.page 0 = firstMenu)
  zoom (h : ¬ Late) : z = Block.zoom
  actual (h : ¬ Late) [u : UIdx] : world = u

variable [Zoom] [Desk]

@[instance_reducible, expose] def Stage.Scenario.calendar [Script] [Compact] [Scenario] :
    Calendar where
  lane := Scenario.lane
  world := Scenario.world
  stage := Scenario.stage
  start := Scenario.clock.mono (fun h => h.start)
  first := Scenario.clock.mono (fun h => h.first)
  zoom := Scenario.zoom
  actual := Scenario.actual

namespace Calendar

open Classical in
@[expose] def readFinite {α : Type} [Inhabited α] (x : Hy α) : α :=
  if h : ∃ y, Ev (x = y) then h.choose else default

@[expose] def readTime (r : Hy (Spacing ℝ)) : Spacing K :=
  ⟨K.of r.inherited, K.of r.coarse, K.of r.fine, K.of r.slow, K.of r.merged⟩

@[expose] def readWidth (r : Hy (Swatch ℝ)) : Swatch K :=
  ⟨K.of r.wide, K.of r.past, K.of r.narrow, K.of r.deep,
   K.of r.finer, K.of r.pole, K.of r.twin⟩

open Classical in
@[expose] def feeOf (x : K) : ℝ :=
  if h : ∃ p, ExactPrice p x then h.choose else 0

@[expose] def fees (w : Swatch K) : Swatch ℝ :=
  ⟨feeOf w.wide, feeOf w.past, feeOf w.narrow, feeOf w.deep,
   feeOf w.finer, feeOf w.pole, feeOf w.twin⟩

variable [Calendar]

@[expose] def scale : K := K.of (fun [_] => @Block.scale _ _ _ world)
@[expose] def dw : ℝ := feeOf scale

variable [Bell] [AlmanacTables]

/-- Raw yearly parameters at offset `i`. -/
@[expose] def raw (i : ℤ) : Hy (Almanac ℝ) :=
  fun [_] => @Almanac.make _ _ _ _ _ _ world lane (here.shift i)

/-- The zoomed yearly parameters at offset `i`. -/
@[instance_reducible, expose] def slip (i : ℤ) : Slip where
  page := menu i
  X := mon (-xw i)
  oldPage := menu (i-1)
  oldX := mon (-xw (i-1))
  age := readFinite (raw i).age
  odd := readFinite (raw i).odd
  time := readTime (raw i).time
  width := readWidth (raw i).width
  x := xw i
  old := xw (i-1)
  pos := xw_pos _
  fee := fees (readWidth (raw i).width)

end Calendar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
