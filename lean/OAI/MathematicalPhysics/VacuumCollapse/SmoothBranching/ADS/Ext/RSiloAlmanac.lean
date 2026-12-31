module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Desk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Parameters of one compact generation

The compact iteration in the AdS exterior argument uses new parameter
choices for each generation of waves. This file collects frequency scales,
lattice spacings, aperture widths, etc. for one generation (or "year").
See `Almanac` for the raw parameters. For single-step calculations we
use `Slip` with parameters zoomed, i.e. in our field `K`, and also
exponents for the frequency scale and apertures.

Our references in ADS include

* `dann`, `rattach`, `demit` (`Spacing`, time grids),
* `rgeo`, `roptic` (`Swatch`, widths).

These parameters are determined by a calendar, not by the
state. This is useful for

* lists and placement of station gliders, even in a preliminary
  arrangement;
* work for one generation done already as part of the preceding
  generation's exercises;
* recoverable wave prescriptions whose parameters we can regenerate
  at another scale.

Only the vocabulary here; sequences and arithmetic are treated separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra ZoomCalc

/-! ## Time meshes -/

/-- Units of angular frequency in coordinate time.

We use an inherited spacing, and refine for emission and junction work.
Strictly speaking there's also a slow angle for the first year; we have a
screw rule before specialization of that angle. `merged` covers the finest
refinement and the slow frequency, so even on specialization we do get
an ordinary time lattice. -/
structure Spacing (R : Type) where
  inherited : R
  coarse : R
  fine : R
  slow : R
  merged : R

section
variable [Zoom]

/-- Translation `(v,t)` preserving the angles at frequency `f`
and slow frequency `μ`. The passive variable (translated by `v`) is
an angle. At `μ = 0` we just get ordinary periods; at `f = 0` we only
have the slow-angle condition. -/
structure Round (f μ v t : K) : Prop where
  fast : IntK (f*t / (2*K.pi))
  slow : IntK ((v + μ*t) / (2*K.pi))

namespace Round

variable {f μ v t v' t' : K}

theorem zero : Round f μ 0 0 := ⟨by simp, by simp⟩

theorem neg (h : Round f μ v t) : Round f μ (-v) (-t) :=
  ⟨by rw [mul_neg, neg_div]; exact h.fast.neg,
   by rw [mul_neg, ← neg_add, neg_div]; exact h.slow.neg⟩

theorem add (h : Round f μ v t) (h' : Round f μ v' t') :
    Round f μ (v+v') (t+t') :=
  ⟨by rw [mul_add, add_div]; exact h.fast.add h'.fast,
   by rw [mul_add, add_add_add_comm, add_div]; exact h.slow.add h'.slow⟩

theorem sub (h : Round f μ v t) (h' : Round f μ v' t') :
    Round f μ (v-v') (t-t') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

theorem coarsen {g : K} (h : Round f μ v t) (p : 0 < f)
    (dv : IntK (g / f)) : Round g μ v t := by
  refine ⟨?_, h.slow⟩
  rw [← div_mul_cancel₀ g p.ne', mul_assoc, mul_div_assoc]
  exact dv.mul h.fast

/-- A pure time translation on a common refinement. -/
theorem via_common {m : K} (p : 0 < m)
    (dv : IntK (f / m)) (dv' : IntK (μ / m))
    (h : IntK (m*t / (2*K.pi))) : Round f μ 0 t :=
  ⟨by
    rw [← div_mul_cancel₀ f p.ne', mul_assoc, mul_div_assoc]
    exact dv.mul h, by
    rw [zero_add, ← div_mul_cancel₀ μ p.ne', mul_assoc, mul_div_assoc]
    exact dv'.mul h⟩

end Round
end

/-! ## Widths and annual parameters -/

/-- Width scales (in particular, the first two give scales for the
variable aperture). -/
structure Swatch (R : Type) where
  wide : R
  past : R
  narrow : R
  deep : R
  finer : R
  pole : R
  twin : R

variable [Request] [Design] [Forecast]

/-- Parameters of a year. -/
structure Almanac (R : Type) where
  page : Menu
  X : R
  oldPage : Menu
  oldX : R
  /-- Year number, truncated at 31; first year is 0. -/
  age : Fin 32
  odd : Bool
  time : Spacing R
  width : Swatch R

/-- Year in `K`, with exponents (`x` is for the size of `X`,
`fee` for prices of widths). -/
structure Slip [Zoom] extends Almanac K where
  x : ℝ
  old : ℝ
  pos : 0 < x
  fee : Swatch ℝ

abbrev Slip.f [Zoom] (a : Slip) : ℝ := a.x * a.page.ratio

/-! ## Matching raw parameters -/

variable [Zoom]

/-- Correspondence with raw spacings. -/
structure Spacing.Link (a : Spacing K) (r : Hy (Spacing ℝ)) : Prop where
  inherited : Reads a.inherited r.inherited
  coarse : Reads a.coarse r.coarse
  fine : Reads a.fine r.fine
  slow : Reads a.slow r.slow
  merged : Reads a.merged r.merged

structure Swatch.Link (a : Swatch K) (r : Hy (Swatch ℝ)) : Prop where
  wide : Reads a.wide r.wide
  past : Reads a.past r.past
  narrow : Reads a.narrow r.narrow
  deep : Reads a.deep r.deep
  finer : Reads a.finer r.finer
  pole : Reads a.pole r.pole
  twin : Reads a.twin r.twin

structure Almanac.Link (a : Almanac K) (r : Hy (Almanac ℝ)) : Prop where
  page : Ev (r.page = a.page)
  X : Reads a.X r.X
  oldPage : Ev (r.oldPage = a.oldPage)
  oldX : Reads a.oldX r.oldX
  age : Ev (r.age = a.age)
  odd : Ev (r.odd = a.odd)
  time : a.time.Link r.time
  width : a.width.Link r.width

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
