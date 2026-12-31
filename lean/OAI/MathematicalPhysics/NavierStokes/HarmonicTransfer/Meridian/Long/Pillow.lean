module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.PlaneCoordinatesAndAreaCalculus
public import OAI.Analysis.AsymptoticField.StandardScale.Definition
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.NI

/-!
# Torus presentation of a disk

For Paper II A3.2. The model uses a branched disk, obtained by taking
the pillowcase quotient of a flat torus and blowing up one branch
point to the boundary. This file specifies that projection in terms
of its fibers and its regularity in elementary charts.

Area density here is **uniform on the torus itself**. Compared
to the manuscript we have straightened the singular area density,
and use the corresponding power radii in the center charts.
See Quilt/ for the construction of the presentation; here are the
interface and related torus vocabulary also used at the packing stage.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Long

open Analysis.AsymptoticField Set

variable [Scale]

/-- Deck lattice ℤ², i.e., the integer points in the covering plane. -/
def Deck (x : Plane) : Prop := x.1 ∈ cInt ∧ x.2 ∈ cInt

/-- A branch center: a fixed point of negation on the torus. -/
def Center (x : Plane) : Prop := Deck (x + x)

/-- Representatives of the three inner centers. -/
def pin (i : Fin 3) : Plane :=
  if i = 0 then (1 / 2, 0) else if i = 1 then (0, 1 / 2) else (1 / 2, 1 / 2)

/-- Away from the centers in ordinary scales. -/
def Clear (x : Plane) : Prop := ∀ c, Center c → 1 ≼ₐ rad (x - c)

def LatticePeriodic {X} (f : Plane → X) := ∀ x, Deck x → Function.Periodic f x

/-- Away from centers by an inverse polylogarithm. -/
def PClear (x : Plane) : Prop := ∀ c, Center c → 1 ≼ₚ rad (x - c)

/-- Point with squared radius `t` and twice the angle of `z` (t nonnegative, z nonzero). -/
def double (t : 𝓡) (z : Plane) : Plane := (csqrt t / rsq z) • cmul z z

/-- Inner parameter: same radius, double the angle. -/
def bud (x : Plane) : Plane := double (rsq x) x

/-- Boundary model in a punctured neighborhood of zero, with Jacobian 2k. -/
def brim (k : 𝓡) (x : Plane) :=
  double (1 - k * rsq x) (mirror x)

structure Pillow where
  /-- Disk projection, used off Deck. -/
  proj : Plane → Plane
  /-- Area factor. -/
  J : 𝓡
  /-- Inner charts: from bud coordinate into the disk, near each mark. -/
  budChart : Fin 3 → Plane → Plane
  /-- Radius for center charts. -/
  size : 𝓡

namespace Pillow

def mark (p : Pillow) (i : Fin 3) := p.proj (pin i)

/-- Half the area factor. -/
def ratio (p : Pillow) := p.J / 2

def anchor (p : Pillow) := p.proj (0, -(1 / 4))

/-- Radius of the image of the horizontal circle at -(1/4). -/
def latitude (p : Pillow) := rad p.anchor

/-- Local shape and regularity, including the center formulas. -/
structure Local (p : Pillow) : Prop where
  J_pos : 0 < p.J
  J_bdd : p.J ≼ₐ 1
  J_fat : 1 ≼ₐ p.J
  deck (x : Plane) {k : Plane} (hk : Deck k) : p.proj (x + k) = p.proj x
  even (x : Plane) : p.proj (-x) = p.proj x
  avr {x} (hx : Clear x) : AvRegAt p.proj x
  size_bounds : p.size ∈ Ioc 0 (1 / 10)
  size_fat : 1 ≼ₐ p.size
  bud_chart (i) {x} (hx : rad x < p.size) :
    p.proj (pin i + x) = p.budChart i (bud x)
  bud_avr (i) {y} (hy : rad y < p.size) : AvRegAt (p.budChart i) y
  brim_range : p.ratio * p.size ^ 2 ≤ 1 / 2
  brim_chart {x} (hx : rad x < p.size) (hne : x ≠ 0) :
    p.proj x = brim p.ratio x

/-- Global consequences (given also local orientation hypotheses). -/
structure Global (p : Pillow) : Prop where
  fiber {x y} (hx : ¬ Deck x) (hy : ¬ Deck y) :
    p.proj x = p.proj y ↔ Deck (x - y) ∨ Deck (x + y)
  inside {x} (hx : ¬ Deck x) : rsq (p.proj x) < 1
  depth_bound : ∃ C, Limited C ∧ ∀ x, cmag x ≤ 1 / 2 → x ≠ 0 →
    1 - rsq (p.proj x) ≤ C * rsq x ∧ rsq x ≤ C * (1 - rsq (p.proj x))
  onto {y} (hy : rsq y < 1) : ∃ x, ¬ Deck x ∧ p.proj x = y
  reg : RegularOn p.proj {x | ¬ Center x}

/-- Full specification for use in the program and packing constructions. -/
structure Good (p : Pillow) : Prop extends Local p, Global p where
  area {x} (hx : ¬ Center x) : jac p.proj x = p.J
  bud_area (i) {y} (hy : rad y < p.size) : jac (p.budChart i) y = p.J / 2
  equator (s : 𝓡) : p.proj (s, -(1 / 4)) = rot (-s) p.anchor

end Pillow

/-!
## Cat map of the auxiliary torus

In Paper II A3 and A5 the auxiliary cat map on the cover is
$(x,y)\mapsto (101x+10y,10x+y)$. Here are its eigenframe, its
expanding factor and its continuous interpolation. Use at
times archimedeanly at most logarithmic in the scale parameter.
-/

/-- Slope of the unstable direction. -/
def tilt : 𝓡 := csqrt 26 - 5

/-- Unstable unit vector. -/
def eu : Plane := (csqrt (1 + tilt ^ 2))⁻¹ • (1, tilt)

/-- Stable unit vector. -/
def ev : Plane := perp eu

def projCL (a : Plane) : Plane →L[𝓡] 𝓡 :=
  a.1 • ContinuousLinearMap.fst .. + a.2 • ContinuousLinearMap.snd ..

def u : Plane →L[𝓡] 𝓡 := projCL eu

def v : Plane →L[𝓡] 𝓡 := projCL ev

/-- Expanding factor B in Paper II. -/
def base : 𝓡 := 101 + 10 * tilt

def advance (t : 𝓡) : 𝓡 := cexp (clog base * t)

def stretch (a b : 𝓡) : Plane →L[𝓡] Plane :=
  a • u.smulRight eu + b • v.smulRight ev

/-- Interpolation on the plane, time normalized so the matrix C occurs at t=1. -/
def cat (t : 𝓡) : Plane →L[𝓡] Plane :=
  stretch (advance t) (advance t)⁻¹

end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
