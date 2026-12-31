module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.AxisKit

/-!
# Ruling coordinates for one color

* `Perch`: a wing with geometry in ordinary (unboosted) ruling coordinates,
  and outer cutoff conditions.
* `View`: add a boost on that ruling chart.

We use this vocabulary for the transition oscillators and other legacy
calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geo DSL Head Axis
open scoped Matrix

variable [Zoom]

/-- Data for a color. -/
structure Perch where
  wing : Wing K
  /-- Chart Jacobian. -/
  J : Coord K → Geo.Mat K
  /-- Length unit (besides the boost scale). -/
  unit : K
  tiny : K
  edge : K
  shutter : Set K4

namespace Perch

variable (d : Perch)

abbrev pos := d.wing.chart.pos

/-- Ordinary area of activity. -/
def tent : Set (Coord K) := {a | Attached d.wing a ∧ d.pos a ∈ d.shutter}

abbrev frame (a : Coord K) := d.wing.pol 0 a

def upper (a : Coord K) : Sym K := d.frame a * (d.frame a)ᵀ

def lower (a : Coord K) : Sym K := clipMat d.tiny (d.upper a)

def quarter (a : Coord K) : K := root (root (d.lower a).det)

def model (a : Coord K) : Geo.Mat K := SW.Rosen.metric (d.lower a)

def volume (a : Coord K) : K := d.quarter a ^ 2

/-- Metric in ordinary coordinates. -/
def field (g : K4 → Geo.Mat K) (a : Coord K) : Geo.Mat K :=
  d.unit⁻¹ ^ 2 • ((d.J a)ᵀ * g (d.pos a) * d.J a)

end Perch

/-- A boosted view, with optional launch origin shift. -/
structure View extends Perch where
  beta : K
  base : Option (Launch K)

namespace View

variable (v : View)

def stretch : K4 := ![v.beta ^ 2, v.beta, v.beta, 1]

def warp (z : K4) : Coord K :=
  let l : Launch K := fun i => v.stretch i.castSucc * z i.castSucc
  (v.base.elim l (· + l), z 3)

theorem warp_fst (z : K4) (i) :
    (v.warp z).1 i = (v.base.getD 0) i + v.stretch i.castSucc * z i.castSucc := by
  simp only [warp]
  cases v.base
  · exact (zero_add _).symm
  · rfl

abbrev hit (z : K4) := v.pos (v.warp z)

abbrev area : Set K4 := v.warp ⁻¹' v.tent

/-- Chart Jacobian with boost. -/
def jac (z : K4) := v.J (v.warp z) * Matrix.diagonal v.stretch

def size := (v.beta * v.unit) ^ 2

/-- Metric in boosted coordinates. -/
def metric (g : K4 → Geo.Mat K) (z : K4) :=
  v.size⁻¹ • ((v.jac z)ᵀ * g (v.hit z) * v.jac z)

/-- Signed volume factor. -/
def signed (z : K4) : K :=
  let d := (v.jac z).det
  clipInv v.tiny d * |d| * v.volume (v.warp z)

/-- Switch. -/
abbrev switch (z : K4) := v.wing.hinge (v.warp z)

end View

variable [Request] [Design] [Forecast] {m : Menu}

namespace Skin

variable (s : Skin m)

/-- One color. -/
def perch (h : Hue m) : Perch where
  wing := s.b.wing h
  J := s.b.jac h
  unit := s.kit.unit
  tiny := s.kit.tiny
  edge := s.edge h
  shutter := s.shutter

def view (r : Score m K) : View :=
  ⟨s.perch r.anchor, s.b.beta r, none⟩

/-- Legacy view. -/
def old (h : Hue m) (origin : Launch K) : View :=
  ⟨s.perch h, s.b.alpha, some origin⟩

theorem view_warp (r) : (s.view r).warp = s.boost r := rfl

theorem view_signed (r η) : (s.lens r η).vol = fun z => ((s.view r).signed z : KC) := rfl

end Skin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
