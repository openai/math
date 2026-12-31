module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Menu

/-!
# Printing ordinary palettes

For a given menu we set up a staff. We allocate a large number of
batches (of each type); the same stamp can be used on many different
lanes. The layout of the lanes in a batch:

* solo: the six velocities of bchirp (two-leaf power response). They
  need not be collinear.
* transaction:
  * physical: one configuration with four offsets, all polarization
    tuples;
  * optical: one configuration with many different directions for its
    near-collinear velocities. In each direction, take many values
    of the shim parameter and again use all polarization tuples.

The resulting templates let us build the stencils for the amplitude
dictionaries in bchirp. Payment offsets for physical transactions
use **three** nonzero symmetric matrices so as not to assume a
special choice of one of the ruler calibration tensors.

This file gives the recipes over any field extending the reals.
Apart from the choice of families and menu, one supplies to `build`
the knobs for this color. Each knob is supposed to give the small
positive scale at a particular index of the width hierarchy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

/-! ## Layout -/

abbrev Pols := Fin 24 → Fin 2

/-- Lane shapes. -/
inductive Shape (lines nodes : ℕ) where
  | solo (i : Fin 6)
  | phys (offset : Fin 4) (pol : Pols)
  | optic (line : Fin lines) (node : Fin nodes) (pol : Pols)
  deriving DecidableEq, Fintype

def Shape.isSolo {l n : ℕ} : Shape l n → Bool
  | .solo .. => true
  | .phys .. | .optic .. => false

section Layout

variable [Request] [Design] [Forecast] (m : Menu)

/-- Number of batches of each type. -/
abbrev size := 32 * m.v 241.5

/-- Reserve for angular matching degree. -/
abbrev maxDegree := 2 * m.v 241.5 + 1

/-- Reserve for stencil polynomial annihilation order. -/
abbrev stop := m.v 241.75

/-- Number of optical lines. -/
abbrev lines := maxDegree m + 1

/-- Number of optical nodes per line. -/
abbrev samples := stop m + maxDegree m + 4

/-- Shape type at this menu. -/
abbrev Form := Shape (lines m) (samples m)

private abbrev Address := Fin (size m) × Form m

/-- Number of lanes. -/
@[no_expose] def lanes := Nat.card (Address m)

@[no_expose] def layout : Fin (lanes m) ≃ (Fin (size m) × Form m) :=
  (Finite.equivFin (Address m)).symm

def staff : Staff where
  size := size m
  lanes := lanes m
  batch l := ((layout m l).2.isSolo, (layout m l).1)

/-- The lane for the given menu, batch and shape. -/
def lane (b : Fin (size m)) (p : Form m) : (staff m).Lane :=
  (layout m).symm (b, p)

/-- The shape of a lane. -/
def shape (l : (staff m).Lane) : Form m := (layout m l).2

theorem batch_lane (b : Fin (size m)) (p : Form m) :
    (staff m).batch (lane m b p) = (p.isSolo, b) :=
  congrArg (fun a => (a.2.isSolo, a.1)) ((layout m).apply_symm_apply (b, p))

theorem solo_lane (b : Fin (size m)) (p : Form m) :
    (staff m).solo (lane m b p) = p.isSolo :=
  congrArg Prod.fst (batch_lane m b p)

theorem shape_lane (b : Fin (size m)) (p : Form m) :
    shape m (lane m b p) = p :=
  congrArg Prod.snd ((layout m).apply_symm_apply (b, p))

theorem lane_shape (l : (staff m).Lane) :
    lane m ((staff m).batch l).2 (shape m l) = l :=
  (layout m).symm_apply_apply l

@[elab_as_elim]
theorem laneCases {motive : (staff m).Lane → Prop} (l : (staff m).Lane)
    (lane : ∀ b p, motive (lane m b p)) : motive l := by
  rw [← lane_shape m l]
  apply lane

end Layout

/-! ## Recipes -/

variable {A : Type} [Field A]

/-- Off-micro frequencies from highest (component zero) to lowest. -/
def offIndex (i : Fin 3) : ℕ := 80000 - i.val * 10000

/-- Issue the settings from small positive scales. -/
def dials (knobs : ℕ → A) : Dials A where
  ζ := knobs 100
  B := (knobs 1000)⁻¹
  τ := knobs 20000
  ψ := (knobs 50000)⁻¹
  off i := (knobs (offIndex i))⁻¹
  slot := (knobs 100000)⁻¹
  hc := knobs 120000
  q := knobs 160000
  n := (knobs 200000)⁻¹
  α := knobs 400000
  clip := knobs 600000

/-- Six isolated velocities: `(0,0),(1,0),(2,0),(0,1),(0,2),(1,1)`. -/
def iso : Fin 6 → Fin 2 → A
  | 1, j => if j = 0 then 1 else 0
  | 2, j => if j = 0 then 2 else 0
  | 3, j => if j = 1 then 1 else 0
  | 4, j => if j = 1 then 2 else 0
  | 5, _ => 1
  | _, _ => 0

/-- Matrix opening the family, with limiting line direction `(1,v)`. -/
def yaw (ζ v : A) : Mat A :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then v else ζ)

/-- Its inverse, for nonzero opening. -/
def unyaw (ζ v : A) : Mat A := yaw ζ⁻¹ (-(ζ⁻¹ * v))

/-- Four offsets for physical transactions: zero, 00, 11, and 01+10. -/
def offset (small : A) (d : Fin 4) : Mat A :=
  Matrix.of fun i j =>
    if d = (if i ≠ j then 3 else if i = 0 then 1 else 2) then small else 0

/-- Solo template. -/
def soloPaint (i : Fin 6) : Paint A where
  t _ := iso i
  wt _ := 1
  solve := 0
  D := 0
  optic := false
  pol := 0

variable [Algebra ℝ A] [Press]

/-- Transaction template with parameters. -/
def txnPaint (ζ v d : A) (D : Mat A) (optic : Bool) (pol : Pols) : Paint A where
  t := (Press.family optic).velocities (yaw ζ v)
  wt := (Press.family optic).weights d
  solve := (Press.family optic).solver (unyaw ζ v)
  D := D
  optic := optic
  pol := pol

/-- Palette according to lane shape. -/
def paint {l n : ℕ} (ζ q small : A) : Shape l n → Paint A
  | .solo i => soloPaint i
  | .phys d pol => txnPaint ζ 0 0 (offset small d) false pol
  | .optic line node pol =>
    txnPaint ζ (line.val : A) (q * (node.val + 1 : A)) 0 true pol

variable [Request] [Design] [Forecast] (m : Menu)

/-- Build a mill. -/
def build (knobs : ℕ → A) : Mill (staff m) A where
  toDials := dials knobs
  paint l := paint (dials knobs).ζ (dials knobs).q (knobs 150) (shape m l)
  tests := m.v 241.5

theorem paint_lane (knobs : ℕ → A) (b : Fin (size m)) (p : Form m) :
    (build m knobs).paint (lane m b p) =
      paint (dials knobs).ζ (dials knobs).q (knobs 150) p :=
  congrArg (paint _ _ _) (shape_lane m b p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print
