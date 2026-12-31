module

public import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
public import OAI.MathematicalPhysics.NewtonianGravity.One.LayoutBasic
public import OAI.MathematicalPhysics.NewtonianGravity.VolumeDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TCore

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One
open Three
open scoped FastNormed FastBox FastVolume

/-- Group coordinates, shape (unscaled ξ), and spinor deviation. -/
abbrev Seat (p d : ℕ) := (Gr d × Shape p d) × Spinor d

/-- Section coordinates at fixed energy and angular momentum. -/
abbrev Tile (D : Dim) := Seat D.p D.d × D.Z

/-- Coordinates at fixed energy. -/
abbrev Spread (D : Dim) (F : Type) := (Biv D.d × Seat D.p D.d) × F

/-- Energy, angular level, seat, and last block. -/
abbrev View (D : Dim) (F : Type) := ℝ × Spread D F

variable {p d : ℕ}

abbrev Seat.gr (c : Seat p d) := c.1.1
abbrev Seat.xi (c : Seat p d) := c.1.2
abbrev Seat.beta (c : Seat p d) := c.2

/-- With shape and spinor at their centers. -/
def Seat.center (p : ℕ) (g : Gr d) : Seat p d := ((g, 0), 0)

abbrev Desk (p d : ℕ) := Y (Fin p) d × Spinor d

-- Memoize the standard structures for use with the FastBox and FastVolume scopes.
scoped instance (priority := 1001) : FastBox (Seat p d) := inferInstance
scoped instance (priority := 1001) : FastBox (Desk p d) := inferInstance
scoped instance (priority := 1001) : FastVolume (Seat p d) := inferInstance
scoped instance (priority := 1001) : FastVolume (Desk p d) := inferInstance

namespace Gr

def atZeta (d : ℕ) (ζ : ℝ) : Gr d := (0, 1, ζ)

/-! ### Removing rotation and velocity similarity

`reset` acts by the **fixed similarity** removing those components of `g`.
It does not change ζ.
-/

variable (g : Gr d)

def R : V d →L[ℝ] V d := ContinuousLinearMap.adjoint g.Q

def reset (h : Gr d) : Gr d :=
  left g.R g.sigma⁻¹ 1 h

def resetY {κ : Type} [Fintype κ] : Y κ d →L[ℝ] Y κ d :=
  (Y.act g.R).comp (Y.scale (g.sigma ^ 2) g.sigma⁻¹)

def resetAng : Biv d →L[ℝ] Biv d :=
  g.sigma • wedgeMap g.R

def resetEnergy (e : ℝ) : ℝ :=
  e / g.sigma ^ 2

def resetSpinor : Spinor d →L[ℝ] Spinor d :=
  Real.sqrt g.sigma • Spinor.mul (Spinor.cayley (-g.rot))

def resetBase : Desk p d →L[ℝ] Desk p d :=
  g.resetY.prodMap g.resetSpinor

def resetSeat (c : Seat p d) : Seat p d :=
  ((g.reset c.gr, c.xi), c.beta)

def resetFull (x : Biv d × Seat p d) : Biv d × Seat p d :=
  (g.resetAng x.1, g.resetSeat x.2)

end Gr

def Seat.rep (c : Seat p d) : Seat p d :=
  ((Gr.atZeta d c.gr.zeta, c.xi), c.beta)

/-- Group weight: ratio of seat flux density to the one at the representative. Written
as a Jacobian ratio so that the choice of group coordinates is unimportant. This is
the σ and rotation factor of §J.2 (with actual σ coordinates), not including 1/ζ. -/
def Gr.weight (p : ℕ) (g : Gr d) : ℝ :=
  jac (fderiv ℝ g.resetFull (0, Seat.center p g)) /
    (g.sigma ^ d * jac (g.resetBase (p := p)))

structure Enc (D : Dim) where
  L : ℝ
  speed : ℝ
  y₀ : Y D.Ext D.d
  w₀ : Spinor D.d
  sign : ℝ
  S : ℝ → Desk D.p D.d → ℝ
  embed : Bool → ℝ → Desk D.p D.d → D.Z → Phase D.Body D.d

namespace Enc

variable {D : Dim} (r : Enc D)

/-- Spinor, in encounter units and raw orientation (also in reflected installations). -/
def w (c : Seat D.p D.d) : Spinor D.d :=
  (Real.sqrt c.gr.sigma)⁻¹ • Spinor.mul (Spinor.cayley c.gr.rot) (r.w₀ + c.beta)

/-- `a` is total angular momentum in **flight** units. -/
def extAng (a : Biv D.d) (c : Seat D.p D.d) : Biv D.d :=
  a - r.L⁻¹ • (r.w c).J

/-- Sticking array, in physical orientation. -/
def y (a : Biv D.d) (c : Seat D.p D.d) : Y D.Ext D.d :=
  makeY r.y₀ c.xi c.gr (r.extAng a c)

def base (a : Biv D.d) (c : Seat D.p D.d) : Desk D.p D.d :=
  (r.sign • r.y a c, r.w c)

/-- Reparameterized input or output embedding. -/
def state (side : Bool) (e : ℝ) (x : Spread D D.Z) : Phase D.Body D.d :=
  r.embed side e (r.base x.1.1 x.1.2) x.2

/-- Density in seat and virtual coordinates before scaling factors. Independent of
virtual coordinates (and identical for input and output). -/
def rho (e : ℝ) (a : Biv D.d) (c : Seat D.p D.d) : ℝ :=
  jac (fderiv ℝ (Function.uncurry r.base) (a,c)) * (r.S e (r.base a c)) ^ D.d

/-- Exterior and section scaling (before angular conditioning). -/
def fullFactor : ℝ :=
  r.L ^ (D.d * D.p) / r.speed ^ (D.d * (D.p + 2) - 1)

/-- Joint scaling in physical units. -/
def factor : ℝ :=
  r.fullFactor * (r.speed / r.L) ^ bivDim D.d

def density (e : ℝ) (a : Biv D.d) (c : Seat D.p D.d) : ℝ :=
  r.factor * r.rho e a c

/-- Seat flux at fixed energy and angular momentum, in physical units. -/
def flux (e : ℝ) (a : Biv D.d) : MeasureTheory.Measure (Tile D) :=
  MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (r.density e a x.1))

def pack (a : Biv D.d) : Tile D → D.Box := Prod.map (r.base a) id

def unseat (b : Desk D.p D.d) : Seat D.p D.d :=
  let v := r.sign • b.1
  let g := readGr r.y₀ v
  ((g, readXi r.y₀ v), g.resetSpinor b.2 - r.w₀)

def unpack : D.Box → Tile D := Prod.map r.unseat id

def unbase (b : Desk D.p D.d) : Biv D.d × Seat D.p D.d :=
  (r.L⁻¹ • D.J r.L⁻¹ b, r.unseat b)

end Enc

end OAI.MathematicalPhysics.NewtonianGravity.One
