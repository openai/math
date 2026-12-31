module

public import OAI.MathematicalPhysics.NewtonianGravity.Triple.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Packing

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two

variable {d : ℕ}
open Triple Geographic Final

/-- A split and a bracket for inner radius. The bracket serves only to select
the local branch. -/
structure EpochCut where
  split : Split
  lo : ℝ
  hi : ℝ

namespace EpochCut

/-- Generic input: masses, energy, spin, reduced coordinates (angular then radial). -/
abbrev Vars (d : ℕ) := M × ℝ × ℝ × Port d

def vars (x : EpochLoc d) : Vars d :=
  (x.2.1.mass, x.1, x.2.1.1, pcRead d x.2.2)

/-- Allowed instantaneous angular and radial coordinates at positive spin. -/
structure Admissible (j : ℝ) (z : Port d) : Prop where
  outer : 0 < z.2.1
  area : |Center.area d z.1| < j

theorem Admissible.pos {j : ℝ} {z : Port d} (h : Admissible j z) : 0 < j :=
  (abs_nonneg _).trans_lt h.area

/-- State before solving for inner radius. -/
def trial (j : ℝ) (z : Port d) (ρ : ℝ) : Pt d :=
  apoState (reduced 0 j z.1) z.2 ρ

def raw (v : Vars d) (ρ : ℝ) : Pt d := trial v.2.2.1 v.2.2.2 ρ

variable (c : EpochCut)

def energy (v : Vars d) (ρ : ℝ) : ℝ := c.split.H v.1 (raw v ρ)

/-- Domain for reconstruction: the energy equation for binary radius
is transverse (ordinary apocenter) on a whole bracket and changes sign. -/
structure Good (v : Vars d) : Prop where
  mass : v.1.Pos
  adm : Admissible v.2.2.1 v.2.2.2
  lo_pos : 0 < c.lo
  lt : c.lo < c.hi
  apo : ∀ ρ ∈ Set.Icc c.lo c.hi, c.split.IsApo v.1 (raw v ρ)
  left : c.energy v c.lo < v.2.1
  right : v.2.1 < c.energy v c.hi

def HasRadius (v : Vars d) (ρ : ℝ) : Prop :=
  ρ ∈ Set.Ioo c.lo c.hi ∧ c.energy v ρ = v.2.1

/-- Inner radius from energy equation. -/
def radius (v : Vars d) : ℝ :=
  Classical.epsilon (c.HasRadius v)

/-- Epoch cut in split coordinates. -/
def decode (v : Vars d) : Pt d := raw v (c.radius v)

/-- Epoch cut in global split A coordinates. -/
def decodeA (v : Vars d) : Pt d := c.split.change .A v.1 (c.decode v)

/-! ### Use with normalized masses -/

/-- Epoch cut domain. -/
def Valid (x : EpochLoc d) : Prop := c.Good (vars x)

/-- Cut point in split coordinates. -/
def pt (x : EpochLoc d) : Pt d := c.decode (vars x)

/-- Cut point in global split A coordinates. -/
def state (x : EpochLoc d) : Pt d := c.decodeA (vars x)

/-- Domain at energy `-1/2`. -/
def At (x : Loc d) : Prop := c.Valid (-1 / 2, x)

/-- Cut point at energy `-1/2`, in global split A coordinates. -/
def here (x : Loc d) : Pt d := c.state (-1 / 2, x)

theorem Valid.param {c : EpochCut} {x : EpochLoc d} (h : c.Valid x) : x.2.1.Valid :=
  ⟨(Good.adm h).pos, Good.mass h⟩

theorem At.param {c : EpochCut} {x : Loc d} (h : c.At x) : x.1.Valid :=
  Valid.param h

/-! ### Reading epoch coordinates -/

open scoped RealInnerProductSpace

/-- Input for reading a cut from a split state: outer point
in a good longitude patch (central azimuth `θ`), directions not antipodes. -/
structure Readable (θ : ℝ) (x : Pt d) : Prop where
  outer : 0 < ⟪axis d 0, azimuth d (-θ) x.1.1⟫
  inner : x.1.2 ≠ 0
  stereo : -1 < ⟪unitDir x.1.1, unitDir x.1.2⟫

/-- Read longitude from point in split coordinates. -/
def readLon (θ : ℝ) (x : Pt d) : ℝ := longitude θ (outerRay x).1

/-- Read reduced coordinates from point in split coordinates. -/
def read (θ : ℝ) (x : Pt d) : Port d :=
  ((fullInv θ (rays x)).2, outerRad x)

end EpochCut
end OAI.MathematicalPhysics.NewtonianGravity.Two
