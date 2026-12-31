module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Trio.ScreenTrio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Dust
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs

/-!
# Polarizations of the mixed dust residual (Canon.6)

We evaluate the leading mixed residual on exact null trio splits.
The TT slope formula ensures independent polarizations for screen programming.
Results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Packet PS
open scoped Matrix Matrix.Norms.Elementwise

/-- Inputs of `Canon.columnDust`, with LF covectors in unit normalization
when assuming `Regular`. -/
abbrev DustArgs := Ten ℝ × X 4 × X 4 × X 4 × X 4

namespace DustArgs

section
variable (v : DustArgs)

abbrev u := v.1
abbrev n := v.2.1
abbrev m := v.2.2.1
abbrev a := v.2.2.2.1
abbrev b := v.2.2.2.2

abbrev column : Ten ℝ :=
  Canon.columnDust v.u v.n v.m v.a v.b

end

/-- Subpower with subpower condition numbers (the five quantities in
denominators are units). -/
structure Regular (K : Scale) (v : ℋ DustArgs) : Prop where
  bd : K.Bd 0 v
  u00 : K.Lo 0 (unpack v.u 0 0)
  U : K.Lo 0 (Raw.bil v.u v.a v.a)
  V : K.Lo 0 (Raw.bil v.u v.b v.b)
  d : K.Lo 0 (Raw.bil v.u v.a v.m)
  e : K.Lo 0 (Raw.bil v.u v.b v.n)

end DustArgs

namespace Trio

def dustArgs (T : Trio) (xy : X 2) : DustArgs :=
  (pack T.g.inv, T.A, T.B, T.part xy false, T.part xy true)

/-- Leading dust column (frozen, acceleration normalization) for these lines and split. -/
def dust (T : Trio) (xy : X 2) : Ten ℝ :=
  (T.dustArgs xy).column

/-- Leading dust polarization in branch coordinates. -/
def pol (T : Trio) (xy : X 2) (G : Glass) (z : Z4) : X 2 :=
  G.tt z *ᵥ T.dust xy

/-- Regular, normalized setting for polarization. -/
structure Fits (K : Scale) (T : ℋ Trio) (G : ℋ Glass) (z : ℋ Z4) : Prop
    extends Regular K T where
  freq : K.Mag 0 z.2
  valid : Glass.Valid G z
  time : Ev (G.j z.1 0 = dtCov)
  metric : Ev (T.g = tensor G.g z.1)
  cov : Ev (T.k = G.cov z)

/-- Determinant of columns. -/
def wedge (x y : X 2) : ℝ :=
  x 0 * y 1 - x 1 * y 0

/-- Split center and radius. -/
abbrev Tile := X 2 × ℝ

def Tile.ball (p : Tile) := Metric.closedBall p.1 p.2

/-- Box in preferred split region, radius a unit. -/
structure Tile.Wide (K : Scale) (p : ℋ Tile) : Prop where
  pos : Ev (0 < p.2)
  mag : K.Mag 0 p.2
  box : Ev (p.ball ⊆ {xy | Box xy})

/-- Robustly independent polarizations: three smaller boxes of common unit radius,
with unit determinant guaranteed for any two. -/
structure Chosen (K : Scale) (T : ℋ (Fin 3 → Trio)) (G : ℋ Glass) (z : ℋ Z4)
    (p q : ℋ (Fin 3 → Tile)) : Prop where
  wide (i) : Tile.Wide K (q i)
  sub (i) : Ev ((q i).ball ⊆ (p i).ball)
  same : Ev (∀ i j, (q i).2 = (q j).2)
  mag {i j} (h : i ≠ j) {x y : ℋ (X 2)} :
    Ev (x ∈ (q i).ball) → Ev (y ∈ (q j).ball) →
    K.Mag 0 (wedge ((T i).pol x G z) ((T j).pol y G z))

end Trio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
