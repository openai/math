module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Music

/-!
# Picard state, statistical scripts on states

Statistical interface after selection: `Ready` over the disk.
A `State` will be the unknown of the final correction iteration; the first
coordinate parametrizes the commands via the macro multiplier, the second
is the metric correction (about a varying approximation). Hence the wave
ansatz `actual`: from a state derive `feed` and consult the selected `Book`
for the wave associated to that adaptive input. We need estimates on three
probes of these quantities (two states and a divided difference), the input
budget for these estimates expressed in `Session` (`Duet`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

@[expose] public section
noncomputable section

open scoped StableAttractors.Price

attribute [local instance] Run.curr

/-- Residual coordinate and metric coordinate. -/
abbrev State := Met × Met

/-- Scripts over the disk. -/
abbrev Book := X 4 → Script

def Here (u : ℋ (X 4)) : Prop := Ev (u ∈ cube)

variable [Cut]

/-- Tiny power, taken after the statistical gains are known. -/
@[price_unfold] def Tiny (η : ℝ) : Prop := 0 < η ∧ η ≤ β / 1e12

section
variable [Trial]

@[price_unfold] def cheap (η : ℝ) := powN (radExp - η)
@[price_unfold] def strict (η : ℝ) := powN (radExp - 1000*η)

/-! Macro metric, reduction reference at that disk point, local and full linearization. -/

abbrev bg (u : X 4) : Met := (wheel u).g
abbrev refAt (u : X 4) := (anchor u).ref
abbrev L (u : X 4) : Met → Met := Tay.L (bg u) (bg u)
abbrev D (u : X 4) := Red.dT (refAt u) (wheel u)

/-- State ball of the indicated level and radius. -/
structure Ball (u : X 4) (j : ℝ) (z : State) (r : ℝ) : Prop where
  f_sym : z.1.Symm
  h_sym : z.2.Symm
  f : FBall j 0 z.1 r
  h : XBall (bg u) j z.2 r

/-- Domain for selection, enlarged to control differences there. -/
abbrev broad (u : X 4) : Set State := {z | Ball u (m-1) z (10*R)}

def Broad : Set (X 4 × State) := {p | p.1 ∈ cube ∧ p.2 ∈ broad p.1}

/-- Picard domain at a disk point. -/
abbrev domain (η : ℝ) (u : X 4) : Set State := {z | Ball u m z (cheap η)}

/-- State parametrization of commands. -/
def cmd (u : X 4) (z : State) : Cmd := ((Solve.music u).M z.1).cmd

/-- Corresponding variation about macro. -/
def varCell (u : X 4) (z : State) : Cell := (z.2, cmd u z)

/-- Inlet: dyadic metric pieces, launch variation of command. -/
def feed (u : X 4) (z : State) : Inlet :=
  (fun j => DSS.dy j z.2, (cmd u z).β)

/-- Inlet domain for the raw statistical argument.
Insert zero explicitly to make its membership trivial;
still exactly the image (see `trays_eq`). -/
def trays (u : X 4) : Set Inlet :=
  insert 0 (feed u '' broad u)

def wave (s : Book) (u : X 4) (z : State) :=
  (s u).wave (feed u z)

def hard (s : Book) (u : X 4) (z : State) :=
  (s u).a (feed u z)

/-- Moderate residual on the script. -/
def flaw (s : Book) (u : X 4) (z : State) :=
  defect u (feed u z) (wave s u z)

/-- Metric perturbation in the vacuum ansatz. -/
def bump (s : Book) (u : X 4) (z : State) :=
  wave s u z + z.2

/-- Actual vacuum ansatz. -/
def actual (s : Book) (u : X 4) (z : State) : Cell :=
  (bg u + bump s u z, 0,
    (wheel u).a + (cmd u z).a, (wheel u).S + (cmd u z).S)

end

section
variable [Run]

/-- Selected waves evaluated at states. Statistics estimates used in the correction.
The power gain required for comparison with the shadow is requested through m jets only. -/
structure Song (η : ℝ) (s : ℋ Book) (u : ℋ (X 4)) (z : ℋ State) : Prop where
  line : Spectrum.GoodLine N (spectrum (wheel u)) (s u).shadow
  sym : Ev ((s u).shadow.Symm ∧ (hard s u z).Symm ∧ (wave s u z).Symm)
  shadow : Full freq (s u).shadow 1
  size : Full freq (hard s u z) (powN (-1))
  match_jet : Jet (↑baseReg) freq (freq • hard s u z - (s u).shadow) (powN (-1000*η))
  tail : Full freq (wave s u z - hard s u z) (powN (-1.55))
  clears : Ev (Clears (bg u) (flaw s u z) (strict η))
  cap : Ev (FBall m (-1) (capQuad u (hard s u z)) (strict η))

/-- Diskwide specification for successful selection. -/
structure Ready (η : ℝ) (s : ℋ Book) : Prop where
  tiny : Tiny η
  deg : ∃ n : ℕ, Ev (∀ u ∈ cube, Poly.Map n (s u).read)
  cont : Ev (ContinuousOn (fun p => (s p.1).read (feed p.1 p.2)) Broad)
  song {u : ℋ (X 4)} {z : ℋ State} :
    Here u → Ev (z ∈ broad u) → Song η s u z

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
