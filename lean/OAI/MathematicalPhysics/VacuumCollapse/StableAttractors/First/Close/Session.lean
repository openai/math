module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Program
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.PrincipalAPI

/-!
# Prescription and iteration

The canonical lift, upper-frequency paralinearization, corrected multiplier and
Picard relation.

* Derive a small `lift` to write the statistical residual as L(lift) + small.
* `Para.J` (the `kick`) puts upper-frequency quasilinearity into the `mainOp` D+J.
* Vacuum residual then `mainOp` on the variation including lift, plus `err`.
* Picard `Step` freezes err, lift and kick; apply linear solve with a corrected
  right multiplier `prescribe` (same command slots as macro).

Also `Tune`/`Duet`, conventions to express estimates (including secants) needed
to carry this through, and exact pieces for the err calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

@[expose] public section
noncomputable section

attribute [local instance] Run.curr

section
variable [Cut] [Run]

/-- One input state, at a given level. -/
structure Tune (η : ℝ) (s : ℋ Book) (u : ℋ (X 4))
    (j : ℝ) (z : ℋ State) : Prop extends Ready η s where
  here : Here u
  level : Level j
  ball : Ev (Ball u j z (2*R))

/-- Pair of inputs for divided differences. -/
structure Duet (η : ℝ) (s : ℋ Book) (u : ℋ (X 4))
    (j : ℝ) (d : ℋ ℝ) (z : ℋ (Bool → State)) : Prop extends Ready η s where
  here : Here u
  level : Level j
  gap : Ev (0 < d ∧ d ≤ 1)
  ball (i) : Ev (Ball u j (run d i z) (2*R))

end

/-! ## Lift -/

section
variable [Trial]

def square (s : ℝ) (f : Met) : ℝ :=
  ∑ i : Fin 4 × Fin 4, DSS.hnorm per s (fun x => f x i.1 i.2) ^ 2

def energy (j h : ℝ) (f : Met) : ℝ :=
  square (0.505+h) f + square (j+h) f / powN (j-0.505) ^ 2

variable [Cut]

/-- Squared hybrid Sobolev norms to minimize, on lift and residual. -/
def loss (u : X 4) (f b : Met) : ℝ :=
  energy (m+1) 1 b + energy m 0 (f - L u b)

def Best (u : X 4) (f b : Met) : Prop :=
  Gear.Has per (m+2) b ∧ ∀ c : Met, Gear.Has per (m+2) c → loss u f b ≤ loss u f c

def canon (u : X 4) (f : Met) : Met :=
  Classical.epsilon (Best u f)

/-- Canonical lift in Picard iteration. -/
def lift (s : Book) (u : X 4) (z : State) : Met :=
  canon u (flaw s u z)

end

/-! ## Kick -/

open Solve (Loc Staff principal)
open Torus (br)

/-- Upper frequencies, above a cutoff scale. -/
def ultra (p : ℝ) (ξ : X 4) : ℝ :=
  1 - DSS.bump (len ξ / p)

namespace Para

/-- For the dyadic paralinearization use coefficients from a lower frequency. -/
def rear [Trial] (j : ℕ) : ℕ :=
  DSS.index (Real.sqrt (freq * DSS.level j))

def sample [Trial] (X v : Met) (j : ℕ) : Met :=
  X + DSS.low (DSS.level (rear j)) v

/-- The degree-two symbol of the principal perturbation. -/
def principalGap (g h : Met) (w : Loc) : Staff :=
  principal ((g+h) w.1) w.2 - principal (g w.1) w.2

/-- Lower degree symbol.

Like the degree-two piece, this is a difference with the *same*
gauge reference on both sides. So this is also the symbol difference
for the ungauged linearization. -/
def lowerGap (g h : Met) (w : Loc) : Staff :=
  (Solve.leftSub g (g+h) w + Solve.leftZero g (g+h) w) -
    (Solve.leftSub g g w + Solve.leftZero g g w)

variable [Cut] [Trial]

/-- Locally finite dyadic blend with coefficient scale depending on frequency. -/
def blend (a : ℕ → Loc → Staff) (w : Loc) : Staff :=
  ∑ᶠ j, if Ktop < j then DSS.dySym j w • a j w else 0

def stiff (g X v : Met) : Loc → Staff :=
  blend (fun j => principalGap g (sample X v j))

def soft (g X v : Met) : Loc → Staff :=
  blend (fun j => lowerGap g (sample X v j))

/-- Upper paralinearization: dyadic blend of symbol differences through degree zero. -/
def J (g X v : Met) : Met → Met :=
  Solve.op (stiff g X v + soft g X v)

end Para

variable [Cut] [Trial]

/-! ## Prescription and iteration -/

def patchSymbol (η : ℝ) (u : X 4) (w : Loc) : Staff :=
  (powN (8*η) * ultra (U/2) w.2 / br w.2 ^ 4) • principal (bg u w.1) w.2

/-- Order −2 correction for off-kernel positivity at ultra frequencies. -/
def patch (η : ℝ) (u : X 4) : Met → Met :=
  Solve.op (patchSymbol η u)

/-- Corrected right multiplier. -/
def prescribe (η : ℝ) (u : X 4) (f : Met) : Cell :=
  (((Solve.music u).M f).g + patch η u f, ((Solve.music u).M f).cmd)

def kick (s : Book) (u : X 4) (z : State) : Met → Met :=
  Para.J (bg u) (wave s u z) z.2

def mainOp (s : Book) (u : X 4) (z : State) (c : Cell) : Met :=
  D u c + kick s u z c.g

def err (s : Book) (u : X 4) (z : State) : Met :=
  Red.T (refAt u) (actual s u z) -
    mainOp s u z (z.2 + lift s u z, cmd u z)

/-- Main operator on a prescribed variation. -/
def motion (η : ℝ) (s : Book) (u : X 4) (z : State) (f : Met) : Met :=
  mainOp s u z (prescribe η u f)

/-- Picard update from `z` to `w`, with target forcing `f`. -/
structure Step (η : ℝ) (s : Book) (u : X 4) (f : Met) (z w : State) : Prop where
  mem : w ∈ domain η u
  solve : motion η s u z w.1 = f - err s u z
  lift_eq : w.2 + lift s u z = (prescribe η u w.1).g

/-- Domain for iteration; includes the disk parameter. -/
def floorSet (η : ℝ) : Set (X 4 × State) :=
  {p | p.1 ∈ cube ∧ p.2 ∈ domain η p.1}

/-- Target forcing for iteration. -/
def Target (η : ℝ) (f : Met) : Prop :=
  f.Symm ∧ FBall m 0 f (strict η)

/-- Closeness at possibly smaller scales than the correction radius. -/
def Near (u : X 4) (d : ℝ) (z z' : State) : Prop :=
  Ball u (m-1) (fd d z z') (2*R)

/-- Compactness & contraction properties at one disk parameter. -/
structure Spins (η : ℝ) (s : Book) (u : X 4) : Prop where
  compact : IsCompact (domain η u)
  closed : IsClosed {z | Ball u (m-1) z (2*R)}
  step (f) : Target η f → ∀ z ∈ domain η u, ∃ w, Step η s u f z w
  contract {d : ℝ} : 0 < d → d ≤ 1 →
    ∀ {f f'}, Target η (fd d f f') →
    ∀ {z}, z ∈ domain η u → ∀ {z'}, z' ∈ domain η u → Near u d z z' →
    ∀ {w w'}, Step η s u f z w → Step η s u f' z' w' →
      Near u (d/2) w w'

def fixed (η : ℝ) (s : Book) (u : X 4) (f : Met) :=
  Classical.epsilon (fun z => Step η s u f z z)

/-- Unforced fixed point candidate. -/
abbrev root (η : ℝ) (s : Book) (u : X 4) :=
  fixed η s u 0

/-- Resulting disk candidate. -/
abbrev disk (η : ℝ) (s : Book) (u : X 4) :=
  actual s u (root η s u)

/-! ## Exact errors -/

/-- Full macro linearization minus local metric contribution. -/
def lower (u : X 4) (c : Cell) : Met :=
  D u c - L u c.g

abbrev residual (s : Book) (u : X 4) (z : State) : Met :=
  Red.T (refAt u) (actual s u z)

/-- Higher order cap change after linearization. -/
def capErr (s : Book) (u : X 4) (z : State) : Met :=
  let a := anchor u
  let w := wheel u
  w.S + Red.dcap a.ref w (varCell u z) -
    a.B (Red.dD (bg u) (wave s u z) w.S) -
    Red.cap a.ref (actual s u z)

/-- Difference in metric insertion in the linearized gas. -/
def gasErr (u : X 4) (z : State) : Met :=
  Red.dG (wheel u) (varCell u z) -
  Red.dG (wheel u) (feed u z).cell

/-- Metric paralinearization error. -/
def paraErr (s : Book) (u : X 4) (z : State) : Met :=
  let g := bg u
  let h := bump s u z
  let h₀ := wave s u z + (feed u z).sum
  Red.E (g+h) - Red.E g - Red.dE g h -
    (Tay.Q g h₀ h₀ + Tay.T g h₀ h₀ h₀) - kick s u z z.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
