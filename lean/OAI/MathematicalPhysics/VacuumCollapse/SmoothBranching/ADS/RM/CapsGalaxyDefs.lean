module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDefs

/-!
# Windows and galaxies

For localization along the time line (ADS Y setup; compare also
the local propagation in X). On the periodic long cylinder we work
with a grid of windows. Close windows — in an external sense — share a
galaxy. Localization into a galaxy neither requires a preliminary
time truncation nor forces frequency leakage of uncontrolled size.

* `Pane`: window index (Galaxy.Arc).
* `pane i`: multiplication operator for a bandlimited window;
  exact partition of unity with unit-scale rapid decay. Has square
  root `film i`.
* `tile i`: compact partition instead.
* `Wide i`: a large bandlimited cutoff.
* `Galaxy`, `Halo`: window equivalence via arc bounds.
* `Near x i`: negligible away from the galaxy.
* `Around x i`: negligible away from the halo.
* `Agree x y i`: negligible difference on the galaxy.
* `Moot x`: globally negligible.
* `Deep T`: negligible interaction between windows separated by
  any inverse power of d.

Negligible here means super-polynomial in m, measured in L².
After diagonalization, controlling such errors by time decay is
NOT automatic: one also uses diagonal hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Micro

variable {I J : Type}

/-! ## Two partitions
-/

section
variable [Period]

/-- A square-root window from the compact partition. -/
def windowOp (i : Pane) : COp I I := scalarOp fun x => window i x.1

/-- A unit tile of the compact partition. -/
def tile (i : Pane) : COp I I := scalarOp fun x => tileFn i x.1

namespace Film

/-- Narrow spectral profile. -/
def profile (s : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * 10^8 * s) *
  Real.smoothTransition (2 + 2 * 10^8 * s)

/-- An inverse transform, prior to normalization. The sum is finite. -/
def raw (t : ℝ) : ℝ :=
  (∑' k, profile (tau k) * Real.cos (tau k * t)) / Period.rad

def normal : ℝ := Real.sqrt (∑ i, raw (-mark i) ^ 2)

end Film

def filmFn (i : Pane) (t : ℝ) : ℝ := Film.raw (t - mark i) / Film.normal

def paneFn (i : Pane) (t : ℝ) : ℝ := filmFn i t ^ 2

/-- Signed square-root of a bandlimited window. -/
def film (i : Pane) : COp I I := scalarOp fun x => filmFn i x.1

/-- A pane of the bandlimited partition. -/
def pane (i : Pane) : COp I I := scalarOp fun x => paneFn i x.1

end

/-! ## Wide window -/

variable [Request] [Design]

section
variable [Moment]

def wideSet (i : Pane) : Finset Pane :=
  Finset.univ.filter fun j => arc (mark i) (mark j) ≤ d⁻¹

def WideFn (i : Pane) (t : ℝ) : ℝ := ∑ j ∈ wideSet i, paneFn j t

/-- A bandlimited cutoff encompassing the galaxy
and negligible beyond the halo. -/
def Wide (i : Pane) : COp I I := scalarOp fun x => WideFn i x.1

end

/-! ## Galaxies -/

variable [Scene]

abbrev HPane := [UIdx] → Pane

/-- Same galaxy: within order d^(-0.5). -/
def Galaxy (i j : HPane) : Prop := arc (mark i) (mark j) ≲ d ^ (-0.5 : ℝ)

/-- Same halo: within order d^(-2). -/
def Halo (i j : HPane) : Prop := arc (mark i) (mark j) ≲ d ^ (-2 : ℝ)

/-- Separated by at least some inverse power of d. -/
def FarArc (s t : Hy ℝ) : Prop := ∃ ε : ℝ, 0 < ε ∧ Ev (d ^ (-ε) ≤ arc s t)

def Distant (i j : HPane) : Prop := FarArc (mark i) (mark j)

/-- L² negligible. -/
abbrev Moot (x : Hy (CField I)) : Prop := RBall coarse.Little 1 x 1

def Near (x : Hy (CField I)) (i : HPane) : Prop :=
  ∀ j : HPane, ¬ Galaxy i j → Moot (pane j x)

def Around (x : Hy (CField I)) (i : HPane) : Prop :=
  ∀ j : HPane, ¬ Halo i j → Moot (pane j x)

def Agree (x y : Hy (CField I)) (i : HPane) : Prop :=
  ∀ j : HPane, Galaxy i j → Moot (pane j (x - y))

/-- Deep locality. Each distant compact-tile interaction
extends to L² with negligible norm. -/
def Deep (T : Hy (COp I J)) : Prop :=
  ∀ i j : HPane, Distant i j → RMB coarse.Little 1 1 (tile i ⊚ T ⊚ tile j) 1

/-- Conormal data with polynomial bounds through k derivatives. -/
abbrev Motif (k : ℕ) (x : Hy (CField I)) : Prop := MotifOver k coarse 1 x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
