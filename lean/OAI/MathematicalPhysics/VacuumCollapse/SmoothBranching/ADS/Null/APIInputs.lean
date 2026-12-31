module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APICrossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieDyad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPISize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth

/-!
# Input conditions for the critical action estimates

Compare ADS Xflat (rough and regular slots), Y setup and Y Leak.

* A `Player` (state expressed by the pair `(ψ,ℓ)`) has some regularity,
  path and elliptic norm about 1 or less, and support and cone conditions.
* `Tested` adds a frequency cutoff in time.
* `Stellar` players have the reflection parity, angular regularity,
  and can be split as soft + dispersed + tail.

These are localized in time in a halo. Frequency scales are taken
at its center. Size estimates are up to subpower losses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section

noncomputable section

open RM Ultra Years Action Front

variable [Request] [Design] [Scene]

/-- Concentrated at frequencies `f ≤ p`. -/
def Confined {I : Type} (f : Hy (CIdx → ℝ)) (p : Hy ℝ) (x : Hy (CField I)) : Prop :=
  Moot fun j => if p < f j.1 then x j else 0

/-- Temporal bandwidth. -/
def TimeConfined {I : Type} (p : Hy ℝ) (x : Hy (CField I)) : Prop :=
  Confined (fun j => |tau j.1|) p x

/-- The wall parity. -/
def Reflected (x : Hy RunField) : Prop := Ev (reflectRun .wall x = x)

/-- For the incoming linear forcing term we only ask here for a uniform
pointwise estimate after dyadic localization. -/
structure GoodForce (F : Hy RawField) : Prop where
  motif : Motif 8 F
  mirror : Ev (reflectState .wall F = F)
  bound (p : Hy ℝ) (hp : Ev (p ∈ dyads)) (z : Hy ESU) :
    ‖toFn (cut p F) z‖ ≲[faint] m

/-- Regularity and polarization requirements. -/
structure Acceptable (x : Hy RunField) : Prop where
  motif : Motif 8 x
  cone : Ev (InCone 0.3 (wavePart x))
  tt : Ev (IsTT (wavePart x))
  drawable : Ev (Drawable x)

variable [Kit]

structure Player (i : HPane) (x : Hy RunField) : Prop extends Acceptable x where
  around : Around x i
  bound : DNorm x ≲[faint] 1

variable [Pace] [Span]

structure Tested (i : HPane) (x : Hy RunField) : Prop extends Player i x where
  through : ∃ p : Hy ℝ, Ev (0 < p) ∧ (p ≺[faint] P (mark i)) ∧ TimeConfined p x

variable [RakeData]

/-- Regular slots with a dispersion hypothesis (up to a tail of size
`β`, which may just be 1). Only the original player needs the improved
regularity and parity. -/
structure Stellar (i : HPane) (x : Hy RunField) (β : Hy ℝ) : Prop extends Tested i x where
  mirror : Reflected x
  width : ∃ p : Hy ℝ, Ev (0 < p) ∧ (p ≺[faint] P (mark i)) ∧
    Leak.Bw (N ^ 20) p x
  beta_nonneg : Ev (0 ≤ β)
  beta_le : β ≲[faint] 1

  split : ∃ sf dp tail : Hy RunField, Tested i sf ∧ Tested i dp ∧ Tested i tail ∧
    Confined lam (N ^ (2 * zed)) sf ∧
    Dispersed i (wavePart dp) ∧ Ev (ellPart dp = 0) ∧
    Ev (x = sf + dp + β • tail)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
