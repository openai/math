module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusJob
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The outer expansion at the actual frequency ([V] K1.3)

This file specifies estimates on *representatives* in the outer
expansion (not individual series coefficients). We absorb negligible
error into the slow field. All expressions use actual aligned coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open ER Veil Aug Wedge Set
open Source (Config)

variable {c : Config}

namespace Job

/-- Uniformly away. -/
def Away (W : Set Pt) (x : ℋ Pt) : Prop :=
  ∃ r > 0, Ev (∀ y ∈ W, r ≤ dist x y)

variable (j : Job c)

/-- Outer points: in the wedge off the source ray, uniformly away from all
echoes of nodes. -/
def Outer (x : ℋ Pt) : Prop :=
  Ev (x ∈ j.arena) ∧ Away j.nodes x

/-- Phase region: outer points in the tubes, away from vertex segments. -/
def Optic (x : ℋ Pt) : Prop :=
  j.Outer x ∧ Away (j.vertices j.w) x ∧ Ev (x ∈ j.tubes j.w)

/-- Cusp weight. -/
abbrev m := Source.m j.root.v

/-- Weight of slow excess. -/
def drift (k : ℝ) : ℝ := a k ^ (j.order + 1)

open Classical in
/-- Depth in strip and one elsewhere. -/
def ρ (x : Pt) : ℝ := if x ∈ j.D.strip then j.D.ρ x else 1

open Classical in
def cost (x : Pt) : Fin 4 → ℝ := if x ∈ j.D.strip then j.D.cost x else 1

def fees (x : Pt) : Fin 4 ⊕ Unit → ℝ := Sum.elim (j.cost x) 1

end Job

/-- Outer fields. Circle parameter θ in the last slot. -/
structure Image where
  slow : TenF
  Φ : ScalF
  V : Pt × ℝ → Ten ℝ

namespace Image

variable (f : Image)

/-- Evaluation with constant phase offset. -/
def wave (k δ : ℝ) : TenF :=
  fun x => f.slow x + k⁻¹ • f.V (x, k * f.Φ x + δ)

/-- Eikonal defect for the slow metric. -/
def eik : ScalF :=
  fun x => Mat.bil (unpack (invTen (f.slow x))) (grad4 f.Φ x) (grad4 f.Φ x)

/-- Circle residual, subtracting the actual residual. Evaluate at angle
`z.2` by phase translation: in applying the operator at `z.1` the shift
`z.2 - k * f.Φ z.1` is held constant. -/
def defect (k : ℝ) (s : Frozen) (z : Pt × ℝ) : Ten ℝ :=
  s.F (f.wave k (z.2 - k * f.Φ z.1)) z.1 - s.F (f.wave k 0) z.1

/-- Where the wave amplitude vanishes in a neighborhood. -/
def dark : Set Pt := interior {x | ∀ θ, f.V (x, θ) = 0}

end Image

variable (j : Job c) (K : Scale)
local notation "k" => K.val

/-- Outer expansion with estimates up to subpower losses.
We absorb all remaining negligible terms into `slow`; in particular
`eval` is exact. We don't ask for phase regularity outside
`Optic`.

In `residual`, derivatives of `defect` can hit the fast phase
in the term being subtracted; still the difference is negligible, even
with the indicated depth weight. -/
structure Resolves (p : ℋ (Play c)) (f : ℋ Image) : Prop where
  eval : Ev (f.wave k 0 = p.pull)
  periodic : Ev (∀ x θ, f.V (x, θ + 2 * Real.pi) = f.V (x, θ))
  slow : ∀ x : ℋ Pt, j.Outer x →
    K.g.Sym ⊤ (f.slow - j.base.pull) x (j.cost x) (j.drift k)
  split : ∃ r : ℋ TenF, Tail.CoveSplit K.g j.D univ (fun _ => j.drift k) j.m
    (f.slow - j.base.pull) r
  support : ∀ x : ℋ Pt, j.Outer x → Ev (x ∉ f.dark) →
    j.Optic x ∧ ∀ ε > 0, Ev (x ∈ j.tubes ε)
  fast : ∀ (x : ℋ Pt) (θ : ℋ ℝ), j.Outer x →
    K.g.Sym ⊤ f.V (x, θ) (j.fees x) (a k ^ j.order * j.ρ x ^ j.m)
  phase : ∀ (x : ℋ Pt), j.Optic x → ∀ (i : j.Id) (n : ℋ ℤ),
    Ev (j.echo (-n) x ∈ (j.beam i).tube j.G j.w) →
      K.g.Sym ⊤ (f.Φ - (j.beam i).phase ∘ j.echo (-n)) x (j.cost x) (j.drift k)
  eik : ∀ (x : ℋ Pt), j.Optic x → ∀ b : ℝ,
    K.g.Sym ⊤ f.eik x (j.cost x) (k^b / j.ρ x)
  residual : ∀ (x : ℋ Pt), j.Optic x → ∀ (θ : ℋ ℝ) (b : ℝ),
    K.g.Sym ⊤ (f.defect k p.ice) (x, θ) (j.fees x) (k^b * j.ρ x ^ (j.m - 10))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
