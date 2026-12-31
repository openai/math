module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Arc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

/-!
# Release along a macro ruling: the interface

EBad.5, also used for EXBand. See `Release` for how the solver is used.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set ER
open Ep (H K)

abbrev Field (k : Shape) := X 4 → k.Idx → ℝ

def op [Epoch] [Cur] (R : Region) (k : Shape) : Field k → Field k :=
  Twin.single (k.wave R.frozen R.actual)

/-- Stability of a permitted support under causal arcs in D. -/
def Stable (g : TenF) (D Z : Set (X 4)) : Prop :=
  ∀ p q : X 4, p ∈ Z → (ST.coord univ (tensor g)).LeIn D p q → q ∈ Z

/-- Lower bound for time derivative on normalized causal vectors. -/
def Temp (g : TenF) (T : X 4 → ℝ) (m : ℝ) (p : X 4) : Prop :=
  ∀ v, Future (tensor g p) dtCov v → m * ‖v‖ ≤ fderiv ℝ T p v

def clip (T : X 4 → ℝ) (c : ℝ) (S : Set (X 4)) : Set (X 4) :=
  S ∩ {p | T p ≤ c}

variable [Epoch]

/-- Requirement on the macroscopic field inside allowed solve rectangles (not on
the extended line beyond the final post zone). -/
def Accurate (R : Region) (D : ℋ (Set (X 4))) : Prop :=
  let N := Epoch.num 800_000
  ∀ p : ℋ (X 4), Ev (p ∈ D) →
    H.Bd (-(N : ℝ)) (R.frozen.C R.actual p) ∧
    H.Bd (-(N : ℝ)) (R.frozen.F R.actual p)

/-- Zone data on a segment. On a neighborhood of the arc we have a chart clock T.
Through clock time c we will have vacuum accuracy and spacelike slices
(for interior with standard clock, supplied separately by safe geometry).
All halo targets are before that cutoff with clearance; this condition is on actual
points, not just the line (important for tilted crossings). -/
structure Policy (R : Region) (l : ℋ Ruling) (target : (ℋ (X 4)) → Prop)
    (Z : ℋ (Set (X 4))) (s e δ : ℋ ℝ) (T : ℋ (X 4 → ℝ)) (c : ℋ ℝ) : Prop where
  dial : Dial R l s e δ T
  before (p : ℋ (X 4)) : Hits l s e p → target p → Ev (T p ≤ c - H.val⁻¹)
  stable : Ev (Stable R.actual (clip T c (tube l s e δ)) Z)
  spacelike : Ev (T = cyl) ∨
    Ev (∀ p ∈ clip T c (tube l s e δ), Temp R.actual T H.val⁻¹ p)
  vacuum : R ≠ .interior → Accurate R (clip T c (tube l s e δ))

def CanSweep (R : Region) (l : ℋ Ruling) (target : (ℋ (X 4)) → Prop)
    (Z : ℋ (Set (X 4))) (s e δ : ℋ ℝ) : Prop :=
  ∃ T : ℋ (X 4 → ℝ), ∃ c : ℋ ℝ, Policy R l target Z s e δ T c

/-- Geometry for Release along a ruling in R.

One switch of policy is allowed (e.g., change clock to tilted for the final
crossing). Width controls the maximum allowed support. -/
structure Route (R : Region) (l : ℋ Ruling) (target : (ℋ (X 4)) → Prop)
    (Z : ℋ (Set (X 4))) (s e δ : ℋ ℝ) : Prop where
  room : Room δ
  times : Ev (Icc s e ⊆ l.times)
  safe : Ev (tube l s e δ ⊆ R.safe)
  closed : Ev (IsClosed Z)
  plan : ∃ t : ℋ ℝ, Ev (t ∈ Icc s e) ∧ CanSweep R l target Z s t δ ∧ CanSweep R l target Z t e δ

/-- Size coefficient for polynomial losses in release (early, after patch count). -/
def rate := Epoch.big 1_550_000

/-- Smooth on the full spacetime, with an exact topological support constraint and a global
unweighted Band bound. -/
structure Bound (k : Shape) (Z : ℋ (Set (X 4))) (n : ℕ) (x b : ℝ) (u : ℋ (Field k)) : Prop where
  smooth : Ev (COn ⊤ u univ)
  supp : Ev (tsupport u ⊆ Z)
  band : (View.all K (X 4)).Band n x b u

/-- Release solves exactly at targets in the ruling's same-time halo
(times in [s,e]). Support of solution can go beyond the ends, but only
within the given tube and respecting Z.
It can be applied a second time to solve triangular systems. The input need not
itself be spatially localized. -/
def Release (R : Region) (l : ℋ Ruling) (target : (ℋ (X 4)) → Prop)
    (Z : ℋ (Set (X 4))) (s e δ : ℋ ℝ) : Prop :=
  ∀ (k : Shape) (n : ℕ) (x b : ℝ), 0 ≤ x →
  ∀ f : ℋ (Field k), Bound k Z n x b f →
    let x' := x + rate * Ep.a
    let b' := b + rate * (x + (n + 1 : ℝ) * Ep.a)
    ∃ u : ℋ (Field k),
      Bound k (Z ∩ tube l s e δ) n x' b' u ∧
      Bound k (Z ∩ tube l s e δ) n x' b' (op R k u) ∧
      ∀ p : ℋ (X 4), Ev (p 0 ∈ Icc s e) → Touch p (l.pt (p 0)) → target p →
        Ev (op R k u p = f p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
