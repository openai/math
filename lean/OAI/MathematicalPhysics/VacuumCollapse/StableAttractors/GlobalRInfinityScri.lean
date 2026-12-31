module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.NullBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityRound

/-!
# Infinity with a last cut

We present the distinguished null infinity by a single rectangular-at-infinity
coordinate patch. The last cut (missing from the physical spacetime and from ℐ)
is `x₀ = 0` and spatial radius 1. We normalize the affine generators to end at
time zero there.

Using this presentation of ℐ by an explicit collar makes the statement about
continuation across the last cut particularly simple: we slightly enlarge the domain
of this same collar in a vacuum extension. The surface of spatial radius 1
in the physical interior then gives a final portion of Cauchy horizon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

/-- Data specifying a null boundary and its generators. -/
structure Scri (S : ST) where
  width : ℝ
  h : X 4 → Mat 4
  τ : X 4 → X 4
  Ω : X 4 → ℝ
  place : X 4 → S
  line : X 3 → ℝ → X 4

namespace Scri

variable {S T : ST} (B : Scri S)

/-- Collar domain. `d=0` in S; a small `d>0` continues across the last cut in an
extension T. -/
def domain (d : ℝ) : Set (X 4) :=
  {x | -B.width < x 0 ∧ x 0 ≤ 0 ∧ 1 - d < len (X.tail x)}

abbrev enlarged (d : ℝ) (place : X 4 → T) : NullBoundary T :=
  ⟨ST.coord (B.domain d) B.h B.τ, B.Ω, place⟩

abbrev boundary : NullBoundary S := B.enlarged 0 B.place

/-- A canonical ℐ; see `NullBoundary.Canonical`. -/
structure Good : Prop where
  width : 0 < B.width
  valid : B.boundary.Valid
  edge : ∀ x ∈ B.domain 0, (B.Ω x = 0 ↔ x 0 = 0)
  holder : B.boundary.Holder
  separated : B.boundary.Separated
  canonical : B.boundary.Canonical
  flat : ∀ p ∈ B.boundary.edge, B.boundary.collar.hess B.Ω p = 0
  generator : ∀ n ∈ shell 3, B.boundary.Generator (B.line n) (Iio 0)
  cut : ∀ n ∈ shell 3, B.line n 0 = X.cons 0 n
  bij : BijOn (fun z => B.line z.1 z.2) (shell 3 ×ˢ Iio 0) B.boundary.edge
  continuous : ContinuousOn (fun z => B.line z.1 z.2) (shell 3 ×ˢ Iic 0)
  round : RoundCuts B.h
  crosses : ∀ n ∈ shell 3, ∀ u : ℝ, u < -1 → ∃! t, t < 0 ∧ Global.ret (B.line n t) = u

/-- A continuation into T. `place` charts the larger domain in T. -/
structure Continues (incl : S → T) (d : ℝ) (place : X 4 → T) : Prop where
  range : d ∈ Ioo 0 1
  valid : (B.enlarged d place).Valid
  edge : ∀ x ∈ B.domain d, (B.Ω x = 0 ↔ x 0 = 0)
  holder : (B.enlarged d place).Holder
  separated : (B.enlarged d place).Separated
  agrees : EqOn place (incl ∘ B.place) B.boundary.inner
  original : ∀ x ∈ (B.enlarged d place).inner, place x ∈ incl '' S.pts → x ∈ B.boundary.inner
  generator : ∀ n ∈ shell 3, ∃ t > 0, (B.enlarged d place).Generator (B.line n) (Iio t)

end Scri

/-- Future weak trapping. Expansion is trace of second form in any outgoing null
normal direction ("outgoing" in time only: require **all** future null normals). -/
structure ST.WeaklyTrapped (S : ST) (A : Atlas 2) (f : A → S) : Prop where
  good : A.Good 2
  open_ : A.Open
  compact : IsCompact A.pts
  nonempty : A.pts.Nonempty
  map : A.Map S.toAtlas 2 f
  spacelike : S.Spacelike A f
  expansion : ∀ p ∈ A.pts, ∀ n, S.Lightlike (f p) n →
    (∀ v, (S.g (f p)).bil n ((A.diff S.toAtlas f p).mv v) = 0) →
    (A.pull S.toAtlas f S.g p).trace (A.second S.toAtlas S.g f p n) ≤ 0

/-- No compact boundaryless immersed C² weakly future trapped surfaces. -/
def ST.NoTrap (S : ST) : Prop := ∀ A f, ¬ S.WeaklyTrapped A f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
