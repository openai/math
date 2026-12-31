module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Answer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRank
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Branch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

/-!
# Continuation along beat cubes (V J1)

Hypotheses and conclusions of `Concert.music` (module Cubes).

Estimates are stated for a 3×3 grid of stations. The two axes correspond
to the two probes (with real and imaginary choices in each). Differencing
allows polynomial losses (think: powers of the carrier frequency). We
assume such bounds on the branch coordinates, on the metric on the
interior of the wedge, and on the slots. Through low derivative
orders we can get metric and forward field estimates from the branch, even
across the source.

The output uses fixed coordinates for forward and adjoint dark spaces. Tests
annihilating the space at center can be continued in a moderate fashion. By
finite dimensional matrix inversion this suffices to persist darkness in the
application at a minimizing station, with moderate finite difference
coordinates of dark bases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

@[expose] public section
noncomputable section

open Kernel Beat Wedge Filter Topology Weak

variable {c : Source.Config} (s : Station c) (D : Drum) (R : ℝ) (K : Scale)
  (δ : ℋ ℝ) (q : ℋ (Cube (Station c)))

/-- Region for the adjoint estimates: finite forward ray to the exterior,
through the interior of the wedge. Compare `ForwardSky`. -/
def BackSky (z : Z) : Prop := Away s (interior D.wedge) z

/-- Cube of dark fields uses the given metrics. -/
def Tuned (v : ℋ (Cube Dark)) : Prop :=
  Ev (v.metric = fun i j => (q i j).orbit.pull)

/-- Nonconstant metric differences (including mixed differences) are
negligible on the remote tail of the base station's ray tube. No derivative
bounds here. -/
def Fades (z : Z) : Prop :=
  ∃ U ∈ 𝓝 z, ∃ t : ℝ, ∀ r : ℋ Z, Ev (r ∈ tailTube s U t) →
    ∀ i j : Slot, (i ≠ none ∨ j ≠ none) →
      K.Negl (Cube.diff δ (fun i j => (q i j).orbit.pull) i j r.1)

/-- Cube setting and estimates assumed. -/
structure Concert : Prop where
  step : IsStep K δ
  center : Ev (q.center = s)
  corners : Ev (∀ i j, (q i j).Deck D ∧ (q i j).Lobby R ∧ (q i j).v = s.v)
  cvg (i j : Slot) : Cvg (q i j) s
  metric (x) : x ∈ interior D.wedge →
    ∀ᶠ U in patches x, CubePoly K δ U (fun i j => (q i j).orbit.pull)
  slots (t : ℝ) : ∀ᶠ U in patches t, CubePoly K δ U (fun i j => (q i j).orbit.slots)
  coordinates :
    ∃ (n : ℕ) (g : Aug.Grid c n) (move : Bool) (B : Set (X 3)) (_ : Aug.Box B)
      (_ : g.Works s.orbit) (b : Aug.Branch s.orbit g move B)
      (d : ℋ (Cube (Aug.Param s.orbit n B))),
      Ev (d.center = 0 ∧ ∀ i j, (q i j).orbit = b.play (d i j)) ∧ CubeModt K δ d

/-- Presentation of dark spaces in fixed coordinates, with continuing
constraints. We don't keep explicit identifications; only the space `D`
at center and the dimensions `n` everywhere have to be specified. -/
structure Stringing {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : Submodule ℝ V)
    (n : Station c → ℕ) (W : ℋ (Cube (Submodule ℝ V))) : Prop where
  center : Ev (W.center = D)
  rank : Ev (∀ i j, Module.finrank ℝ (W i j) = n (q i j))
  lift {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : V →L[ℝ] G) : D ≤ f.ker →
    ∃ F : ℋ (Cube (V →L[ℝ] G)), CubeModt K δ F ∧
      Ev (F.center = f ∧ ∀ i j, W i j ≤ (F i j).ker)

/-- Forward continuation estimates (`Signal` through the forward ray
region, linearity in the lobby, tail condition if probe inputs have faded).
As for `BackMusic`, continuation of a dark field is required only when
given a vector `x` continued as `b` in the dark spaces with polynomial
bounds through mixed differences. -/
abbrev FrontMusic : Prop :=
  ∃ W, Stringing (V := s.U) K δ q (s.inDark R) (fun r => Module.finrank ℝ (r.inDark R)) W ∧
    ∀ (x : s.U) (b : ℋ (Cube s.U)), CubeModt K δ b →
      Ev (b.center = x ∧ ∀ i j, b i j ∈ W i j) →
    ∃ v, Tuned q v ∧ ∀ z, ForwardSky s R z →
      Signal (s.forward x) K δ v z ∧
      (Cyl.rad z.1 < R → AllLinear v z) ∧
      (Fades s K δ q z → TailOK s K δ v z)

/-- Adjoint continuation estimates. To get the signals we assume
forward darkness has already been ruled out; crucially this is
**not** required to continue the equations cutting out the dark
space. -/
abbrev BackMusic : Prop :=
  ∃ W, Stringing (V := s.U →L[ℝ] ℝ) K δ q (s.outDark R) (fun r => Module.finrank ℝ (r.outDark R)) W ∧
    (Ev (∀ i j, (q i j).inDark R = ⊥) →
    ∀ (x : s.U →L[ℝ] ℝ) (b : ℋ (Cube (s.U →L[ℝ] ℝ))), CubeModt K δ b →
      Ev (b.center = x ∧ ∀ i j, b i j ∈ W i j) →
    ∃ v, Tuned q v ∧ ∀ z, BackSky s D z →
      Signal (s.backward x) K δ v z ∧
      (Cyl.rad z.1 < R ∨ 0 < hgap s z.1 → AllLinear v z))

/-- Dark continuation result. A cube `Concert` yields `Music` under
a lower bound on unstable dimension (and with the usual readiness
assumption); see `Concert.music` in Cubes. -/
structure Music : Prop where
  rank : Ev (∀ i j, Module.finrank ℝ (q i j).U = Module.finrank ℝ s.U)
  front : FrontMusic s R K δ q
  back : BackMusic s D R K δ q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
