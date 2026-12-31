module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SimultaneousTracking
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.DensityTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Events.Disjoint

/-!
# Paper V §16 and Theorems 1.6–1.7: Statements

* `SimultaneousTracking` is Theorem 1.7.
* `ProfilesOnOneRay` is Theorem 1.6.
* `UniformPreparation`, `FinitePrescription`, `RangeOfSettings`
  are respectively Proposition 16.1, Proposition 16.4,
  Corollary 16.5. Also included: size and moments (Remark 16.3).
* `Interpolation`: Proposition 16.2 (observations).
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Schedule

open Set Filter Topology ViscosityControl.Events
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

/-! ### Physical meaning of settings -/

/-- A triple realized by a datum: finite lifespan and unique first
singular site as given, and exponential tracking with the given
pose. The tracking is measured in viscosity-one units in global L⁴,
as in V §1. -/
structure Realizes (ν : ℝ) (f : H) (a : Settings) : Prop where
  time_pos : 0 < a.1
  lifespan : lifeH ν f = a.1
  singular_iff : ∀ z, SingularSite a.1 z (fun t => SobolevSolution.solution ν 1 f.val t) ↔ z = a.2.1
  tracks : Tracks (ν⁻¹ • incl f) (units ν a)
  unique (b : Settings) : Tracks (ν⁻¹ • incl f) (units ν b) → b = a

/-- What the settings measure, whenever the datum belongs to the
basin. This pointwise formula for Σ applies for every schedule;
the bundled `s.map f` is used for good schedules. -/
def Measurements : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ (P : ProfileClass) (f : H), ν⁻¹ • f ∈ P.basin →
    readout ν (incl f) ∈ P.settings ∧ Realizes ν f (readout ν (incl f))

/-! ### Simultaneous tracking -/

/-- Uniform approximation (with uniform tracking estimate, also
giving the spatial cone bound over the lifespan) and exact
interpolation on F at the center. -/
def Fits (s : Schedule) (target : C(s.K, Settings)) (ε : ℝ)
    (F : Finset s.K) (a : H) (r : ℝ) : Prop :=
  (∀ ν ∈ F, s.map a ν = target ν) ∧
  ∃ C, ∀ f ∈ Metric.ball a r, f ∈ s.B ∧ dist (s.map f) target < ε ∧
    ∀ ν, settingsError (s.map f ν) (target ν) < ε ∧
      TracksBounded C (ν.val⁻¹ • incl f) (units ν (s.map f ν))

/-- **Theorem 1.7**: simultaneous tracking. Also, the individual
settings vary on the ball (point evaluations are locally onto). -/
def SimultaneousTracking : Prop :=
  Measurements ∧
  ∀ s : Schedule,
    ((∃ a : H, ∃ r > 0, Metric.ball a r ⊆ s.B) ↔ s.Good) ∧
    (¬ s.Good → IsMeagre s.B) ∧
    ((∀ ν, (s.assign ν).Stable) → ¬ IsLocallyConstant s.assign → s.B = ∅) ∧
    (s.Good →
      IsOpen s.B ∧ ContinuousOn s.map s.B ∧ MapsTo s.map s.B s.M ∧ s.M.Nonempty ∧
      (∀ f ∈ s.B, ∀ ν, s.map f ν = readout ν (incl f)) ∧
      (∀ target ∈ s.M, ∀ ε > 0, ∀ F : Finset s.K,
        ∃ a : H, H.IsTest a ∧ ∃ r > 0, s.Fits target ε F a r) ∧
      (∀ f ∈ s.B, ∀ U ∈ 𝓝 f, ∀ ν,
        ∀ᶠ b in 𝓝[(s.assign ν).settings] (s.map f ν), ∃ g ∈ U ∩ s.B, s.map g ν = b))

/-! ### On one ray -/

/-- The fitted triple at amplitude α (at viscosity one). -/
def rayMap (α : ℝ) (f : H) : Settings :=
  settingsMap (α • incl f)

/-- **Theorem 1.6**: prescribed profiles on one ray.

`S`: amplitudes for singularity, `G`: amplitudes for global
regularity. Also includes the persistence for nearby amplitudes
(Figure caption). The parameters in `Budget` allow moments through
any finite order and any positive size threshold (for any h > 2). -/
def ProfilesOnOneRay : Prop :=
  Nonempty Budget ∧
  ∀ S G : Set ℝ, S.Finite → G.Finite → S ⊆ Ioi 0 → G ⊆ Ioi 0 → Disjoint S G →
  ∀ P : S → ProfileClass, (∀ α, (P α).Stable) →
  ∀ target : S → Settings, (∀ α, target α ∈ (P α).settings) →
  ∀ ε > 0, ∀ p : Budget,
    ∃ a : H, a ≠ 0 ∧ H.IsTest a ∧ HasVanishingMoments p.N a.val ∧
      (∀ α : S, rayMap α a = target α) ∧
      ∃ r > 0,
        (∀ f ∈ Metric.ball a r, p.χ.besovLorentzQuasinorm p.h f.val < p.β) ∧
        (∀ α : S, ∀ᶠ γ in 𝓝 α.val, ∀ f ∈ Metric.ball a r,
          rayMap γ f ∈ (P α).settings ∧ Realizes 1 (γ • f) (rayMap γ f) ∧
          AnalyticAt ℝ (Function.uncurry rayMap) (γ, f) ∧
          settingsError (rayMap γ f) (target α) < ε) ∧
        (∀ α ∈ G, ∀ᶠ γ in 𝓝 α, ∀ f ∈ Metric.ball a r,
          lifeH 1 (γ • f) = ⊤)

/-! ### Propositions with the additional constraints -/

/-- Size, moments, global regularity. -/
abbrev Extras (p : Budget) (G : Set ℝ) (a : H) (r : ℝ) := Guard p G a.val r

/-- **Proposition 16.1**: uniform preparation of event curves. -/
def UniformPreparation : Prop :=
  ∀ s : Schedule, s.Good →
  ∀ (Q : Type) [MetricSpace Q] [CompactSpace Q]
    (target : C(Q, C(s.K, Settings))), (∀ q, target q ∈ s.M) →
  ∀ ε > 0, ∀ (p : Budget) (G : Set ℝ), Valid s.K G →
    ∃ a : C(Q, H),
      ViscosityControl.SmoothFamily ⟨_, continuous_subtype_val.comp a.continuous⟩ ∧
      ∃ r > 0, ∀ q, a q ∈ s.B ∧ dist (s.map (a q)) (target q) < ε ∧ Extras p G (a q) r

/-- **Proposition 16.4**: finite prescription for arbitrary returning
classes. (Meagreness is included in `SimultaneousTracking`.) -/
def FinitePrescription : Prop :=
  ∀ s : Schedule, s.K.Finite →
  ∀ target : s.K → Settings, (∀ ν, target ν ∈ (s.assign ν).settings) →
  ∀ (p : Budget) (G : Set ℝ), Valid s.K G →
    ∃ a ∈ s.B, (∀ ν : s.K, Realizes ν a (target ν)) ∧ ∃ r > 0, Extras p G a r

/-! ### Range -/

/-- The image of Σ in the settings space. -/
def attained (s : Schedule) : Set s.M := Subtype.val ⁻¹' (s.map '' s.B)

/-- **Corollary 16.5**. -/
def RangeOfSettings : Prop :=
  ∀ s : Schedule, s.Good →
    Dense s.attained ∧ (s.attained = univ ↔ s.K.Finite) ∧
      (s.K.Infinite → IsMeagre s.attained)

/-!
### Exact observations

Proposition 16.2.

On each piece take any exp/log germs for errors in pose (assume
only continuous coordinates, jointly in the basepoint). Model
the tangent vectors in the fixed pose coordinate space
`P.Model`. This covers in particular normal coordinates of a smooth
Riemannian metric. We don't formalize Riemannian geometry: the result
works just with the germs, and they always exist by the orbit charts.
-/

/-- Local error coordinates. Only germs near the diagonal/zero
section matter; the functions are totalized. -/
structure Coordinates (X Z : Type) [MetricSpace X] [NormedAddCommGroup Z] where
  exp : X → Z → X
  log : X → X → Z
  zero : ∀ x, exp x 0 = x
  exp_near : ∀ x, ∀ᶠ p in 𝓝 (x, 0),
    ContinuousAt (Function.uncurry exp) p ∧ log p.1 (exp p.1 p.2) = p.2
  log_near : ∀ x, ∀ᶠ p in 𝓝 (x, x),
    ContinuousAt (Function.uncurry log) p ∧ exp p.1 (log p.1 p.2) = p.2

abbrev PoseCoordinates (P : ProfileClass) := Coordinates P.poses P.Model
abbrev Error (P : ProfileClass) := ℝ × R3 × P.Model

def pose {P : ProfileClass} (a : P.settings) : P.poses := ⟨_, a.property.2.2⟩

def error {P : ProfileClass} (c : PoseCoordinates P) (a b : P.settings) : Error P :=
  (b.val.1 - a.val.1, b.val.2.1 - a.val.2.1, c.log (pose a) (pose b))

namespace Partition

variable {s : Schedule} {ι : Type} (d : s.Partition ι)

/-- The error section space, sup norm (for finitely many pieces). -/
abbrev Sections := ∀ i, C(d.piece i, Error (d.profile i))

/-- `e` records the error of b relative to target a. -/
def IsError (c : ∀ i, PoseCoordinates (d.profile i)) (a b : s.M) (e : d.Sections) : Prop :=
  ∀ i ν, e i ν =
    error (c i) (d.split ProfileClass.settings a i ν) (d.split ProfileClass.settings b i ν)

end Partition

/-- **Proposition 16.2**: interpolation at the center.
`L` stacks any finite number of observations. -/
def Interpolation : Prop :=
  (∀ P : ProfileClass, ∃ c : PoseCoordinates P,
    (∀ y x, (c.exp y x).val = P.orbit y x) ∧ (∀ y z, c.log y z = P.coord y z)) ∧
  ∀ s : Schedule, s.Good → ∀ (ι : Type) [Fintype ι] (d : s.Partition ι)
    (c : ∀ i, PoseCoordinates (d.profile i)) (target : s.M),
    CompleteSpace d.Sections ∧
    (∀ᶠ b in 𝓝 target, ∃! e, d.IsError c target b e) ∧
    ∀ ε > 0, ∀ (F : Finset s.K)
      (R : Type) [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
      (L : d.Sections →L[ℝ] R)
      (p : Budget) (G : Set ℝ), Valid s.K G →
        ∃ a : H, ∃ r > 0, Extras p G a r ∧ s.Fits target ε F a r ∧
          ∃ b : s.M, s.map a = b.val ∧
            ∃ e, d.IsError c target b e ∧ ‖e‖ < ε ∧ L e = 0

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Schedule
