module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Gravity
public import OAI.MathematicalPhysics.NewtonianGravity.Admissible
public import OAI.MathematicalPhysics.NewtonianGravity.Five.PropagationSpec

/-!
# Threshold theorems (Paper V) — statements

* `Gravity.Setup`: hypotheses. The quantum system uses mass-orthonormal
  coordinates for positions `x` and momenta `p`. The classical initial law
  is specified in the coordinates and normalized units of Paper I (see
  `Physics.Gravity`). When using normalized units throughout, take `m =
  P.mass` and `P.G = 1`; then `P.speed = 1`.
* `Gravity.PhysicalFinite`: interface to finite-time propagation.
* `Gravity.Thresholds`: both threshold results of §11.
  "Density positive almost everywhere" is expressed as reverse absolute
  continuity.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open Filter Topology Set MeasureTheory
open scoped NNReal OnePoint
open scoped FastNormed

section Readings

variable {α X : Type}

/-- Asymptotic tightness on a set (used with a compactification). -/
def TightOn [TopologicalSpace X] [MeasurableSpace X]
    (ν : α → ProbabilityMeasure X) (l : Filter α) (U : Set X) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ C ⊆ U, IsCompact C ∧ ∀ᶠ i in l, ν i Cᶜ < ε

/-- Every weak cluster law has at least `r` mass at `x`. In particular, for
every `a < r` and neighborhood of `x`, eventually that neighborhood has mass
larger than `a` (in compact metrizable `X`; see `AtomBound.eventually`). -/
def AtomBound [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : α → ProbabilityMeasure X) (l : Filter α) (x : X) (r : ℝ≥0) : Prop :=
  ∀ Λ, MapClusterPt Λ l ν → r ≤ Λ {x}

/-- The three laws: Husimi (joint), sharp position and sharp momentum. -/
structure Readings (α E : Type) [TopologicalSpace E] where
  joint : α → ProbabilityMeasure (K E)
  pos : α → ProbabilityMeasure (OnePoint E)
  mom : α → ProbabilityMeasure (OnePoint E)

variable {E : Type} [TopologicalSpace E]

/-- Mass at joint infinity and both marginal masses at infinity are `r`. -/
def K.InfinityMass (Λ : ProbabilityMeasure (K E)) (r : ℝ≥0) : Prop :=
  Λ {K.star} = r ∧ K.fstLaw Λ {∞} = r ∧ K.sndLaw Λ {∞} = r

namespace Readings

variable (ν : Readings α E) (l : Filter α)

def Tight (U : Set (E × E)) : Prop :=
  TightOn ν.joint l (K.emb '' U) ∧ TightOn ν.pos l {∞}ᶜ ∧ TightOn ν.mom l {∞}ᶜ

variable [T2Space E] [WeaklyLocallyCompactSpace E] [SecondCountableTopology E]

def Converges (Λ : ProbabilityMeasure (K E)) : Prop :=
  Tendsto ν.joint l (𝓝 Λ) ∧ Tendsto ν.pos l (𝓝 (K.fstLaw Λ)) ∧ Tendsto ν.mom l (𝓝 (K.sndLaw Λ))

/-- The lower bound holds for joint infinity, for both sharp laws, and
also for the two Husimi marginals individually. A positive lower bound
implies loss of tightness in each variable (`AtomBound.not_tight`). -/
def Lower (r : ℝ≥0) : Prop :=
  AtomBound ν.joint l K.star r ∧ AtomBound ν.pos l ∞ r ∧ AtomBound ν.mom l ∞ r ∧
  AtomBound (K.fstLaw ∘ ν.joint) l ∞ r ∧ AtomBound (K.sndLaw ∘ ν.joint) l ∞ r

end Readings
end Readings

namespace Gravity

variable {n d : ℕ} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (P : Gravity (Fin n) d E) (m : Mass (Fin n)) (l : Level d)
  (μ : ProbabilityMeasure (Phase (Fin n) d)) (ψ : ℝ → State E)

def embedLaw : ProbabilityMeasure (E × E) :=
  μ.map P.embedPhase

def limitLaw (t : ℝ) : ProbabilityMeasure (K E) :=
  P.system.classical t (P.embedLaw μ)

open Classical in
def observe (t : ℝ) (z : Phase (Fin n) d) : K E :=
  if P.speed * t ∈ (m.vf d).times z then
    K.emb (P.embedPhase ((m.vf d).flow (P.speed * t) z))
  else K.star

/-- Launch hypotheses. Given the others, `admissible` just rules out the
centered planar binary joint with zero angular momentum; see
`admissible_of_not_exception`. -/
structure Setup : Prop where
  reference : P.Reference m
  dim : d = 2 ∨ d = 3
  lab : l.isLab = !P.frame.centered
  admissible : m.Admissible l
  ac : (μ : Measure _) ≪ m.vol l
  launch : Tendsto (fun h => husimi h (ψ h)) (𝓝[>] 0) (𝓝 (P.embedLaw μ))

/-- Finite propagation interface. The limit observation can be expressed via
the reference flow. On surviving trajectories, reading positions and (scaled)
velocities back from this observation recovers that flow. -/
structure FiniteConclusion : Prop where
  good : ∀ᵐ z ∂(P.embedLaw μ).toMeasure, ∀ t, z ∈ P.system.good t
  path : ∀ᵐ z ∂μ.toMeasure, ∀ t, P.system.F t (P.embedPhase z) = P.observe m t z
  measurable_observe (t) : Measurable (P.observe m t)
  law (t) : (P.limitLaw μ t : Measure _) = Measure.map (P.observe m t) μ
  recovery : ∀ᵐ z ∂μ.toMeasure, ∀ t ∈ (m.vf d).times z,
    P.readPhase (P.embedPhase ((m.vf d).flow t z)) = (m.vf d).flow t z
  tendsto {α : Type} {f : Filter α} {h τ : α → ℝ} {t}
      (hh : Tendsto h f (𝓝[>] 0)) (ht : Tendsto τ f (𝓝 t)) :
    Tendsto (fun i => P.system.joint (h i) (ψ (h i)) (τ i)) f (𝓝 (P.limitLaw μ t)) ∧
    Tendsto (fun i => P.system.position (h i) (ψ (h i)) (τ i)) f (𝓝 (K.fstLaw (P.limitLaw μ t))) ∧
    Tendsto (fun i => P.system.momentum (h i) (ψ (h i)) (τ i)) f (𝓝 (K.sndLaw (P.limitLaw μ t)))

def PhysicalFinite : Prop :=
  ∀ {n d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Gravity (Fin n) d E} {m l μ ψ}, P.Setup m l μ ψ → P.FiniteConclusion m μ ψ

def readings {α : Type} (h τ : α → ℝ) : Readings α E where
  joint i := P.system.joint (h i) (ψ (h i)) (τ i)
  pos i := P.system.position (h i) (ψ (h i)) (τ i)
  mom i := P.system.momentum (h i) (ψ (h i)) (τ i)

def scaledReadings (s : Side) (τ : ℝ → ℝ) : Readings ℝ E where
  joint h := P.system.scaled h (ψ h) s (τ h)
  pos h := P.system.scaledPos h (ψ h) s (τ h)
  mom h := P.system.momentum h (ψ h) (s.time (τ h))

/-- Cumulative law of finite lifetimes. -/
def defect (s : Side) (t : ℝ) : ℝ≥0 :=
  μ {z | (m.vf d).life s z ≤ ENNReal.ofReal (P.speed * t)}

/-- Least mass at (joint, position, or momentum) infinity. -/
def escapeMass (s : Side) : ℝ≥0 :=
  μ {z | m.Explosive s z} + μ {z | m.Super s z}

/-- Both Newtonian threshold conclusions. Statements about `s : Side`
apply both towards the future (`s.time t = t`) and towards the past
(`s.time t = -t`); `τ h` in the long-time assertions is elapsed time.
`FiniteConclusion` includes goodness and convergence as in Theorem 1.1.

* Through five bodies: uniform tightness on compact time intervals
  (product filter means eventually in `h` uniformly over the interval).
  From six, for equivalent launch laws: the limiting mass at infinity
  strictly increases with elapsed time; in particular there is loss of
  tightness at each nonzero time.
* On diverging time scales: the least mass at joint infinity and the least
  marginal masses are attained simultaneously. Through four bodies: this
  minimum is zero, yielding asymptotic tightness on some time scale.
  From five, for equivalent launch laws: this minimum is positive, yielding
  loss of tightness on *every* such scale.

In both cases "loss" follows from a positive lower bound at infinity;
see `AtomBound.eventually` and `AtomBound.not_tight`. -/
structure Results : Prop extends P.FiniteConclusion m μ ψ where
  finite_mass (s : Side) {t} (ht : 0 ≤ t) :
    K.InfinityMass (P.limitLaw μ (s.time t)) (P.defect m μ s t)
  fixed_lower (s : Side) {t} (ht : 0 ≤ t) :
    (P.readings ψ id (fun _ => s.time t)).Lower (𝓝[>] 0) (P.defect m μ s t)
  tight (h : n ≤ 5) (I : Set ℝ) (hc : IsCompact I) :
    (P.readings ψ Prod.fst Prod.snd).Tight (𝓝[>] 0 ×ˢ 𝓟 I) P.system.omega
  defect_zero (s) : P.defect m μ s 0 = 0
  defect_small (s) (h : n ≤ 5) (t) : P.defect m μ s t = 0
  continuous_defect (s) : Continuous (P.defect m μ s)
  strict (s) (h : 6 ≤ n) (hac : m.vol l ≪ μ) :
    StrictMonoOn (P.defect m μ s) (Ici 0) ∧ ∀ t, P.defect m μ s t < 1
  scaled_lower (s) {τ} (ht : Tendsto τ (𝓝[>] 0) atTop) :
    (P.scaledReadings ψ s τ).Lower (𝓝[>] 0) (escapeMass m μ s)
  attain (s) : ∃ τ Λ, Tendsto τ (𝓝[>] 0) atTop ∧
    (P.scaledReadings ψ s τ).Converges (𝓝[>] 0) Λ ∧
    K.InfinityMass Λ (escapeMass m μ s) ∧
    (escapeMass m μ s = 0 → (P.scaledReadings ψ s τ).Tight (𝓝[>] 0) univ)
  escape_zero (s) (h : n ≤ 4) : escapeMass m μ s = 0
  escape_pos (s) (h : 5 ≤ n) (hac : m.vol l ≪ μ) : 0 < escapeMass m μ s

def Thresholds : Prop :=
  ∀ {n d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Gravity (Fin n) d E} {m l μ ψ}, P.Setup m l μ ψ → P.Results m l μ ψ

theorem Thresholds.physicalFinite (h : Thresholds) : PhysicalFinite :=
  fun hs => (h hs).toFiniteConclusion

end Gravity
end OAI.MathematicalPhysics.NewtonianGravity.Five
