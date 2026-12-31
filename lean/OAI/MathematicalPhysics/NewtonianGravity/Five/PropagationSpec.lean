module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.System.Classical
public import OAI.MathematicalPhysics.NewtonianGravity.Poly.Gauge
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Observable

@[expose] public section

noncomputable section

open MeasureTheory Topology Filter Set
open scoped OnePoint

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-- Convergence of probabilities against each continuous test, uniformly
over observation times in `I`. (`X` is compact in our uses.) -/
def UniformTests {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (f : ι → ℝ → ProbabilityMeasure X) (g : ℝ → ProbabilityMeasure X)
    (l : Filter ι) (I : Set ℝ) : Prop :=
  ∀ ϕ : C(X, ℝ), TendstoUniformlyOn
    (fun i t => ∫ x, ϕ x ∂(f i t)) (fun t => ∫ x, ϕ x ∂(g t)) l I

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Initial Husimi convergence in finite phase space. When we require `μ`
to give full mass to the regular set `S.omega`, this is included separately,
in our almost-sure hypotheses (like good launch at a time). -/
structure Initial {ι : Type*} (l : Filter ι) (h : ι → ℝ) (ψ : ι → State E)
    (μ : ProbabilityMeasure (E × E)) : Prop where
  small : Tendsto h l (𝓝[>] 0)
  init : Tendsto (fun i => husimi (h i) (ψ i)) l (𝓝 μ)

/-- Sign condition (1.3) used for simultaneous attainment in Theorem 1.2. -/
def System.Ordered (S : System E) : Prop :=
  ∃ θ ∈ Ioo (0 : ℝ) 2, ∀ i, 0 ≤ (S.pair i).c * (θ - (S.pair i).alpha)

namespace System

variable (S : System E)

/-- Husimi law observed at time t, compactified in each factor. -/
def joint (h : ℝ) (ψ : State E) (t : ℝ) : ProbabilityMeasure (K E) :=
  K.push (husimi h (S.evolve h t ψ))

/-- Position law observed at time t, compactified. -/
def position (h : ℝ) (ψ : State E) (t : ℝ) : ProbabilityMeasure (OnePoint E) :=
  K.onePush (posLaw (S.evolve h t ψ))

/-- Momentum law observed at time t, compactified. -/
def momentum (h : ℝ) (ψ : State E) (t : ℝ) : ProbabilityMeasure (OnePoint E) :=
  K.onePush (momLaw h (S.evolve h t ψ))

/-- **Theorem 1.1.** In elapsed (signed) observation time tending to a good
finite time, the joint Husimi law tends to the exact classical law, on
product compactification. Sharp position and momentum laws converge
as well (to its marginals); convergence is uniform in time against
continuous tests on good compact time intervals. -/
structure FiniteTheory : Prop where
  /-- Without any a.e. goodness hypothesis: the contribution of
  the good launches is a submeasure in every cluster limit (survivors
  transported classically; explosions by t taken to joint infinity).
  And position infinity entails momentum infinity a.s. -/
  submeasure {ι : Type} {l : Filter ι}
      {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
      (hi : Initial l h ψ μ)
      {t : ℝ} {τ : ι → ℝ} (ht : Tendsto τ l (𝓝 t))
      {Λ : ProbabilityMeasure (K E)}
      (hΛ : MapClusterPt Λ l (fun i => S.joint (h i) (ψ i) (τ i))) :
    (μ.toMeasure.restrict (S.good t)).map (S.F t) ≤ Λ.toMeasure ∧
    (∀ᵐ k ∂Λ.toMeasure, k.1 = ∞ → k.2 = ∞)
  tendsto {ι : Type} {l : Filter ι}
      {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
      (hi : Initial l h ψ μ)
      {t : ℝ} (hg : ∀ᵐ z ∂μ.toMeasure, z ∈ S.good t)
      {τ : ι → ℝ} (ht : Tendsto τ l (𝓝 t)) :
    Tendsto (fun i => S.joint (h i) (ψ i) (τ i)) l (𝓝 (S.classical t μ)) ∧
    Tendsto (fun i => S.position (h i) (ψ i) (τ i)) l (𝓝 (K.fstLaw (S.classical t μ))) ∧
    Tendsto (fun i => S.momentum (h i) (ψ i) (τ i)) l (𝓝 (K.sndLaw (S.classical t μ)))
  uniform {ι : Type} {l : Filter ι}
      {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
      (hi : Initial l h ψ μ)
      {I : Set ℝ} (hc : IsCompact I) (hg : ∀ t ∈ I, ∀ᵐ z ∂μ.toMeasure, z ∈ S.good t) :
    UniformTests (fun i => S.joint (h i) (ψ i)) (fun t => S.classical t μ) l I ∧
    UniformTests (fun i => S.position (h i) (ψ i))
      (fun t => K.fstLaw (S.classical t μ)) l I ∧
    UniformTests (fun i => S.momentum (h i) (ψ i))
      (fun t => K.sndLaw (S.classical t μ)) l I

end System

/-! ## Long-time comparisons -/

abbrev Qs (S : System E) := fun i => (S.pair i).Q

/-- Cluster averaging order (with ∞ as top). -/
def Averaged (S : System E) (a b : OnePoint E) : Prop :=
  ∀ y : E, b = y → ∃ x : E, a = x ∧ Poly.AvgLE (Qs S) x y

omit [MeasurableSpace E] [BorelSpace E] in
lemma Averaged.eq_infty {S : System E} {a b : OnePoint E} (h : Averaged S a b)
    (ha : a = ∞) : b = ∞ := by
  subst a
  cases b with
  | infty => rfl
  | coe y => obtain ⟨x, hx, _⟩ := h y rfl; cases hx

/-- Read momentum along the chosen time direction. -/
def signed (s : Side) : OnePoint E ≃ₜ OnePoint E :=
  match s with
  | .future => .refl _
  | .past => (Homeomorph.neg E).onePointCongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma signed_coe (s : Side) (x : E) : signed s x = (↑(s.time 1 • x) : OnePoint E) := by
  cases s <;> simp [signed]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma signed_infty (s : Side) : signed s (∞ : OnePoint E) = ∞ := by cases s <;> rfl

def Regular (S : System E) (a : OnePoint E) : Prop :=
  ∃ x ∈ S.reg, a = x

/-- Matching the final kinetic energy with the initial energy. -/
def Matches (S : System E) (s : Side) (z : E × E) (k : K E) : Prop :=
  z ∈ S.omega → Regular S k.1 →
  ∃ p : E, signed s k.2 = p ∧ ‖p‖ ^ 2 / 2 = ‖z.2‖ ^ 2 / 2 - S.pot z.1

/-- Threshold event using the support function of a body (for the unit
ball: speed greater than r). Contains infinity. -/
def above {S : System E} (B : Poly.Body (Qs S)) (r : ℝ) : Set (OnePoint E) :=
  {y | ∀ x : E, y = x → r < B.g x}

namespace System

/-- The comparisons in "Comparison with the classical velocity" (§6),
pointwise on a coupling of launch z and terminal outcome k.
`Regular` means finite and off every interaction plane; `Matches` means that for
a launch in Ω, regular scaled position entails finite momentum whose kinetic
energy equals launch energy.

We formulate this in a stronger form allowing arbitrary launch laws: the parts
comparing with classical asymptotic velocity apply on Ω minus collisions. -/
structure Comparison (S : System E) (s : Side) (z : E × E) (k : K E) : Prop where
  /-- Also the stronger segment inequality (Prop. long:chain). -/
  segment {y v : E} (hy : k.1 = y) (hv : signed s k.2 = v)
      {r : ℝ} (hr : r ∈ Icc 0 1) :
    Poly.AvgLE (Qs S) y ((1 - r) • y + r • v)
  energy : Matches S s z k
  terminal : Averaged S k.1 (signed s k.2)
  initial : z ∈ S.omega \ S.collision s → Averaged S (S.asymptotic s z) k.1
  diagonal : z ∈ S.omega \ S.collision s →
    Regular S (S.asymptotic s z) ∨ (S.Ordered ∧ Regular S k.1) →
    k.1 = S.asymptotic s z ∧ signed s k.2 = S.asymptotic s z

/-- Directional coupling relating a launch law and a long-time law. -/
def Coupled (S : System E) (s : Side)
    (μ : ProbabilityMeasure (E × E)) (Λ : ProbabilityMeasure (K E)) : Prop :=
  ∃ p : ProbabilityMeasure ((E × E) × K E),
    p.toMeasure.map Prod.fst = μ.toMeasure ∧ p.toMeasure.map Prod.snd = Λ.toMeasure ∧
    (∀ᵐ q ∂p.toMeasure, S.Comparison s q.1 q.2)

variable (S : System E)

/-- As `joint`, but observing in direction s at elapsed time t≥0,
with position divided by 1+t. -/
def scaled (h : ℝ) (ψ : State E) (s : Side) (t : ℝ) : ProbabilityMeasure (K E) :=
  K.scalePush (1 + t) (husimi h (S.evolve h (s.time t) ψ))

def scaledPos (h : ℝ) (ψ : State E) (s : Side) (t : ℝ) : ProbabilityMeasure (OnePoint E) :=
  K.oneScalePush (1 + t) (posLaw (S.evolve h (s.time t) ψ))

/-- **Theorem 1.2.** For observations at diverging times:

* In every cluster point of the laws, position-infinity entails
  momentum-infinity almost surely, and mass at joint infinity
  dominates classical escape probability.
* For a proper filter and with launch almost surely regular and avoiding
  collisions, one can choose times giving equality, with position marginal
  the classical asymptotic velocity law (we arrange an actual limit,
  hence uniqueness of cluster point).
* Under the ordering condition on powers this choice simultaneously
  gives equality for the marginal masses at infinity.
* When the joint laws converge, the sharp marginals do as well.

Also includes the directional coupling and the joint lower bound at
each speed (both in §6). Note scaled laws use the actual momentum,
so that for the past we flip the sign on its reading for comparison.
-/
structure LongTheory : Prop where
  lower {ι : Type} {l : Filter ι}
      {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
      (hi : Initial l h ψ μ)
      (s : Side)
      {τ : ι → ℝ} (ht : Tendsto τ l atTop)
      {Λ : ProbabilityMeasure (K E)}
      (hΛ : MapClusterPt Λ l (fun i => S.scaled (h i) (ψ i) s (τ i))) :
    K.fstLaw Λ {∞} = Λ {K.star} ∧ μ (S.escape s) ≤ Λ {K.star}
  attain {ι : Type} {l : Filter ι} [l.NeBot]
      {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
      (hi : Initial l h ψ μ)
      (s : Side) (hg : ∀ᵐ z ∂μ.toMeasure, z ∈ S.omega \ S.collision s) :
    ∃ (τ : ι → ℝ) (Λ : ProbabilityMeasure (K E)), Tendsto τ l atTop ∧
      Tendsto (fun i => S.scaled (h i) (ψ i) s (τ i)) l (𝓝 Λ) ∧
      K.fstLaw Λ = μ.map (S.asymptotic s) ∧
      K.fstLaw Λ {∞} = μ (S.escape s) ∧ Λ {K.star} = μ (S.escape s) ∧
      (S.Ordered → K.sndLaw Λ {∞} = μ (S.escape s))
  marginals {ι : Type} {l : Filter ι}
      {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
      (ψ : ι → State E) (s : Side) {τ : ι → ℝ} (ht : Tendsto τ l atTop)
      {Λ : ProbabilityMeasure (K E)}
      (hΛ : Tendsto (fun i => S.scaled (h i) (ψ i) s (τ i)) l (𝓝 Λ)) :
    Tendsto (fun i => S.scaledPos (h i) (ψ i) s (τ i)) l (𝓝 (K.fstLaw Λ)) ∧
    Tendsto (fun i => S.momentum (h i) (ψ i) (s.time (τ i))) l (𝓝 (K.sndLaw Λ))
  coupling {ι : Type} {l : Filter ι}
      {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
      (hi : Initial l h ψ μ) (s : Side) {τ : ι → ℝ} (ht : Tendsto τ l atTop)
      {Λ : ProbabilityMeasure (K E)}
      (hΛ : MapClusterPt Λ l (fun i => S.scaled (h i) (ψ i) s (τ i))) :
    S.Coupled s μ Λ
  speed {ι : Type} {l : Filter ι}
      {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
      (hi : Initial l h ψ μ) (s : Side) {τ : ι → ℝ} (ht : Tendsto τ l atTop)
      (B : Poly.Body (Qs S)) {r : ℝ} (hr : 0 ≤ r) :
    let U := above B r
    let V := signed s ⁻¹' U
    let m := μ.toMeasure (S.asymptotic s ⁻¹' U)
    m ≤ liminf (fun i => (S.scaled (h i) (ψ i) s (τ i)).toMeasure (U ×ˢ V)) l ∧
    m ≤ liminf (fun i => (S.scaledPos (h i) (ψ i) s (τ i)).toMeasure U) l ∧
    m ≤ liminf (fun i => (S.momentum (h i) (ψ i) (s.time (τ i))).toMeasure V) l

end System
end OAI.MathematicalPhysics.NewtonianGravity.Five
