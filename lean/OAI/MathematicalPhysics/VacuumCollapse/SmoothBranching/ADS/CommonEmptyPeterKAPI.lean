module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKDefs

/-!
# Sphere spectra and sine in zoom calculus: interfaces

`[KS3.SineTheory]` for the sine operator.
`[KS2.Peter]` for Legendre and the scalar spectrum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Set Matrix

namespace KS3

structure SineOn [Zoom] (B : Type) [AddCommGroup B] [Module K B]
    [Prices B] [Arcs B] [Cart B] {R : Type} [Reps B R] : Prop where
  -- Alternate formulas and initial data
  sine_right {f : KS3 → B} : Lifts f → ∀ t p,
    sine t f p = t.sin • ∫ᶻ u, f (p * polar t u) ∂kProb2
  sine_left {f : KS3 → B} : Lifts f → ∀ t p,
    sine t f p = t.sin • ∫ᶻ u, f (polar t u * p) ∂kProb2
  sine_zero (f : KS3 → B) : sine 0 f = 0
  slopeSine_zero {f : KS3 → B} : SmoothZ f univ → slopeSine 0 f = f
  sine_pi (f : KS3 → B) (t p) : sine (t+K.pi) f p = -sine t f (-p)
  periodic (f : KS3 → B) {n} : IntK n → ∀ t, sine (t+2*K.pi*n) f = sine t f
  -- Continuity and regularity
  lifts_sine {f : KS3 → B} : Lifts f → Lifts (fun x : KESU => sine x.1 f x.2)
  regular_sine {f : KS3 → B} {r} : 0 ≤ r → RegularZ r f univ →
    RegularZ r (fun x : KESU => sine x.1 f x.2) univ
  regular_sine_param {α β : Type} [Arcs α] [KClose α] [Reps α β]
      {f : α × KS3 → B} {s : Set α} {r} :
    0 ≤ r → RegularZ r f (s ×ˢ univ) →
    RegularZ r (fun x : α × KESU => sine x.2.1 (fun p => f (x.1,p)) x.2.2) (s ×ˢ univ)
  -- Wave equation
  wave {f : KS3 → B} : SmoothZ f univ →
    ∀ t p, difZ (fun s => slopeSine s f p) t 1 = lap (sine t f) p - sine t f p
  kQderiv_sine {f : KS3 → B} : SmoothZ f univ →
    ∀ i t, kQderiv i (sine t f) = sine t (kQderiv i f)
  kEderiv_sine {f : KESU → B} : SmoothZ f univ →
    ∀ i s t p, kEderiv i (fun x => sine s (fun q => f (x.1,q)) x.2) (t,p) =
      sine s (fun q => kEderiv i f (t,q)) p

class SineTheory : Prop where
  forTarget [Zoom] (B : Type) [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] : SineOn B
  sine_adjoint [Zoom] {f g : KS3 → KC} : Lifts f → Lifts g → ∀ t,
    ∫ᶻ p, sine t f p * g p ∂kArea3 = ∫ᶻ p, f p * sine t g p ∂kArea3
  models [Zoom] {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
      {R : Type} [Reps B R] [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart B R]
      {f : KS3 → B} {g : Hy (S3 → R)} :
    ModelsOn f g univ → Ev (Continuous g) →
    ModelsOn (fun x : KESU => sine x.1 f x.2) (fun x : ESU => S3.sine x.1 g x.2) univ

end KS3

namespace KS2

section
variable [Zoom]

/-- Spectral labels: nonnegative integers. -/
def labels : Set K := {n | 0 ≤ n ∧ IntK n}

/-- First derivative on and near [−1,1]. -/
def legendreD (n x : K) : K := difZ (legendre n) x 1

/-- Effective support condition, for a symbol applied to a given input. -/
def Window (r : ℝ) {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (a : K → K) (f : KS2 → B) : Prop :=
  ∀ n ∈ labels, ¬ Price (-r) n → a n = 0 ∨ project n f = 0

end

structure PeterOn [Zoom] (B : Type) [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {R : Type} [Reps B R] : Prop where
  -- Projectors (no need n ∈ labels)
  project_deg {f : KS2 → B} : Lifts f → ∀ n, HasDegree n (project n f)
  project_of_deg {f : KS2 → B} {n} : HasDegree n f →
    ∀ m, project m f = if m = n then f else 0
  project_none {f : KS2 → B} {n} : n ∉ labels → project n f = 0
  complete {f : KS2 → B} : Lifts f → (∀ n ∈ labels, project n f = 0) → f = 0
  parity {n} {f : KS2 → B} : HasDegree n f →
    ∀ x, f (-x) = K.cos (K.pi*n) • f x
  deg_zero {f : KS2 → B} : HasDegree 0 f ↔ ∃ b, f = fun _ => b
  deg_one {f : KS2 → B} : HasDegree 1 f ↔
    ∃ v : Fin 3 → B, f = fun x => ∑ i, x.1 i • v i
  project_add {f g : KS2 → B} : Lifts f → Lifts g →
    ∀ n, project n (f+g) = project n f + project n g
  project_sub {f g : KS2 → B} : Lifts f → Lifts g →
    ∀ n, project n (f-g) = project n f - project n g
  project_smul {f : KS2 → B} : Lifts f →
    ∀ n (z : K), project n (z • f) = z • project n f
  -- Rotations
  project_rotate {f : KS2 → B} : Lifts f →
    ∀ n q, project n (f ∘ rotate q) = project n f ∘ rotate q
  project_orthogonal {f : KS2 → B} (O : Matrix (Fin 3) (Fin 3) K) (T : KS2 → KS2) :
    Lifts f → Oᵀ * O = 1 → (∀ x, (T x).1 = O *ᵥ x.1) →
      ∀ n, project n (f ∘ T) = project n f ∘ T
  funk {n} {f : KS2 → B} : HasDegree n f →
    ∀ g : K → K, LiftsOn g (Icc (-1) 1) → ∀ x,
      ∫ᶻ y, g (x.1 ⬝ᵥ y.1) • f y ∂kProb2 =
        ((∫ᶻ t in -1..1, g t * legendre n t)/2) • f x
  -- Laplacian
  regular {n r} {f : KS2 → B} :
    0 ≤ r → Price (-r) n → HasDegree n f → RegularZ r f univ
  deg_iff {n} {f : KS2 → B} : n ∈ labels →
    (HasDegree n f ↔ SmoothZ f univ ∧ lap f = (-n*(n+1)) • f)
  project_eigen {f : KS2 → B} : SmoothZ f univ →
    ∀ n, project n (lap f) = (-n*(n+1)) • project n f
  kRderiv_project {f : KS2 → B} : SmoothZ f univ →
    ∀ i n, kRderiv i (project n f) = project n (kRderiv i f)
  -- Spectral characterization
  regular_iff {f : KS2 → B} {r} : 0 ≤ r →
    (RegularZ r f univ ↔ Lifts f ∧ ∀ n ∈ labels, ¬ Price (-r) n → project n f = 0)
  reconstruct {f : KS2 → B} : SmoothZ f univ →
    ∀ x, ∫ᶻ n, project n f x ∂gridZ = f x
  -- Estimates & lifting
  price_project {r n} : 0 ≤ r → Price (-r) n → ∀ {f : KS2 → B}, Lifts f →
    ∀ {p}, Price p f → Price (p-r) (project n f)
  liftsOn_project {f : KS2 → B} : Lifts f →
    LiftsOn (fun z : K × KS2 => project z.1 f z.2) ({n | IntK n} ×ˢ univ)
  liftsOn_project_param {α β : Type} [Reps α β] {f : α → KS2 → B} {s : Set α} :
    LiftsOn (Function.uncurry f) (s ×ˢ univ) →
    LiftsOn (fun z : α × K × KS2 => project z.2.1 (f z.1) z.2.2) (s ×ˢ ({n | IntK n} ×ˢ univ))
  arc_project {f : K → KS2 → B} : Arc f → (∀ t ∈ delta, Lifts (f t)) →
    ∀ n, Arc (fun t => project n (f t))
  regular_project_param {α β : Type} [Arcs α] [KClose α] [Reps α β] {s : Set α}
      {f : α → KS2 → B} {r n} :
    0 ≤ r → Price (-r) n → RegularZ r (Function.uncurry f) (s ×ˢ univ) →
    RegularZ r (fun z : α × KS2 => project n (f z.1) z.2) (s ×ˢ univ)
  -- Multiplier
  project_multiplier {r a} {f : KS2 → B} :
    LiftsOn a labels → Lifts f → Window r a f →
      ∀ n, project n (multiplier a f) = a n • project n f
  regular_multiplier {r a} {f : KS2 → B} :
    0 ≤ r → LiftsOn a labels → Lifts f → Window r a f →
      RegularZ r (multiplier a f) univ
  price_multiplier {r a} {f : KS2 → B} :
    0 ≤ r → LiftsOn a labels → Lifts f → Window r a f →
    ∀ {q}, (∀ n ∈ labels, Price (-r) n → Price q (a n)) →
    ∀ {p}, Price p f → Price (p+q-2*r) (multiplier a f)
  liftsOn_multiplier {α β : Type} [Reps α β] {f : α → KS2 → B} {a : α → K → K}
      {s : Set α} {r} :
    LiftsOn (Function.uncurry f) (s ×ˢ univ) →
    LiftsOn (Function.uncurry a) (s ×ˢ labels) →
    (∀ t ∈ s, Window r (a t) (f t)) →
    LiftsOn (fun z : α × KS2 => multiplier (a z.1) (f z.1) z.2) (s ×ˢ univ)
  arc_multiplier {f : K → KS2 → B} {a : K → K → K} {r} :
    Arc f → (∀ n ∈ labels, Arc (fun t => a t n)) →
    (∀ t ∈ delta, LiftsOn (a t) labels) → (∀ t ∈ delta, Lifts (f t)) →
    (∀ t ∈ delta, Window r (a t) (f t)) →
    Arc (fun t => multiplier (a t) (f t))
  regular_multiplier_param {α β : Type} [Arcs α] [KClose α] [Reps α β] {s : Set α}
      {f : α → KS2 → B} {r a} :
    0 ≤ r → LiftsOn a labels → RegularZ r (Function.uncurry f) (s ×ˢ univ) →
    RegularZ r (fun z : α × KS2 => multiplier a (f z.1) z.2) (s ×ˢ univ)

class Peter : Prop where
  forTarget [Zoom] (B : Type) [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] : PeterOn B
  models [Zoom] {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
      {R : Type} [Reps B R] [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart B R]
      {f : KS2 → B} {g : Hy (S2 → R)} :
    ModelsOn f g univ → Ev (Continuous g) → ∀ {n : K} {l : Hy ℕ}, Reads n (↑l) →
      ModelsOn (project n f) (S2.project l g) univ
  -- Scalar comparisons
  adjoint [Zoom] {f g : KS2 → K} : Lifts f → Lifts g → ∀ n,
    ∫ᶻ x, project n f x * g x ∂kProb2 = ∫ᶻ x, f x * project n g x ∂kProb2
  parseval [Zoom] {f g : KS2 → K} : SmoothZ f univ → Lifts g →
    ∫ᶻ x, f x * g x ∂kProb2 =
      ∫ᶻ n, (∫ᶻ x, project n f x * project n g x ∂kProb2) ∂gridZ
  -- Kernel
  kernel_deg [Zoom] (n x) : HasDegree n (kernel n x)
  kernel_symm [Zoom] (n x y) : kernel n x y = kernel n y x
  kernel_bound [Zoom] (n x y) : |kernel n x y| ≤ |2*n+1|
  liftsOn_kernel [Zoom] : LiftsOn (fun z : K × KS2 × KS2 => kernel z.1 z.2.1 z.2.2)
    ({n | IntK n} ×ˢ univ)
  regular_zonal [Zoom] {n r} : 0 ≤ r → Price (-r) n →
    RegularZ r (fun z : KS2 × KS2 => legendre n (z.1.1 ⬝ᵥ z.2.1)) univ
  regular_cos [Zoom] {n r} : 0 ≤ r → Price (-r) n →
    RegularZ r (fun t => legendre n (K.cos t)) univ
  zonal [Zoom] (n) (x : KS2) {z} : |z| ≤ 1 →
    (∫ᶻ t in 0..2*K.pi, legendre n (x.1 ⬝ᵥ (longitude t z).1))/(2*K.pi) =
      legendre n (x.1 2) * legendre n z
  -- Legendre
  legendre_none [Zoom] {n} : n ∉ labels → legendre n = 0
  reads_legendre [Zoom] {n x : K} {l : Hy ℕ} {t : Hy ℝ} :
    Reads n (↑l) → |x| ≤ 1 → Reads x t →
      Reads (legendre n x) (S2.legendre l t)
  reads_legendreD [Zoom] {n x : K} {l : Hy ℕ} {t : Hy ℝ} :
    Reads n (↑l) → |x| ≤ 1 → Reads x t →
      Reads (legendreD n x) (deriv (S2.legendre l) t)
  liftsOn_legendre [Zoom] : LiftsOn (Function.uncurry legendre)
    ({n | IntK n} ×ˢ Icc (-1) 1)
  liftsOn_legendreD [Zoom] : LiftsOn (Function.uncurry legendreD)
    ({n | IntK n} ×ˢ Icc (-1) 1)
  regular_legendre [Zoom] {n r} : 0 ≤ r → Price (-r) n →
    RegularZ (2*r) (legendre n) (Icc (-1) 1)
  legendre_bound [Zoom] (n x) : |x| ≤ 1 → |legendre n x| ≤ 1
  legendre_lip [Zoom] (n x y) : |x| ≤ 1 → |y| ≤ 1 →
    |legendre n x - legendre n y| ≤ (n+1)^2 * |x-y|
  legendreD_bound [Zoom] (n x) : |x| ≤ 1 → |legendreD n x| ≤ (n+1)^2
  legendre_neg [Zoom] (n x) : |x| ≤ 1 → legendre n (-x) = K.cos (K.pi*n) * legendre n x
  legendre_one [Zoom] {n} : n ∈ labels → legendre n 1 = 1
  legendre_zero [Zoom] (x) : |x| ≤ 1 → legendre 0 x = 1
  legendre_linear [Zoom] (x) : |x| ≤ 1 → legendre 1 x = x
  legendre_lower [Zoom] {n} : n ∈ labels → IntK (n/2) → 1/(n+1) ≤ |legendre n 0|
  legendre_circle [Zoom] (n) :
    (∫ᶻ t in 0..2*K.pi, legendre n (K.cos t))/(2*K.pi) = legendre n 0 ^ 2
  legendre_rec [Zoom] {n x} : n ∈ labels → |x| ≤ 1 →
    (n+1) * legendre (n+1) x = (2*n+1) * (x * legendre n x) - n * legendre (n-1) x
  legendre_deriv [Zoom] {n x} : n ∈ labels → |x| ≤ 1 →
    (1-x^2) * legendreD n x = n * (legendre (n-1) x - x * legendre n x)
  legendre_ode [Zoom] (n x) : |x| ≤ 1 →
    (1-x^2) * difZ (legendreD n) x 1 - 2*x * legendreD n x = -n*(n+1)*legendre n x
  legendre_int [Zoom] (m) {n} : n ∈ labels →
    (∫ᶻ t in -1..1, legendre m t * legendre n t) = if m = n then 2/(2*n+1) else 0

end KS2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
