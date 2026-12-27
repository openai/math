module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5.P5


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track

open Set Metric Filter Real MeasureTheory Function InnerProductSpace Polynomial P5
open scoped Topology unitInterval

/-- Canonical representative (value at a logarithmic singularity =
value of the regular part), prescribed on the initial half-plane. -/
def Profile (f v b : ℂ → ℝ) : Prop :=
  (∀ z, Ports.Central v z (b z) (v z)) ∧ EqOn v f initial

def logModulus (L : ℂ → ℂ) (z : ℂ) : ℝ := log ‖L z‖

def UnitOn (L : ℂ → ℂ) (s : Set ℂ) : Prop :=
  AnalyticOnNhd ℂ L s ∧ ∀ z ∈ s, L z ≠ 0

/-- Continued logarithmic derivative; irrelevant value at poles. -/
def dLog (v b : ℂ → ℝ) (z : ℂ) : ℂ :=
  if b z = 0 then fderiv ℝ v z 1 - Complex.I * fderiv ℝ v z Complex.I else 0

/-! ## Growth -/

def M (y : ℝ) : ℝ := 1 + log (2 + |y|)

def H (y : ℝ) : ℝ := 1 + log (M y)

def disk (y R : ℝ) : Set ℂ := closedBall (Complex.I * y) R

def mass (b : ℂ → ℝ) (s : Set ℂ) : ℝ := ∑ᶠ z ∈ s, |b z|

def Sloped (b : ℂ → ℝ) (ρ : ℝ) : Prop :=
  (fun R => mass b (closedBall 0 R)) =O[atTop] fun R => R ^ ρ

def LocalFractions (v b : ℂ → ℝ) (Q : ℂ → ℂ) : Prop :=
  ∃ (C : ℝ) (d : ℕ) (K : ℕ → ℝ), 1 ≤ C ∧ 1 ≤ d ∧ ∀ y R : ℝ,
    1 ≤ R → (y = 0 ∨ C * H y ^ d ≤ R) →
    mass b (disk y R) +
      (∫ z in disk y R, |v z| + R * ‖Q z‖) / R^2 ≤ C * (M y + R) * R ∧
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (disk y R) ∧
      (∀ z ∈ disk y R, b z = 0 →
        Q z = (∑ᶠ w ∈ disk y (2*R), b w / (z-w)) + h z) ∧
      ∀ j, ∀ z ∈ disk y R, ‖iteratedDeriv j h z‖ ≤ K j * (M y + R) / R^j

structure Geometry (v b : ℂ → ℝ) (Q : ℂ → ℂ) : Prop where
  flecks : Ports.Flecks (support b)
  initial_zero : ∀ z ∈ initial, b z = 0
  harmonic : HarmonicOnNhd v (support b)ᶜ
  integrable : LocallyIntegrable v ∧ LocallyIntegrable Q
  meromorphic : Meromorphic Q
  analytic : AnalyticOnNhd ℂ Q (support b)ᶜ
  simple : ∀ z ∈ support b, meromorphicOrderAt Q z = ((-1 : ℤ) : WithTop ℤ)
  residue (z) : Tendsto (fun w => (w-z) * Q w) (𝓝[≠] z) (𝓝 (b z : ℂ))
  proximity : ValueDistribution.proximity Q ⊤ =O[atTop] log
  characteristic : ValueDistribution.characteristic Q ⊤ =O[atTop] fun R => R^3
  quadratic : Sloped b 2
  signed : (fun R => ∑ᶠ z ∈ closedBall (0:ℂ) R, b z / z^2) =O[atTop] fun _ => (1 : ℝ)
  fractions : LocalFractions v b Q
  cubic : ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ y R : ℝ, C * M y ^ d ≤ R →
    ((disk y R ∩ support b).ncard : ℝ) ≤ C * R^3
  strip : ∃ C : ℝ, ∀ A R : ℝ, 1 ≤ A → A ≤ R →
    mass b {z | |z.im| ≤ R ∧ |z.re| ≤ A} ≤ C * R * (A + log R)

/-! ## Factorization -/

def correction (k : ℕ) (w : ℂ) : ℂ := ∑ j ∈ Finset.Ioc 0 k, w^j / j

def primary (k : ℕ) (w : ℂ) : ℂ := (1-w) * Complex.exp (correction k w)

/-- Includes a null term at w=0. -/
def logTerm (b : ℂ → ℝ) (k : ℕ) (w z : ℂ) : ℝ :=
  b w * log ‖primary k (z/w)‖

def dTerm (b : ℂ → ℝ) (k : ℕ) (w z : ℂ) : ℂ :=
  if w = 0 then 0 else b w * z^k / (w^k * (z-w))

/-- Normal convergence on compact subsets avoiding the atoms;
also absolute convergence in local L¹ on the plane. -/
def Normal {E : Type} [NormedAddCommGroup E] (b : ℂ → ℝ) (a : ℂ → ℂ → E) : Prop :=
  (∀ K : Set ℂ, IsCompact K → K ⊆ (support b)ᶜ →
    ∃ u : ℂ → ℝ, Summable u ∧ ∀ w, ∀ z ∈ K, ‖a w z‖ ≤ u w) ∧
  (∀ w, LocallyIntegrable (a w)) ∧
  ∀ K : Set ℂ, IsCompact K → Summable (fun w => ∫ z in K, ‖a w z‖)

def IsProduct (v b : ℂ → ℝ) (k : ℕ) (P : Polynomial ℂ) : Prop :=
  (P.eval 0).im = 0 ∧ ∀ z, b z = 0 →
    v z = (P.eval z).re + b 0 * log ‖z‖ + ∑' w, logTerm b k w z

def Factorizes (v b : ℂ → ℝ) (Q : ℂ → ℂ) (k : ℕ) : Prop :=
  Normal b (logTerm b k) ∧ Normal b (dTerm b k) ∧
  ∃ P, IsProduct v b k P ∧ P.natDegree ≤ k ∧ P.eval 0 = (v 0 : ℂ) ∧
    (∀ P', IsProduct v b k P' → P' = P) ∧
    ∀ z, b z = 0 →
      Q z = (derivative P).eval z + b 0 / z + ∑' w, dTerm b k w z

structure AtSlope (v b : ℂ → ℝ) (Q : ℂ → ℂ) (ρ : ℝ) : Prop where
  moment : ∀ q : ℝ, ρ < q → Summable (fun w => |b w| / ‖w‖ ^ q)
  area : ∀ q : ℝ, ρ < q →
    (fun R => ∫ z in closedBall (0:ℂ) R, ‖Q z‖) =O[atTop] fun R => R ^ (q+1)
  factorization : Factorizes v b Q ⌊ρ⌋₊

/-- Holomorphic unit germ with log modulus v. -/
def UnitGerm (v : ℂ → ℝ) (u : ℂ → ℂ) (x : ℂ) : Prop :=
  AnalyticAt ℂ u x ∧ ∀ᶠ z in 𝓝 x, ‖u z‖ = exp (v z)

def Bound (U : ℂ → ℂ) (q : ℝ) : Prop :=
  ∃ C : ℝ, ∀ z, ‖U z‖ ≤ exp (C * (1 + ‖z‖ ^ q))

def Growth (b : ℂ → ℝ) (U : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ U univ ∧ Bound U 2 ∧
  ∀ ρ : ℝ, 0 ≤ ρ → Sloped b ρ → ∀ q, ρ < q → Bound U q

def IntegralAtoms (b : ℂ → ℝ) (n : ℕ) : Prop :=
  ∀ z, ∃ m : ℤ, n * b z = m

/-- Power criterion, with a *common* meromorphic quotient up to phase,
satisfying all applicable growth conclusions. Meromorphic agreement
here is as usual on a punctured neighborhood. -/
structure Powers (v b : ℂ → ℝ) (n : ℕ) : Prop where
  criterion (u x) : UnitGerm v u x →
    ((∃ G, Meromorphic G ∧ G =ᶠ[𝓝[≠] x] u ^ n) ↔ IntegralAtoms b n)
  quotient : IntegralAtoms b n →
    ∃ U V, Growth b U ∧ Growth b V ∧ (∃ z, V z ≠ 0) ∧
      ∀ u x, UnitGerm v u x →
        ∃ c : ℂ, ‖c‖ = 1 ∧ (fun z => c * U z / V z) =ᶠ[𝓝[≠] x] u ^ n

/-! ## Phase -/

/-- Winding number, with convention zero on the path itself. -/
def Index {x : ℂ} (γ : Path x x) (w : ℂ) (n : ℤ) : Prop :=
  (∃ t, γ t = w) ∧ n = 0 ∨
  ∃ l : I → ℂ, Continuous l ∧
    (∀ t, Complex.exp (l t) = γ t - w) ∧
    l 1 - l 0 = 2 * π * Complex.I * n

def turn (r : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * r)

/-- Phase formula. We give it even for branches through poles,
with zero index at those poles (the corresponding residues are
necessarily integral in this case). -/
structure Travel (v b : ℂ → ℝ) (u : ℂ → ℂ) (x : ℂ) : Prop where
  continues (y) (γ : Path x y) : (∀ t, b (γ t) = 0) → ∃ F, Branch u γ F
  modulus (y) (γ : Path x y) (F) : Branch u γ F →
    ∀ t, b (γ t) = 0 → UnitGerm v (F t) (γ t)
  index (γ : Path x x) : ∃! n : ℂ → ℤ, ∀ w, Index γ w (n w)
  multiplier (γ : Path x x) (n : ℂ → ℤ) :
    (∀ w, Index γ w (n w)) → (support (fun w => b w * n w)).Finite ∧
      ∀ F, Branch u γ F →
        F 1 =ᶠ[𝓝 x] (fun z => turn (∑ᶠ w, b w * n w) * u z)

open scoped ComplexOrder in
def RayPositive (L : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, 1/2 < x → 0 < L x

def Leads (r : ℕ) (f : ℂ → ℂ) (c : ℂ) : Prop :=
  c ≠ 0 ∧ ∃ u, AnalyticAt ℂ u 0 ∧ u 0 = c ∧
    f =ᶠ[𝓝 0] fun z => z^r * u z

/-- Leading coefficient for an upper detour. -/
def upper (v b : ℂ → ℝ) : ℂ :=
  exp (v 0) * turn ((∑ᶠ y ∈ Ioc (0:ℝ) (1/2), b y) / 2)

def phases (b : ℂ → ℝ) : Subgroup ℂˣ :=
  Subgroup.closure {u | ∃ w, (u : ℂ) = turn (b w)}

def Detour (b : ℂ → ℝ) (ε : ℝ) {x : ℂ} (γ : Path x 0) : Prop :=
  ∀ t, 0 ≤ (γ t).re ∧ (γ t).im ∈ Ico 0 ε ∧ (t ≠ 1 → b (γ t) = 0)

structure Phase (v b : ℂ → ℝ) (L : ℂ → ℂ) (r : ℕ) (x : ℝ) : Prop where
  detour : ∃ ε > 0, (∃ γ : Path (x : ℂ) 0, Detour b ε γ) ∧
    ∀ γ : Path (x : ℂ) 0, Detour b ε γ →
      ∃ F, Branch L γ F ∧ Leads r (F 1) (upper v b)
  all (γ : Path (x : ℂ) 0) (F) : Branch L γ F →
    ∃ u ∈ phases b, Leads r (F 1) ((u : ℂ) * upper v b)
  realizes : ∀ u ∈ phases b, ∃ (γ : Path (x : ℂ) 0), ∃ F,
    (∀ t, t ≠ 1 → b (γ t) = 0) ∧ Branch L γ F ∧ Leads r (F 1) ((u : ℂ) * upper v b)
  unbroken : (∀ y ∈ Ioc (0:ℝ) (1/2), b y = 0) →
    ∃ f, AnalyticOnNhd ℂ f (initial ∪ {z | z.im = 0 ∧ 0 ≤ z.re}) ∧
      EqOn f L initial ∧ Leads r f (exp (v 0))

/-! ## Finite recovery -/

/-- Plug in the atoms and residues through radius T.
`Complex.log` is principal; on the disks used, for w with b w ≠ 0
and w ≠ 0, `1 - z/w` has positive real part. -/
def recover (b : ℂ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  let m := ⌊T / 3⌋₊
  b 0 * (correction m ((T - z) / T) - log T) +
    ∑ᶠ w ∈ closedBall (0:ℂ) T \ {0},
      b w * (log ‖primary m (T / (T - w))‖ + Complex.log (1 - z/w) +
        correction m ((T - z) / (T - w)) - correction m (T / (T - w)))

def Recovery (v b : ℂ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → (∀ z ∈ closedBall 0 R, z ≠ 0 → b z = 0) →
    ∃ g, AnalyticOnNhd ℂ g (closedBall 0 R) ∧ g 0 = (v 0 : ℂ) ∧
      (∀ z ∈ closedBall 0 R, (g z).re = v z - b 0 * log ‖z‖) ∧
      ∃ C : ℝ, ∀ᶠ T in atTop, ∀ z ∈ closedBall 0 R,
        ‖g z - recover b T z‖ ≤ C * (2:ℝ)^(-T/6)

/-- Further properties of the unique profile. -/
structure Facts (v b : ℂ → ℝ) : Prop where
  geometry : Geometry v b (dLog v b)
  slope : ∀ ρ : ℝ, 0 ≤ ρ → Sloped b ρ → AtSlope v b (dLog v b) ρ
  powers : ∀ n : ℕ, 0 < n → Powers v b n
  recovery : Recovery v b
  dlog (L) : UnitOn L initial → EqOn v (logModulus L) initial →
    EqOn (dLog v b) (logDeriv L) initial
  germ (x) : b x = 0 ↔ ∃ u, UnitGerm v u x
  travel (u x) : UnitGerm v u x → Travel v b u x
  phase (L) : UnitOn L initial → EqOn v (logModulus L) initial → RayPositive L →
    ∀ r : ℕ, b 0 = r → ∀ x, 1/2 < x → Phase v b L r x

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track
