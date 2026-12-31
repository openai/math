module

public import OAI.MathematicalPhysics.NewtonianGravity.EndLawDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Readings
import OAI.MathematicalPhysics.NewtonianGravity.Four.Real

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open Set Filter MeasureTheory
open scoped Topology

/-- Left-c.e.: limit of a computable nondecreasing sequence of rationals. -/
def LeftCE (o : Oracle) (x : ℝ) : Prop :=
  ∃ a : ℕ → ℚ, Comp o a ∧ Monotone a ∧ Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x)

lemma leftCE_iff {o : Oracle} {b : ℝ} : LeftCE o b ↔ Comp o (lower b) := by
  constructor
  · rintro ⟨s, cs, m, t⟩
    have mono : Monotone (fun n => (s n : ℝ)) := fun _ _ le => Rat.cast_le.mpr (m le)
    have c : Comp o (fun _ : Oracle => lower b) :=
      Comp.lower_of_tendsto (by effective) (fun _ => mono.ge_of_tendsto t) (fun _ => t)
    exact c.app Comp.orcl
  · intro h
    obtain ⟨s, cs, m, -, t⟩ := h.approx_lower'
    exact ⟨s, cs, m, t⟩

/-- Number-of-bodies hypothesis. -/
def Kind.Available (k : Kind) (N : ℕ) : Prop :=
  match k with
  | .super => 5 ≤ N
  | .expl => 6 ≤ N

variable {N d : ℕ}

/-- Event on explosions or superhyperbolic ends. -/
def powerEvent (k : Kind) (m : Mass (Fin N)) (p : EReal → EReal → Prop) :
    Set (Phase (Fin N) d) :=
  {z | k.Has m .future z ∧ p (m.lowerPower .future z) (m.upperPower .future z)}

/-! ## Common options -/

namespace Probabilities

variable (m : Mass (Fin N))

/-- Region A given by unanimous observations decoding to an accepted word. -/
def Unanimous (A : Set (Phase (Fin N) d)) : Prop :=
  ∃ (n : ℕ) (r : Readings N d n) (W : Set ℕ),
    0 < n ∧ r.Nonzero ∧ r.Effective (massOracle m) ∧
    W.Nonempty ∧ Comp (massOracle m) W ∧ A = ⋃ w ∈ W, r.agree m w

/-- The choices (i), (ii) for S and A. -/
def Observation (S A : Set (Phase (Fin N) d)) : Prop :=
  (A = univ ∧ ∃ t : ℝ, 0 < t ∧ Comp (massOracle m) t ∧
    S = {z | ENNReal.ofReal t < (m.vf d).life .future z}) ∨
  (Unanimous m A ∧ S = A)

def Region (A : Set (Phase (Fin N) d)) : Prop := A = univ ∨ Unanimous m A

/-- F or its complement. In these experiments, almost surely a finite
lifetime is an explosion. -/
def lifetime : Kind → Set (Phase (Fin N) d)
  | .expl => {z | (m.vf d).life .future z < ⊤}
  | .super => {z | (m.vf d).life .future z = ⊤}

def pinned : Kind → EReal
  | .expl => ⊤
  | .super => (9/8 : ℝ)

/-- Domain D₀ for lower-power probabilities, with switches for
requiring completeness in the past and for pinning v. -/
def domain (k : Kind) (A : Set (Phase (Fin N) d)) (past pin : Bool) : Set (Phase (Fin N) d) :=
  (A ∩ lifetime m k ∩ {z | past = true → (m.vf d).life .past z = ⊤}) ∩
    {z | pin = true → m.upperPower .future z = pinned k}

/-- Test the lower power on D₀. -/
def test (D : Set (Phase (Fin N) d)) (E : Set EReal) : Set (Phase (Fin N) d) :=
  D ∩ {z | m.lowerPower .future z ∈ E}

/-- Denominator choices for events in D₀: unconditional,
conditioned on A, conditioned on D₀. -/
def denominators (μ : Measure (Phase (Fin N) d)) (A D : Set (Phase (Fin N) d)) : Set ℝ :=
  {1, μ.real A, μ.real D}

/-- Measurability for the domain and tests. -/
def Testable (A D : Set (Phase (Fin N) d)) : Prop :=
  MeasurableSet A ∧ MeasurableSet D ∧ ∀ E : Set EReal, MeasurableSet E → MeasurableSet (test m D E)

/-! ## Three probabilities -/

/-- Compact with a computable Hausdorff name. -/
def Named (o : Oracle) (L : Set ℝ) : Prop :=
  IsCompact L ∧ ∃ a : ℕ → List ℚ, Comp o a ∧ ∀ n,
    (∀ x ∈ L, ∃ q ∈ a n, |x - q| ≤ 2⁻¹ ^ n) ∧
    (∀ q ∈ a n, ∃ x ∈ L, |x - q| ≤ 2⁻¹ ^ n)

/-- Common-power targets, with `univ` for no restriction. We don't
require L to be contained in the open ray, since we always intersect. -/
def LimitTarget (k : Kind) (N d : ℕ) (R : Oracle) (L : Set ℝ) : Prop :=
  L = univ ∨ ((L ∩ k.interior N d).Nonempty ∧ (Comp R L ∨ Named (jump R) L))

/-- G: convergence with common power in L. -/
def convergence (k : Kind) (L : Set ℝ) : Set (Phase (Fin N) d) :=
  powerEvent k m (fun u v => ∃ b ∈ L, k.floor < b ∧ u = b ∧ v = b)

end Probabilities

open Probabilities

/-- "Randomness of three probabilities". For five bodies the last
probability result (superhyperbolic choice) still holds. -/
structure ThreeProbabilities : Prop where
  small {N d : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)}
    (h : VariableExperiment m l μ) (hN : N ≤ 5) (L : Set ℝ) :
    μ (lifetime m .expl) = 0 ∧ μ (convergence m .expl L) = 0 ∧
    (N ≤ 4 → μ (convergence m .super L) = 0)
  triple {N d : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)}
    (h : VariableExperiment m l μ)
    {S A : Set (Phase (Fin N) d)} (obs : Observation m S A)
    {k : Kind} (hN : k.Available N) {L : Set ℝ} (hL : LimitTarget k N d (massOracle m) L) :
    let R := massOracle m
    let F := lifetime (d := d) m .expl
    let D := A ∩ lifetime m k
    let G := convergence (d := d) m k L
    MeasurableSet S ∧ MeasurableSet A ∧ MeasurableSet F ∧ MeasurableSet D ∧
    MeasurableSet G ∧ A ∩ G ⊆ D ∧
    ∀ b ∈ denominators μ A D,
      let p := μ.real (A ∩ G) / b
      0 < b ∧ IsOmega (iterJump R 2) (1 - p) ∧
      (6 ≤ N → ∀ a ∈ ({1, μ.real A} : Set ℝ),
        let s := μ.real S
        let f := μ.real (A ∩ F) / a
        IsOmega R s ∧ IsOmega (jump R) f ∧ MLRandom R volume ![s, f, p])

/-! ## Thresholds -/

/-- "Atoms and strict inequalities". -/
def ThresholdProbabilities : Prop :=
  ∀ {N d : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)},
  VariableExperiment m l μ → ∀ {A : Set (Phase (Fin N) d)}, Region m A →
  ∀ {k : Kind}, k.Available N → ∀ (past pin : Bool), (pin = true → k = .expl) →
    let D := domain m k A past pin
    let O := iterJump (massOracle m) k.kappa
    Testable m A D ∧
    ∀ a ∈ denominators μ A D,
      let p (E : Set EReal) := μ.real (test m D E) / a
      0 < a ∧ ∀ b ∈ k.interior N d,
        (0 < p {(b : EReal)} ↔ LeftCE O b) ∧
        (0 < p {(b : EReal)} →
          IsOmega (jump O) (1 - p {(b : EReal)}) ∧
          IsOmega (jump O) (p (Iio b)) ∧
          (k = .super → IsOmega (jump O) (p (Ioo 1 b))))

/-! ## Higher probabilities -/

namespace Probabilities

/-! ### Targets defined by digits

For target rank n+2, `passes n [e]` asks
`∀ i_0, ∃ i_1, ∀ i_2, ...` with n+1 quantifiers. For n even (odd)
we test that the digit at the resulting tuple is a one (zero).

We index digits as in the paper: by tuple sum, then lexicographic.
Sums are adjusted for zero-based coordinates (constant offset).
-/

namespace Digits

def earlier (l l' : List ℕ) : Prop :=
  l.sum < l'.sum ∨ (l.sum = l'.sum ∧ l < l')

def index (l : List ℕ) : ℕ :=
  {l' | l'.length = l.length ∧ earlier l' l}.ncard

def passes : ℕ → List ℕ → (ℕ → Prop) → Prop
  | 0, l, p => ∀ i, p (index (l ++ [i]))
  | n+1, l, p => ∀ i, ¬ passes n (l ++ [i]) p

/-- Binary tape with forced zeros in alternate positions.
Its fraction (sup of binary truncations) is the base-4 expansion
with digit 2 at k for `t k` true, 0 otherwise:
weight `2^-(2*k+1) = 2 * 4^-(k+1)`. -/
def spread (t : ℕ → Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then t (i / 2) else false

def value (a b : ℚ) (t : ℕ → Bool) : ℝ :=
  (a : ℝ) + ((b : ℝ) - a) * fraction (spread t)

def row (a b : ℚ) (n e : ℕ) : Set EReal :=
  {x | ∃ t, x = value a b t ∧ passes n [e] (fun i => t i = true)}

/-- I_{j+4} left endpoint. -/
def left (j : ℕ) : ℚ := 9/8 - 2⁻¹ ^ (j+4)

/-- I_{j+4} right endpoint. -/
def right (j : ℕ) : ℚ := left j + 2⁻¹ ^ (j+4+2)

end Digits

/-- Fixed sharp target at rank n+1. -/
def sharp : Kind → ℕ → Set EReal
  | .expl, 0 => Iio 4
  | .super, 0 => Ioo 1 ((9/8 : ℝ) : EReal)
  | .expl, n+1 => ⋃ e, Digits.row 4 5 n e
  | .super, n+1 => ⋃ j, ⋃ e, Digits.row (Digits.left j) (Digits.right j) n e

/-- Rational or dyadic rational target in an open range U (use
`univ` for no range restriction). Also require >1 in the super row. -/
def rationals (k : Kind) (dyadic : Bool) (U : Set ℝ) : Set EReal :=
  {u | ∃ q : ℚ,
    (dyadic = true → ∃ (z : ℤ) (j : ℕ), q = (z : ℚ) / 2 ^ j) ∧
    (k = .super → 1 < q) ∧ (q : ℝ) ∈ U ∧ u = (q : ℝ)}

/-- Uniform one-sided computability, by effective class. For fixed rank
n+1 and other parameters, on any effective list of targets there
is a single computation (of lower or upper cuts) in the given
high oracle, with the target description (list index) as input.
In particular one may take a universal list (see `universal`;
for Π take complements). -/
def Uniform (R : Oracle) (n : ℕ) (high : Oracle) (p : Set EReal → ℝ) : Prop :=
  ∀ E : ℕ → Set EReal,
    (EffS R n (fun z : EReal × ℕ => z.1 ∈ E z.2) →
      Comp high (fun i => lower (p (E i)))) ∧
    (EffP R n (fun z : EReal × ℕ => z.1 ∈ E z.2) →
      Comp high (fun i => upper (p (E i))))

end Probabilities

/-- "Sharp bounds at every finite Borel rank". -/
structure HigherProbabilities : Prop where
  universal (R : Oracle) (n : ℕ) :
    ∃ E : ℕ → Set EReal, EffS R n (fun z : EReal × ℕ => z.1 ∈ E z.2) ∧
      ∀ S : Set EReal, EffS R n (· ∈ S) → ∃ i, E i = S
  sharp_class (k : Kind) (n : ℕ) : EffS 0 n (· ∈ sharp k n)
  sharp_ranges (n : ℕ) :
    sharp .expl (n+1) ⊆ Icc 4 5 ∧ sharp .super (n+1) ⊆ Ioo 1 ((9/8 : ℝ) : EReal)
  rational_class (R : Oracle) (k : Kind) (dyadic : Bool) (U : Set ℝ) :
    Comp R U → EffS R 1 (· ∈ rationals k dyadic U)
  results {N d : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)}
    (h : VariableExperiment m l μ) {A : Set (Phase (Fin N) d)} (hA : Region m A)
    {k : Kind} (hN : k.Available N) (past pin : Bool) :
    let R := massOracle m
    let D := domain m k A past pin
    Testable m A D ∧
    ∀ a ∈ denominators μ A D,
      let p (E : Set EReal) := μ.real (test m D E) / a
      0 < a ∧
      (∀ n : ℕ, (n = 0 → pin = true → k = .expl) →
        let high := iterJump R (k.kappa + 1 + n)
        Uniform R n high p ∧
        IsOmega high (p (sharp k n))) ∧
      (∀ (dyadic : Bool) (U : Set ℝ),
        (U = univ ∨ (Comp R U ∧ (U ∩ k.interior N d).Nonempty ∧ (pin = true → k = .expl))) →
        IsOmega (iterJump R (k.kappa + 2)) (p (rationals k dyadic U)))

/-! ## Theorems in the introduction -/

/-- The list of events in “Random probabilities”, five-body case
(also works above five). Extension by fixed tests of the single lower
power starts at index 2. -/
def fiveEvent (m : Mass (Fin N)) : ℕ → Set (Phase (Fin N) d)
  | 0 => convergence m .super univ
  | 1 => powerEvent .super m (fun u _ => u ∈ rationals .super false univ)
  | n + 2 => powerEvent .super m (fun u _ => u ∈ sharp .super (n + 2))

/-- The list of events in “Random probabilities”, six bodies or more.
Indices 0–4 give the five events in the table, and from 5 we use fixed
tests of the single lower power. -/
def sixEvent (m : Mass (Fin N)) : ℕ → Set (Phase (Fin N) d)
  | 0 => {z | 1 < (m.vf d).life .future z}
  | 1 => lifetime m .expl
  | 2 => convergence m .expl univ
  | 3 => powerEvent .expl m (fun u v => u = 4 ∧ v = ⊤)
  | 4 => powerEvent .expl m (fun u v => u ∈ rationals .expl false (Ioo 4 5) ∧ v = ⊤)
  | n + 5 => powerEvent .expl m (fun u _ => u ∈ sharp .expl (n + 2))

/-- “Random probabilities”. All coordinates lie in the unit interval; joint randomness
is tested with Lebesgue measure, at any finite list of **distinct** indices. In particular
the vector of the table is jointly random (`r : Fin 5 → ℕ` the inclusion). -/
structure RandomProbabilities : Prop where
  borel (k : Kind) (n : ℕ) : MeasurableSet (sharp k n)
  five {N d : ℕ} {m : Mass (Fin N)} {lev : Level d} {μ : Measure (Phase (Fin N) d)}
    (h : VariableExperiment m lev μ) (hN : 5 ≤ N) :
    (∀ i, MeasurableSet (fiveEvent (d := d) m i) ∧
      let p := μ.real (fiveEvent m i)
      p ∈ Ioo 0 1 ∧ IsOmega (iterJump (massOracle m) (i + 2))
        (if i = 0 then 1 - p else p)) ∧
    (∀ {n : ℕ} (r : Fin n → ℕ), Function.Injective r →
      MLRandom (massOracle m) volume (fun j => μ.real (fiveEvent m (r j))))
  six {N d : ℕ} {m : Mass (Fin N)} {lev : Level d} {μ : Measure (Phase (Fin N) d)}
    (h : VariableExperiment m lev μ) (hN : 6 ≤ N) :
    (∀ i, MeasurableSet (sixEvent (d := d) m i) ∧
      let p := μ.real (sixEvent m i)
      p ∈ Ioo 0 1 ∧ IsOmega (iterJump (massOracle m) i)
        (if i = 2 ∨ i = 3 then 1 - p else p)) ∧
    (∀ {n : ℕ} (r : Fin n → ℕ), Function.Injective r →
      MLRandom (massOracle m) volume (fun j => μ.real (sixEvent m (r j))))

/-- “Atoms of the powers”. -/
def AtomsOfPowers : Prop :=
  ∀ {N d : ℕ} {m : Mass (Fin N)} {lev : Level d} {μ : Measure (Phase (Fin N) d)},
  VariableExperiment m lev μ → ∀ (k : Kind) (b : ℝ), b ∈ k.interior N d →
    let A := powerEvent (d := d) k m (fun u _ => u = b)
    let B := powerEvent (d := d) k m (fun u v => u = b ∧ v = b)
    let p := μ.real A
    let q := μ.real B
    let R := massOracle m
    (MeasurableSet A ∧
      (0 < p ↔ LeftCE (iterJump R k.kappa) b) ∧
      (0 < p → IsOmega (iterJump R (k.kappa + 1)) (1 - p))) ∧
    (MeasurableSet B ∧
      (0 < q ↔ Comp (jump R) b) ∧
      (0 < q → IsOmega (iterJump R 2) (1 - q)))

end OAI.MathematicalPhysics.NewtonianGravity.Four

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Streams

open Set MeasureTheory

variable {N d : ℕ}

/-- Realization properties for a given experiment. -/
structure RealizeAt (m : Mass (Fin N)) (μ : Measure (Phase (Fin N) d))
    (B : Set (Phase (Fin N) d)) : Prop where
  /-- Realize finite lower and upper powers together. -/
  streams {k : Kind} {a b : ℝ} {f g : ℝ → ℝ}
    (hi : Icc a b ⊆ k.interior N d)
    (h : ∀ x, a ≤ f x ∧ f x ≤ g x ∧ g x ≤ b)
    (hf : Comp (jump (massOracle m)) (fun x => lower (f x)))
    (hg : Comp (jump (massOracle m)) (fun x => upper (g x))) :
    ∃ c : ℝ, 0 < c ∧ ∀ r s : ℝ, Ioo r s ⊆ Ioo 0 1 →
      c * (s-r) ≤ μ.real {z | z ∈ B ∧ ∃ x ∈ Ioo r s, k.Has m .future z ∧
        m.lowerPower .future z = f x ∧ m.upperPower .future z = g x}

  /-- Realize a lower explosive power with infinite upper power;
  here the lower-power cut is allowed an additional jump. -/
  withdraw {a b : ℝ} {f : ℝ → ℝ}
    (hi : Icc a b ⊆ Kind.expl.interior N d)
    (h : ∀ x, f x ∈ Icc a b)
    (hf : Comp (jump (jump (massOracle m))) (fun x => lower (f x))) :
    ∃ c : ℝ, 0 < c ∧ ∀ r s : ℝ, Ioo r s ⊆ Ioo 0 1 →
      c * (s-r) ≤ μ.real {z | z ∈ B ∧ ∃ x ∈ Ioo r s, m.Explosive .future z ∧
        m.lowerPower .future z = f x ∧ m.upperPower .future z = ⊤}

  /-- Realize explosions with long lifetimes. Delay proportional
  to the number of initial tests passed by the parameter. -/
  delay (hN : 6 ≤ N) {A : ℝ → ℕ → Prop} (h : Comp (massOracle m) A) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (r s : ℝ), Ioo r s ⊆ Ioo 0 1 →
      (∀ x ∈ Ioo r s, (∃ e, ¬A x e) ∧ ∀ e ≤ n, A x e) →
      c * (s-r) ≤ μ.real {z | z ∈ B ∧ m.Explosive .future z ∧
        c * n ≤ ((m.vf d).life .future z).toReal}

def RealizeSpec : Prop :=
  ∀ {N d : ℕ} {m : Mass (Fin N)} {lev : Level d} {μ : Measure (Phase (Fin N) d)},
    VariableExperiment m lev μ → 5 ≤ N →
    ∀ {n} (r : Readings N d n) (w : ℕ),
      RealizeAt m μ (r.agree m w ∩ {z | (m.vf d).life .past z = ⊤})

end OAI.MathematicalPhysics.NewtonianGravity.Four.Streams
