module

public import OAI.ArithmeticGeometry.Langlands.Pack.Arithmetic

/-!
# Spill test and arithmetic theorem interface for Paper 7

The proposed ASC route for Paper 7. This shares arithmetic with Paper 8
(using the power-transfer variant of Paper 9), but uses a different
packing interface. **Under negotiation.**
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Analysis.Langlands NumberTheory.Langlands

open Filter Real

/-- Instructions for a denominator spill test. `J` stations, each with
a digit group of `digits` digits in base `radix` (these parameters may be
station-dependent). The low word contains all stations' digits. -/
structure Spill (K : Type) where
  J : ℕ
  prime : Fin J → Nat.Primes
  digits : Fin J → ℕ
  radix : Fin J → ℕ
  shift : ((i : Fin J) → Fin (digits i) → Fin (radix i)) → K
  sensor : (i : Fin J) → Fin (digits i) → K
  depth : ℝ

variable {K : Type}
namespace Spill

abbrev Group (a : Spill K) (i : Fin a.J) := Fin (a.digits i) → Fin (a.radix i)
abbrev Word (a : Spill K) := (i : Fin a.J) → a.Group i

def g (a : Spill K) (i : Fin a.J) := log (a.radix i)
def size (a : Spill K) (i : Fin a.J) : ℝ := a.digits i * a.g i
def total (a : Spill K) := ∑ i, a.size i
def tol (a : Spill K) (T : ℝ) (i : Fin a.J) := exp (-(T^2 + 2*a.g i))

variable [NormedField K]

/-- Station-i sensor action due to shift from the low-word data, when
the cross prime is p. -/
def act (a : Spill K) (base : PhaseBase K) (s : Seq K) (w : a.Word) (p : Nat.Primes)
    (i : Fin a.J) (j : Fin (a.digits i)) :=
  base (a.sensor i j * (s p 1 * a.shift w))

/-- Many sensors can read their stations, while each sensor's reading is
usually unchanged by the low word. Group weights within a factor two. -/
structure Valid (a : Spill K) (base : PhaseBase K) (s : Seq K) (T ε : ℝ) : Prop where
  many : exp (ε*T) ≤ a.J
  not_many : (a.J : ℝ) ≤ exp (2*T)
  distinct : Function.Injective a.prime
  banded : ∀ i, a.prime i ∈ band T (T+1/100)
  digits : ∀ i, 0 < a.digits i
  radix : ∀ i, 1 < a.radix i
  long : ∀ i, ε*T ≤ a.g i
  grid : ∀ i, (a.digits i : ℝ) ≤ a.g i
  comparable : ∀ i k, a.size i ≤ 2 * a.size k
  depth : 4 * a.total ≤ a.depth
  shift : ∀ w, ‖a.shift w‖ ≤ 1
  sensors : ∀ i j, ‖a.sensor i j‖ ≤ exp (a.depth / 2)
  reads : ∀ w i j, dist (a.act base s w (a.prime i) i j) (cell (w i j)) ≤ a.tol T i
  usually : ∀ i, ∃ bad : Finset Nat.Primes, mass bad ≤ (a.J : ℝ)^(-0.9:ℝ) ∧
    ∀ p ∈ band (T-1) (T+1), p ∉ bad →
      ∀ w j, dist (a.act base s w p i j) 0 ≤ a.tol T i

end Spill

variable [NormedField K]

/-- No denominator spill with depth/word-size at most T^o(1). -/
def NoSpill (base : PhaseBase K) (s : Seq K) : Prop :=
  ∀ (I : Type) (U : UFrame I) (T : I → ℝ) (a : I → Spill K),
    Huge (U.cls T) →
    Subpower (U.cls T) (U.cls (fun i ↦ (a i).depth / (a i).total)) →
    ∀ ε : ℝ, 0 < ε → ¬ ∀ᶠ i in U.f, (a i).Valid base s (T i) ε

/-- No deep sweep restricted to bounded depth/size. Additional to
`NoShallow`. -/
def NoTight (base : PhaseBase K) (s : Seq K) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ N : ℕ, 2 ≤ N ∧
    ∀ (I : Type) (U : UFrame I) (T : I → ℝ) (a : I → Pad K),
      Deep U T a →
      (∀ᶠ i in U.f, (a i).depth ≤ r * (a i).size) →
      ¬ Sweep False U T base s N a

variable [CharZero K]


/-- Arithmetic output for first traces in Paper 7. -/
def FieldTrace (s : Seq K) : Prop :=
  (∃ (E : IntermediateField ℚ K) (C : ℝ) (m : ℕ), FiniteDimensional ℚ E ∧
    0 < C ∧ ∀ p, ∃ x : E, (x : K) = s p 1 ∧
      let H := exp (C * (1 + PNT.primes.L p)^m)
      (∀ σ : E →ₐ[ℚ] ℂ, ‖σ x‖ ≤ H) ∧
      ∃ d : ℕ, 0 < d ∧ d ≤ H ∧ IsIntegral ℤ (d * s p 1)) ∧
  (∃ (d : ℕ) (ε : ℝ), 0 < d ∧ 0 < ε ∧
    ∀ᶠ T in atTop, ∃ exc : Finset Nat.Primes, mass exc ≤ exp (-ε*T) ∧
      ∀ p ∈ band T (T+1), p ∉ exc → IsIntegral ℤ (d * s p 1))

/-- Arithmetic implication for Paper 7 via ASC route. -/
def SpillTheorem (K : Type) [NormedField K] [CharZero K] (base : PhaseBase K) : Prop :=
  ∀ s : Seq K, PowerSum s →
    ∀ d : ℤ, Transfer (twisted d s) →
      NoSpill base s → NoTight base s → NoShallow base s → FieldTrace s

end OAI.ArithmeticGeometry.Langlands.Pack
