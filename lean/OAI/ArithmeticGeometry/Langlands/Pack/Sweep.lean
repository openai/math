module

public import OAI.ArithmeticGeometry.Langlands.Pack.Pad

/-! The geometric no-sweep inputs for arithmetic cutoff propagation. -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Analysis.Langlands NumberTheory.Langlands

open Filter
variable {K : Type} [NormedField K]

/-- Size requirement on a set of station primes. In single mode even a
single prime can suffice when layer count is subpower and interval is not
tiny. -/
def Reach (single : Prop) {I : Type} (U : UFrame I) (T w : I → ℝ)
    (a : I → Pad K) (station : I → Finset Nat.Primes) : Prop :=
  Subpower (U.cls T).exp (U.cls (fun i ↦ (mass (station i))⁻¹)) ∨
    single ∧ (∀ᶠ i in U.f, w i = 1/100) ∧
      Subpower (U.cls T) (U.cls (fun i ↦ ((a i).layers : ℝ)))

/-- Potential local propagation obstruction. Compare P:individual-layers and Paper 8 G13a-c.
Intervals: low slot j at `j*h + [0,w]` and high slot i at
`i*h + T + [0,2w]`. For matched indices the station primes are in
`[T,T+w]`; for other pairs, `band` below encloses all prime edges.
We allow `w` bounded above by 1 and below by an inverse polynomial. -/
def Sweep (single : Prop) {I : Type} (U : UFrame I) (T : I → ℝ) (base : PhaseBase K)
    (s : Seq K) (N : ℕ) (a : I → Pad K) : Prop :=
  ∃ (h w δ : I → ℝ) (station : I → Finset Nat.Primes),
    Moderate (U.cls T) (U.cls (fun i ↦ (w i)⁻¹)) ∧
    Reach single U T w a station ∧
    Infinitesimal (U.cls δ) ∧
    ∀ᶠ n in U.f,
      0 < w n ∧ w n ≤ 1/100 ∧
      6*w n = h n ∧ N*h n ≤ T n / 4 ∧
      station n ⊆ band (T n) (T n + w n) ∧ 0 < mass (station n) ∧
      ∀ k : Fin (a n).layers, ∃ t,
        (a n).permits t ∧
        (∀ p ∈ station n, (a n).reads base (s p 1) t k) ∧
        ∀ i j : Fin N, i ≠ j →
          let center := T n + i.val * h n - j.val * h n
          ∃ bad : Finset Nat.Primes, mass bad ≤ δ n * w n ∧
            ∀ p ∈ band (center - w n) (center + 2*w n), p ∉ bad →
              (a n).stops base (s p 1) t (if i < j then k.val else k.val+1)

/-- Geometry requirement: no shallow sweep. -/
def NoShallow (base : PhaseBase K) (s : Seq K) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ N : ℕ, 2 ≤ N ∧
    ∀ (I : Type) (U : UFrame I) (T : I → ℝ) (a : I → Pad K),
      Shallow U T a r → ¬ Sweep False U T base s N a

/-- Geometry requirement: no deep sweep admitting a far comparator. -/
def NoDeep (single : Prop) (base : PhaseBase K) (s : Seq K) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ N : ℕ, 2 ≤ N ∧
    ∀ (I : Type) (U : UFrame I) (T : I → ℝ) (a : I → Pad K),
      Deep U T a → Far U T a s r → ¬ Sweep single U T base s N a

end OAI.ArithmeticGeometry.Langlands.Pack
