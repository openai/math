module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Qexp

/-!
Definitions for the cusp. Monodromy M, after e turns `UnipTurn M e`;
`twist M z` interpolates powers with this step (independent of e).
Each cusp produces `limitFil w M F` by holomorphic extension in untwisted
frames. Definitions independent of proofs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

export BSD.Ad.Door (high)

/-- Wide sector. -/
def sector (a : ℝ) : Filter ℂ :=
  high ⊓ 𝓟 {z : ℂ | |z.re| ≤ a * z.im}

/-- Vector-valued polynomial on ℂ. -/
def IsPoly {V : Type*} [AddCommGroup V] [Module ℂ V] (f : ℂ → V) : Prop :=
  ∃ (n : ℕ) (c : ℕ → V), ∀ z, f z = ∑ i ∈ Finset.range n, z ^ i • c i

/-- The e-th power is unipotent. -/
def UnipTurn (M : Matrix ι ι ℂ) (e : ℕ) : Prop :=
  0 < e ∧ IsNilpotent (M ^ e - 1)

def Quasi (M : Matrix ι ι ℂ) : Prop := ∃ e, UnipTurn M e

/-- Canonical polynomial interpolating powers along the unipotent turns
of quasi-unipotent monodromy. -/
def twist (M : Matrix ι ι ℂ) : ℂ → Matrix ι ι ℂ :=
  Classical.epsilon fun T =>
    IsPoly T ∧ ∀ (e : ℕ), UnipTurn M e → ∀ n : ℕ, T (e * n) = M ^ (e * n)

/-- Punctured polarized family with integral monodromy, in upper half-plane
coordinates near infinity only. -/
structure Cusp (w : ι → ℤ) (B M : Matrix ι ι ℂ) (F : ℂ → Fil ι) : Prop where
  integral : ∃ m : Matrix ι ι ℤ, extendMat ℂ m = M
  invariant : Mᴴ * B * M = B
  equivariant : ∀ᶠ z in high, F (z + 1) = pushFil M (F z)
  regular : ∀ᶠ z in high, GoodAt w B F z

/-- Criterion for being the limiting filtration.
Only topology at infinity after untwisting is needed. -/
def IsLimitFil (w : ι → ℤ) (M : Matrix ι ι ℂ) (F : ℂ → Fil ι) (G : Fil ι) : Prop :=
  ∃ (g : ℂ → Matrix ι ι ℂ) (g₀ : Matrix ι ι ℂ), Frames w G g₀ ∧
    Tendsto g high (𝓝 g₀) ∧
    ∀ᶠ z in high, Frames w (F z) (twist M z * g z)

/-- Limiting filtration. -/
def limitFil (w : ι → ℤ) (M : Matrix ι ι ℂ) (F : ℂ → Fil ι) : Fil ι :=
  Classical.epsilon (IsLimitFil w M F)

/-- Arc of frames in an e-fold root of the cusp coordinate. -/
structure ArcFrames (w : ι → ℤ) (M : Matrix ι ι ℂ) (F : ℂ → Fil ι)
    (e : ℕ) (g : ℂ → Matrix ι ι ℂ) : Prop where
  limit : Frames w (limitFil w M F) (g 0)
  analytic : AnalyticAt ℂ g 0
  event : ∀ᶠ z in high,
    Frames w (F z) (twist M z * g (Function.Periodic.qParam e z))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
