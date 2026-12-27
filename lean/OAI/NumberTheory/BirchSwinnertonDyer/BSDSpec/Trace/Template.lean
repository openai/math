module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open Abelian NumberField

/-- Left translation span. -/
def translates {Γ : Type} [Group Γ] (c : Γ → ℂ) : Submodule ℂ (Γ → ℂ) :=
  Submodule.span ℂ (Set.range (fun g h => c (g * h)))

/-- A central coefficient `c` on a group Γ, with finite translation
rank and ℓ-adic continuity. `χ` stands for the cyclotomic character:
we exclude its nonnegative powers from the translation span. Also fix
a number field E, embeddings `ι ιℓ` and nonnegative growth parameters
`α` (one per infinite place), to be used in a `Run`.

Only used when Γ is a compact Hausdorff topological group. -/
structure Template (ℓ : Nat.Primes) (Γ E : Type)
    [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] where
  c : Γ → ℂ
  χ : Γ → ℂ
  ι : E →+* ℂ
  ιℓ : E →+* ℂ
  α : InfinitePlace E → ℝ
  bound : ℝ
  central (g h) : c (g * h) = c (h * g)
  weak : Weak ℓ c
  rank_finite : Module.Finite ℂ (translates c)
  excludes (n : ℕ) : χ ^ n ∉ translates c
  nonneg (j) : 0 ≤ α j
  bound_nonneg : 0 ≤ bound

variable {ℓ : Nat.Primes} {Γ E : Type}
    [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E]

namespace Template

variable (T : Template ℓ Γ E)

def star : InfinitePlace E := InfinitePlace.mk T.ι

def weight : ℝ := T.α T.star

/-- Translation rank `r`. -/
def rank : ℕ := Module.finrank ℂ (translates T.c)

def A : ℝ := ∑ j : InfinitePlace E, j.mult * T.α j

def Z : ℝ := T.rank * T.A

end Template

/-- An arithmetic realization of the table: a surjective continuous
group map `π` pulling `χ` back to the cyclotomic character; outside a
finite omitted set containing ℓ, the pullback of `c` is invariant by
inertia on the left (suffices for unramifiedness here) with values on
arithmetic Frobenius in the integers of E via `ιℓ`, satisfying the growth
bounds. We set the values to zero at omitted primes. -/
structure Run (F : Frame ℚ) (T : Template ℓ Γ E) where
  bad : Finset F.V
  π : Galois ℚ →* Γ
  val : F.V → 𝓞 E
  onto : Function.Surjective π
  cont : Continuous π
  cyclo (g) : T.χ (π g) = cyclo ℚ ℓ g
  small : ∀ v ∉ bad, F.p v ≠ ℓ
  unram : ∀ v ∉ bad, ∀ i ∈ F.inertia v, ∀ g, T.c (π (i * g)) = T.c (π g)
  frob : ∀ v ∉ bad, T.ιℓ (val v : E) = T.c (π (F.frob v))
  growth (v) (j : InfinitePlace E) : j (val v : E) ≤ T.bound * (F.q v : ℝ) ^ T.α j
  zero : ∀ v ∈ bad, val v = 0

/-- The coefficients for use in sums: the Frobenius values, here seen via
the chosen embedding `ι`. -/
def Run.atPlace {F : Frame ℚ} {T : Template ℓ Γ E}
    (r : Run F T) (v : F.V) : ℂ :=
  T.ι (r.val v : E)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
