module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Cover
public import OAI.NumberTheory.Langlands.BlochKato.TP.Chime
public import OAI.NumberTheory.Langlands.ED.Width

/-!
# Concrete Board template for Y

Same operations as in `Target`, with Gaussian-rational markers, weight
and mixed height from a chime, and kernels computed by the seam
rectangle tests. This fixes the precise interpretation both when working
in all pulses and when exporting to a more constrained ambient space.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {T d : Type} [Fintype d]

def Thin (e : Profile K) : Prop :=
  ∃ L : ℝ, L < 1/50 ∧ ∃ b : ℝ, ∀ z, 0 < e z → z.1.toAdd ∈ Set.Icc b (b+L)

def Fair (R : Rates K) (e : Profile K) (τ : ℝ) : Prop :=
  R.Rated e τ ∧ Thin e

def grate (X₀ : (ℕ →₀ Pole K) → Submodule E.R X)
    (e : Profile K) (x y : ℕ) (D : ℕ →₀ Pole K) : Submodule E.R X :=
  X₀ D ⊓ ⨅ a, ⨅ b, ⨅ (_ : Reads e a b),
    (X₀ (D - Finsupp.single x a) ⊔ X₀ (D - Finsupp.single y b))

/-- Template; ignores costs in the second component (which will be zero
on all arguments that actually occur in `Board.Laws`). -/
def dais (χ : Chime K d) (R : Rates K) (b : ℕ → ℝ) (z m : ℕ)
    (X₀ : (ℕ →₀ Pole K) → Submodule E.R X) (sm : ℝ → Set T)
    (lo : (ℕ →₀ Pole K) → ℝ → Set X) : Board K (d → GaussRat) E T X where
  m := m
  uses i := i ≠ z ∧ b i = 1
  aux := berth
  wt p := χ.wt (GaussRat.toComplex ∘ p)
  pair p q := χ.pair (GaussRat.toComplex ∘ p) (GaussRat.toComplex ∘ q)
  fair := Fair R
  cover e v h k := Covered e (coin K v h) (coin K v k)
  W D := X₀ D.1
  ker e x y D := grate X₀ e x y D.1
  small r t := t ∈ sm r
  low D r x := x ∈ lo D.1 r

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
