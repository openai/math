module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Chime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Mixed

/-!
# Concrete mixed rate

Upper bound on mixed image length (before spectators). Required only
for seams narrow enough to permit an evaluation into renewal slots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED TimeGroup
variable {K d : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Fintype d]

def Narrow (f : Profile K) : Prop :=
  ∃ L : ℝ, L < 1/50 ∧ ∃ b, ∀ z, 0 < f z → z.1.toAdd ∈ Set.Icc b (b + L)

def Chime.weight (χ : Chime K d) (v : d → GaussRat) : ℝ :=
  χ.wt (GaussRat.toComplex ∘ v)

variable [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]

def Chime.charge (χ : Chime K d) (f : Profile K) (u v : d → ℂ) : ℝ :=
  ∫ z, f z * χ.pair u v z ∂kappa K

def Rates.area (R : Rates K) (f : Profile K) (x y : ℝ) : ℝ :=
  x * f.moment + y * f.mass + (R.energy f - f.mass * f.moment)

/-- The source widths are smaller than the target widths, by the
separate theta costs. The charge uses the indicated sign on the
second marker. -/
def Rates.mix (R : Rates K) (χ : Chime K d) :
    Catalog.MixedRate (Profile K) (d → GaussRat) :=
  fun f u v neg a b L =>
    let x := a - 4 * χ.weight u
    let y := b - 4 * χ.weight v
    Narrow f ∧ (∃ τ, R.Rated f τ ∧ τ < x ∧ τ < y) ∧
    L = R.area f x y + 2 * χ.charge f (GaussRat.toComplex ∘ u)
      (GaussRat.toComplex ∘ (if neg then -v else v))

end OAI.NumberTheory.Langlands.BlochKato.TP
