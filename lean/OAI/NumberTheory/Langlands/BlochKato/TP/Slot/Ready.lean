module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MixOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Numbers
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Triangle

/-!
# Concrete mixed rates are ready
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

open ED TimeGroup
open scoped NNReal
variable {K d : Type} [Fintype d] [Group K] [TopologicalSpace K]
variable [MeasurableSpace K] [BorelSpace K]

section
variable [IsTopologicalGroup K] [CompactSpace K]
variable (R : Rates K) (χ : Chime K d) (f : Profile K) (u v : d → GaussRat)

/-- Seam slot parameters, including charge for the summed marker.
`true`: difference instead of sum. -/
def Rate.mixed (τ : ℝ) : Rate where
  μ := f.mass
  ν := f.moment
  E := R.energy f
  τ := τ
  q neg := χ.charge f (GaussRat.toComplex ∘ u)
    (GaussRat.toComplex ∘ (if neg then -v else v))

variable {R f}

theorem reachable_mixed {τ : ℝ} (hf : Narrow f) (hr : R.Rated f τ) :
    Reachable (R.mix χ) χ.weight f u v (Rate.mixed R χ f u v τ) := by
  intro neg t
  obtain ⟨x,hx⟩ := exists_gt (max τ t)
  have hx' := (le_max_left τ t).trans_lt hx
  have ht := (le_max_right τ t).trans_lt hx
  refine ⟨x,x,ht,ht,_,?_,le_rfl⟩
  simp only [Rates.mix,add_sub_cancel_right]
  exact ⟨hf,⟨τ,hr,hx',hx'⟩,rfl⟩

end

variable [GalCompact K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {χ : Chime K d} {f : Profile K}

/-- Mixed readiness for slot lengths. -/
theorem ready_mixed (ht : R.catalog.Triangular) (hs : χ.Sound)
    {τ : ℝ} (hf : Narrow f) (hr : R.Rated f τ) (u v : d → GaussRat) :
    Ready R.catalog (R.mix χ) χ.weight f u v (Rate.mixed R χ f u v τ) where
  good := hr.gentle
  rate := hr.rate
  threshold := hr.nonneg
  both := by
    simp only [Rate.mixed, ite_true, Bool.false_eq_true, ite_false]
    rw [show GaussRat.toComplex ∘ (-v) = -(GaussRat.toComplex ∘ v)
      from funext fun i => map_neg _ _]
    exact hs.charge_parallelogram ..
  scaled a ha := by
    obtain ⟨-,mu,nu,e⟩ := ht.rate a ha hr.gentle hr.rate
    have eq : (Rate.mixed R χ f u v τ).scale a =
        Rate.mixed R χ (a • f) u v (a*τ) := by
      simp only [Rate.mixed,Rate.scale,mu,nu,e,Chime.charge_smul]
    rw [eq]
    exact reachable_mixed χ u v (hf.smul a) (hr.smul a)

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot
