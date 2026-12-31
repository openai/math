module

public import Mathlib.Analysis.Complex.Circle

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Gallery
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Corresponds
public import OAI.NumberTheory.Langlands.MotionRational
public import OAI.NumberTheory.Langlands.FRep.Weights

/-! # Comparison: group and representation clauses -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]

open scoped RoomTopology
open Window GlobalLanglandsGroup TopologicalSpace

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}

/-- Restoration to weighted group with weight circle. -/
def Restored (D : Wall ι G) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : GalCompact H)
    (M : Wall ι H) (i : G →ₜ* H) (z : Circle →ₜ* H),
    M.toDisplay.Framed .weighted ∧ (∀ s g, M.act s (i g) = D.act s g) ∧
    Function.Injective i ∧
    (∀ h, h ∈ i.range ↔ ∀ s, Cyclo s → M.act s h = 1) ∧
    (∀ c h, Commute (z c) h) ∧
    (∀ h, ∃ c g, h = z c * i g) ∧
    (∀ c s, Cyclo s → (M.act s (z c)).val = ((c : ℂ) ^ 2) • 1) ∧
    (∀ c (X : FRep (QpBar p) (AbsGal ℚ)), X.Geometric → X.Semisimple →
      ∀ w, X.HasWeight ι w → (M.label.atQ X).ρ (z c) = ((c : ℂ) ^ (-w)) • 1)

variable [HasLoc K]

def CurveKernel (ι : QpBar p ≃+* ℂ) (c : Cover K G) : Prop :=
  ∀ k, c.π k = 1 ↔ ∀ X : FRep (QpBar p) (AbsGal ℚ),
    X.Geometric → X.Simple →
      (curveType K ι (.id ℚ) X).ρ ((KF.rational K (.id ℚ)).symm k) = 1

variable (K ι) in
def CompactComparison : Prop :=
  Nonempty (Folio ι .bare) ∧
  ∀ P : Folio ι .bare,
    ∃ (M : Type) (_ : Group M) (_ : TopologicalSpace M) (_ : GalCompact M)
      (D : Wall ι M),
      D.toDisplay.Models P ∧ Restored D ∧ ComponentArtin M ∧
        SecondCountableTopology M ∧ Full D.label ∧
        ∃ c : Cover K M, Corresponds ι D.label c ∧ CurveKernel ι c
