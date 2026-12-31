module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Play
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Similar
public import OAI.NumberTheory.Langlands.LocalWDDefs

/-! # Interface of a Φ-value proposal -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false
open Module

variable {p : ℕ} [Fact p.Prime] [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open scoped TensorProduct

/-- Readings on a number field are tensorial and match arithmetic on simples. -/
structure Signal (l : ClosureHom F K) (φ : LocalWeil K)
    (t : ∀ X : FRep (QpBar p) (AbsGal F), End (QpBar p) X) : Prop where
  natural {X Y} (hx : Eligible X) (hy : Eligible Y) (f : X.Hom Y) (x : X) :
    t Y (f x) = f (t X x)
  tensor {X Y} (hx : Eligible X) (hy : Eligible Y) (x : X) (y : Y) :
    t (X.tensor Y) (x ⊗ₜ y) = t X x ⊗ₜ[QpBar p] t Y y
  one : t 1 = 1
  match_simple {X} (hx : Eligible X) (hs : X.Simple) (hz : (X.galRes l).localWD.N = 0) :
    Aligned (t X) ((X.galRes l).localWD.r.ρ φ)

/-- Readings on F extend as signals to every number field inside K. -/
def Extends (l : ClosureHom F K) (φ : LocalWeil K)
    (t : ∀ X : FRep (QpBar p) (AbsGal F), End (QpBar p) X) : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] (f : ClosureHom F E) (m : ClosureHom E K),
    m.comp f = l → ∃ s : ∀ X : FRep (QpBar p) (AbsGal E), End (QpBar p) X,
      Signal m φ s ∧ ∀ X, Eligible X → s (X.galRes f) = t X

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
