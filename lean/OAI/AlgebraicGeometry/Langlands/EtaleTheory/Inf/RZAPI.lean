module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Derived
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Fiber
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Criterion on Riemann–Zariski stalks -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

open CategoryTheory

/-- A cohomologically constant presheaf complex. -/
def Rigid {X : Spc} (A : Coeff X) : Prop :=
  ∀ {Y} (u : Y ⟶ X), (A.ρ u).QI

variable {R : Type} [CommRing R]

/-- Affine classes eventually vanish in every valuative direction. -/
def ValKill (A : Coeff (spec R)) : Prop :=
  ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (D : Subalgebra R Ω) (_ : D.FG) (v : ValuationSubring Ω) (_ : ∀ x ∈ D, x ∈ v)
    (i : ℕ) (z : (A.val (sp (algebraMap R D))).H i),
    ∃ (E : Subalgebra R Ω) (h : D ≤ E), E.FG ∧ (∀ x ∈ E, x ∈ v) ∧
      (A.r (sp (algebraMap R D)) (sp (Subalgebra.inclusion h).toRingHom)).H i z = 0

/-- Criterion for proper-stalk quasi-isomorphism. -/
def RZAPI : Prop :=
  ∀ {R : Type} [CommRing R] {A B : Coeff (spec R)} (f : A.Hom B),
    Rigid A → ValKill f.fiber → ((B.unit zariski).comp f).Local properSite

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
