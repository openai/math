module

public import OAI.NumberTheory.Langlands.BlochKato.Order
public import OAI.NumberTheory.Langlands.FRep.Invariants

/-!
# Headline scalar statements

For clarity these include side conditions on totalization, unlike some
internal numerical interfaces. As in Order, parametrized on period-ring
and local WD construction: results wanted for the canonical ones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Module

variable [LocalWDData]

section
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F)) (ι : QpBar p ≃+* ℂ)
  (T : Finset (FinPlace F))

/-- The finite Euler polynomial at v, evaluated at qᵥ⁻ˢ, as a product
over the eigenvalues (on inertia invariants of the monodromy kernel,
geometric Frobenius). -/
def denominator (v : FinPlace F) (s : ℂ) : ℂ :=
  ((X.wd v).eulerRoots.map fun a => 1 - (v.q : ℂ) ^ (-s) * ι a).prod

/-- Right-half-plane nonzero Euler product of the stated meromorphic function. -/
def RightProduct : Prop :=
  ∃ A : ℝ, ∀ s : ℂ, A < s.re →
    (∀ v ∉ T, denominator X ι v s ≠ 0) ∧
    HasProd (fun v : {v // v ∉ T} => (denominator X ι v.val s)⁻¹) (X.L ι T s) ∧
    X.L ι T s ≠ 0

end

variable [PeriodRings]

/-- Foundations of the order formula. -/
def ScalarBasics : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)), X.Geometric →
    (∀ c : X.Z1, X.mkH1 c ∈ X.geomExt ↔ c.extension.Geometric) ∧
    ∀ (T : Finset (FinPlace F)), FiniteDimensional (QpBar p) (X.selmer T) ∧
      (∀ c : X.Z1, X.mkH1 c ∈ X.selmer T ↔
        c.extension.Geometric ∧ ∀ v ∉ T, X.locH1 v (X.mkH1 c) ∈ (X.loc v).localCondition p .f) ∧
      ∀ ι, RightProduct X ι T

/-- Central order formula (bk:central). -/
def CentralOrder : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (ι : QpBar p ≃+* ℂ) (V : FRep (QpBar p) (AbsGal F)),
    V.Geometric → V.HasWeight ι (-1) →
      RightProduct V ι ∅ ∧
      FiniteDimensional (QpBar p) (V.selmer ∅) ∧
      V.selmer ∅ = V.geomExt ∧ (∀ c : V.Z1, V.mkH1 c ∈ V.geomExt ↔ c.extension.Geometric) ∧
      (V.L ι ∅).ord 0 = (finrank (QpBar p) (V.selmer ∅) : ℤ)

/-- Order formula (bk:mixed). -/
def MixedOrder : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F)),
    X.Geometric → ∀ (T : Finset (FinPlace F)),
      RightProduct X.dagger ι T ∧
      FiniteDimensional (QpBar p) (X.selmer T) ∧
      (X.dagger.L ι T).ord 0 = (finrank (QpBar p) (X.selmer T) : ℤ) -
        finrank (QpBar p) X.ρ.invariants

end OAI.NumberTheory.Langlands.BlochKato
