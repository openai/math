module

public import OAI.NumberTheory.Langlands.FRepMatrix
public import OAI.NumberTheory.Langlands.FRep.Labels
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.RingModel

/-!
# Filtered comparison and Hodge–Tate frames: statements
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open Module Topology

/-- Reduction of de Rham periods modulo Fil: the invariant classes lift. -/
class PeriodFilLift [PeriodRings] : Prop where
  lift {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E]
      {i : G →* Gp p} (hi : IsOpen (Set.range i))
      {X : FRep E G} (hx : X.DRAdmissible i)
      {n : ℤ} {x : PT ℚ_[p] E X (BdR p)}
      (h : ∀ g, X.diag (BdR.rep i) g x - x ∈ PT.fil p E X n) :
    ∃ y ∈ X.DdR i, x - y ∈ PT.fil p E X n

/-- Existence of a Hodge–Tate basis at a label embedding.
The equation is asserted locally, to avoid having to descend
the representation to a finite coefficient field first. -/
class HTComparison [PeriodRings] : Prop where
  matrix {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
      {i : G →* Gp p} (hi : IsOpen (Set.range i)) (hc : Continuous i)
      {X : FRep (QpBar p) G} (hx : X.DRAdmissible i)
      (τ : fixedBase i →ₐ[ℚ_[p]] QpBar p) (σ : Gp p)
      (hσ : ∀ x, σ (τ x) = x)
      {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι (QpBar p) X) :
    ∃ w : ι → ℤ, Finset.univ.val.map w = X.htLabels i τ ∧
      ∃ M : Matrix ι ι (Cp p), IsUnit M ∧
        ∀ᶠ g in 𝓝 1,
          (X.toMatrix b g).map (algebraMap (QpBar p) (Cp p) ∘ σ) * (i g • M) =
            M * Matrix.diagonal fun j =>
              algebraMap ℚ_[p] (Cp p) (cycloQ _ p (i g) ^ w j)

/-- For a de Rham representation with all labels zero,
inertia acts through a finite quotient. -/
class PeriodFiniteInertia [PeriodRings] : Prop where
  finite {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] {i : G →* Gp p}
      (hi : IsOpen (Set.range i)) (hc : Continuous i) (hj : Function.Injective i)
      {X : FRep (QpBar p) G} (hx : X.DRAdmissible i)
      (hz : ∀ τ, ∀ w ∈ X.htLabels i τ, w = 0) :
    (X.ρ '' {g | i g ∈ AbsGal.inertia ℚ_[p]}).Finite ∧
      ∀ᶠ g in 𝓝 1, i g ∈ AbsGal.inertia ℚ_[p] → X.ρ g = 1

end OAI.ArithmeticGeometry.Langlands
