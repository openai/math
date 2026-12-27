module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.LiftChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.Notation


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law

open Abelian Conductor

variable (E : Points ℚ) (ℓ : Nat.Primes) (P : BiLine E E)

def IsContact {q : Nat.Primes} (χ : Character q ℓ.val)
    (c : E.rational → E.rational → ZMod ℓ.val) : Prop :=
  ∀ (H : Hub E χ.κ) C x y v, H.IsContact C P x y v ↔
    Relation E ℓ q x ∧ Relation E ℓ q y ∧ v = Hub.value (c x y)

/-- Kummer class represented by a point. -/
def Kummer {F : Type} [Field F] [NumberField F] {A : Points F}
    {C : Completions F} {n : ℕ} (x : A.rational) (u : Sel A C (A.ntors n)) : Prop :=
  ∃ y : A.geom, n • y = includePts A _ x ∧
    ∃ hz hm, u = Sel.cl _ (fun σ => A.act σ y - y) hz hm

structure Arithmetic : Prop where
  -- Selmer test, independent of completion conventions.
  selmer : ∀ q ∈ eligible E ℓ,
    let A := E.over (K q ℓ.val)
    ∀ C, Nat.card (Sel A C (A.ntors ℓ.val)) = ℓ.val ^ E.rank ↔ Minimal E ℓ q

  -- Equivalently the original points generate Selmer.
  original : ∀ q ∈ eligible E ℓ,
    let A := E.over (K q ℓ.val)
    ∀ C, Minimal E ℓ q ↔ ∀ u : Sel A C (A.ntors ℓ.val),
      ∃ x, Kummer (A := A) (includePts E _ x) u

  -- No point gains or ℓ-primary Sha over the degree-ℓ field.
  stability : ∀ q ∈ eligible E ℓ, Minimal E ℓ q →
    Function.Bijective (includePts E (K q ℓ.val)) ∧ ShaClean (E.over (K q ℓ.val)) ℓ

  -- Reduction and pairing test.
  oriented : ∀ q ∈ eligible E ℓ, ∃! χ : Character q ℓ.val, χ.Oriented

  contact : ∀ q ∈ eligible E ℓ, ∀ χ : Character q ℓ.val,
    ∃! b : Form E ℓ (Relation E ℓ q), IsContact E ℓ P χ b.value

  contact_test : ∀ q ∈ eligible E ℓ, ∀ (χ : Character q ℓ.val)
    (b : Form E ℓ (Relation E ℓ q)), IsContact E ℓ P χ b.value →
    (Minimal E ℓ q ↔ Spanning E ℓ q ∧ b.Nonsingular)

  -- Bounded lifts. Existence of charts (when m kills components)
  -- is in LiftWorkshop. The pass criterion holds more generally
  -- (only m ≡ 1 mod ℓ needed here).
  basis : ∃ y : Fin E.rank → E.rational, BasisModTorsion y
  multiplier : ∃ m : ℤ, Even m ∧ E.KillsComponents m ∧ (m : ZMod ℓ.val) = 1
  pass : ∀ {r} (y : Fin r → E.rational), BasisModTorsion y →
    ∀ m : ℤ, (m : ZMod ℓ.val) = 1 → ∀ C : LiftChart E r, C.Covers P y m →
    ∀ q ∈ eligible E ℓ, C.Good q → (C.Pass q ℓ.val ↔ Minimal E ℓ q)

  -- Density (relative natural) of those passing.
  density : HasConditionalDensity (eligible E ℓ) {q | Minimal E ℓ q}
    (proportion ℓ.val E.dim E.rank)
  elliptic_eq : E.dim = 1 → proportion ℓ.val E.dim E.rank = elliptic ℓ.val E.rank
  asymptotic : |1 - proportion ℓ.val E.dim E.rank - (ℓ.val : ℝ)⁻¹| ≤ 10 / (ℓ.val : ℝ)^3

  -- Finer density fixing linear Frobenius.
  fixed : ∀ σ, ∀ q ∈ linear E ℓ σ,
    Nat.card (E.pts ℚ_[q] ⧸ (ℓ.val • (AddMonoidHom.id (E.pts ℚ_[q]))).range) =
      fixedCount E ℓ σ
  conditional_density : ∀ σ, FixesMu ℓ σ →
    ∃ d, fixedCount E ℓ σ = ℓ.val ^ d ∧
    HasConditionalDensity (linear E ℓ σ) {q | Minimal E ℓ q}
      (conditional ℓ.val E.rank d)

  -- Uniform law of the contact form within a class fixing the relations.
  -- Orient contact by the least positive ℓ-th power nonresidue.
  uniform : ∀ σ, FixesMu ℓ σ →
    (∀ q ∈ parts E ℓ σ, Relation E ℓ q = Rel E ℓ σ) ∧
    0 < Nat.card (Form E ℓ (Rel E ℓ σ)) ∧
    ∀ b : Form E ℓ (Rel E ℓ σ), HasConditionalDensity (parts E ℓ σ)
      {q | ∀ χ : Character q ℓ.val, χ.Oriented → IsContact E ℓ P χ b.value}
      (1 / (Nat.card (Form E ℓ (Rel E ℓ σ)) : ℝ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law
