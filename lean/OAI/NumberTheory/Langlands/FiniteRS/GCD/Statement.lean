module
public import OAI.NumberTheory.Langlands.BinaryDiagramInvolution
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Laurent
public import OAI.NumberTheory.Langlands.FiniteRS.Classic
public import OAI.NumberTheory.Langlands.FiniteRS.PairDefs
public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.BZ.Heterogeneous

/-!
# GCD bridge statement

Finite place local integrals, both P6 editions, pu:integrals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- A standard module for x, normalized parabolic induction of
the blocks, with weakly decreasing exponents (upper convention). -/
def Standard {n} (π : SmRep (MGL n K)) (x : Irr K) : Prop :=
  ∃ l : List (Seg K), x.blocks = ↑l ∧ l.Pairwise (fun s t => t.exp ≤ s.exp) ∧
    HIso π (induce (l.map Seg.st))

variable [MeasurableSpace K] [BorelSpace K]

section Equal
variable {n : ℕ} (ψ : AddCharacter K) (μ : Measure (MGL n K))

/-- Equal-rank integral (meromorphic continuation). -/
def eqZ (W W' : MGL n K → ℂ) (Φ : (Fin n → K) → ℂ) : Mer :=
  cont rightHalf μ (RS.ieqFn W W' Φ)


/-- Equal ranks. -/
structure EqualRank (π τ : SmRep (MGL n K)) (x y : Irr K) : Prop where
  right {W W' Φ} : W ∈ Whittaker ψ π → W' ∈ Whittaker ψ⁻¹ τ → IsLocalSB Φ →
    ∀ᶠ s in rightHalf, Value μ (RS.ieqFn W W' Φ) (eqZ μ W W' Φ) s
  left {W W' Φ} : W ∈ Whittaker ψ π → W' ∈ Whittaker ψ⁻¹ τ → IsLocalSB Φ →
    ∀ᶠ s in leftHalf, Value μ
      (fun z => RS.ieqFn (RS.tilde W) (RS.tilde W') (ψ.fourierVec Φ) (1-z))
      ((signedGamma ψ x y).val * eqZ μ W W' Φ) s
  gcd : Generate (resCard K) {f |
    ∃ W ∈ Whittaker ψ π, ∃ W' ∈ Whittaker ψ⁻¹ τ,
    ∃ Φ, IsLocalSB Φ ∧ f = eqZ μ W W' Φ / (pairL x y).val}

end Equal
section Unequal
variable {m d : ℕ} (ψ : AddCharacter K) (μ : Measure (MGL m K))

def padRows (d : ℕ) {j : ℕ} (X : Matrix (Fin j) (Fin m) K) :
    Matrix (Fin d) (Fin m) K := Matrix.of fun i k =>
  if h : i.val < j then X ⟨i,h⟩ k else 0

def integrand (W : MGL (m+(d+1)) K → ℂ) (W' : MGL m K → ℂ)
    (j : ℕ) (s : ℂ) (p : MGL m K × Matrix (Fin j) (Fin m) K) : ℂ :=
  W (stage p.1 (padRows d p.2)) * W' p.1 * nu (s-(d+1)/2) p.1


/-- Unequal-rank integral (meromorphic continuation). -/
def jZ (W : MGL (m+(d+1)) K → ℂ) (W' : MGL m K → ℂ) (j : ℕ) : Mer :=
  cont rightHalf (backMeasure ψ μ j) (integrand W W' j)

def turned (W : MGL (m+(d+1)) K → ℂ) (g : MGL (m+(d+1)) K) : ℂ :=
  RS.tilde W (g * block₂ m _ rfl (1,long (d+1) K))

/-- Unequal ranks, equation j. -/
structure UnequalRank (π : SmRep (MGL (m+(d+1)) K)) (τ : SmRep (MGL m K))
    (x y : Irr K) (j : ℕ) : Prop where
  right {W W'} : W ∈ Whittaker ψ π → W' ∈ Whittaker ψ⁻¹ τ →
    ∀ᶠ s in rightHalf, Value (backMeasure ψ μ j) (integrand W W' j) (jZ ψ μ W W' j) s
  left {W W'} : W ∈ Whittaker ψ π → W' ∈ Whittaker ψ⁻¹ τ →
    ∀ᶠ s in leftHalf, Value (backMeasure ψ μ (d-j))
      (fun z => integrand (turned W) (RS.tilde W') (d-j) (1-z))
      ((signedGamma ψ x y).val * jZ ψ μ W W' j) s
  gcd : Generate (resCard K) {f |
    ∃ W ∈ Whittaker ψ π, ∃ W' ∈ Whittaker ψ⁻¹ τ,
    f = jZ ψ μ W W' j / (pairL x y).val}
end Unequal


variable (K)

/-- GCD and integral theorem. -/
structure Results : Prop where
  exists_standard (x : Irr K) : ∃ π : SmRep (MGL x.rank K), Standard π x
  quot {n} {π : SmRep (MGL n K)} {x : Irr K} (hx : Standard π x) (y : Irr K) :
    y.QuotOf π ↔ y = x
  central {n} {π : SmRep (MGL n K)} {x : Irr K} (hx : Standard π x) :
    HasCentral π x.central
  dual {n} {π : SmRep (MGL n K)} {x : Irr K} (hx : Standard π x) :
    Standard (π.pull diagramₜ) x.dual
  wh_dim {n} {π : SmRep (MGL n K)} {x : Irr K} (hx : Standard π x)
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) : Module.finrank ℂ (wh ψ π) = 1
  equal {n} (hn : 0 < n) {π τ : SmRep (MGL n K)} {x y : Irr K}
    (hx : Standard π x) (hy : Standard τ y)
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) {μ} (hμ : IsMeasure μ) :
    EqualRank ψ μ π τ x y
  unequal {m d} (hm : 0 < m) {π : SmRep (MGL (m+(d+1)) K)}
    {τ : SmRep (MGL m K)} {x y : Irr K}
    (hx : Standard π x) (hy : Standard τ y)
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) {μ} (hμ : IsMeasure μ)
    {j : ℕ} (hj : j ≤ d) : UnequalRank ψ μ π τ x y j

end OAI.NumberTheory.Langlands.FiniteRS.GCD
