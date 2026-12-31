module

public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.BlochKatoPositiveCharacter
public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Approximation

/-!
# Growth and resonance: results

Statements for pos:thm:growth and pos:thm:resonance.
All cases are semisimple.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

open Filter

local notation "G" => AbsGal ℚ

/-- Well-defined value on arithmetic Frobenius lifts almost everywhere.
Localization fixed (use for class functions). -/
def Independent {k : Type} (f : G → k) : Prop :=
  ∀ᶠ v : FinPlace ℚ in cofinite, ∀ x : AbsGal v.Comp,
    AbsGal.degree v.Comp x = Multiplicative.ofAdd 1 →
    f (v.loc.galMap x) = f v.aFrob

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

/-- Arithmetic weights of simple subquotients. -/
def weights (X : FRep (QpBar p) G) : Set ℝ :=
  {w | ∃ Y : FRep (QpBar p) G, Y.Simple ∧ Y.IsSubquotient X ∧ w = Y.arithWeight}

/-- Dictionary for geometric representations. -/
structure WeightsMatch (X : FRep (QpBar p) G) : Prop where
  geometric : ∀ Y : FRep (QpBar p) G, Y.IsSubquotient X → Y.Geometric
  integral : ∀ w ∈ weights X, ∃ n : ℤ, w = n
  frobenius : ∀ (ι : QpBar p ≃+* ℂ) (v : FinPlace ℚ), X.Good v →
    {r | ∃ z ∈ X.aFrobRoots v, r = ‖ι z‖} =
      {r | ∃ w ∈ weights X, r = (v.q : ℝ) ^ (w/2)}

/-- Canonical component g of f with weights in P. The subspace is
specified intrinsically by generated translates (`translateSpan u`
for u in the original space is just the generated subrepresentation). -/
structure Piece (P : Set ℝ) (f g : G → QpBar p) : Prop where
  expansion : ∃ (I : Type) (_ : Fintype I) (X : I → FRep (QpBar p) G) (c : I → QpBar p),
    (∀ i, (X i).Simple ∧ (X i).Geometric ∧ ↑(X i).arithWeight ∈ P) ∧
    ∀ x, g x = ∑ i, c i * (X i).char x
  invariant : ∀ x y, g (x * y * x⁻¹) = g y
  finite : FiniteTranslates g
  semisimple : (translateRep finite).Semisimple
  geometric : (translateRep finite).Geometric
  weights_subset : weights (translateRep finite) ⊆ P
  characterization : ∀ u, u ∈ translateSpan g ↔ u ∈ translateSpan f ∧
    ∃ h : FiniteTranslates u, weights (translateRep h) ⊆ P

structure IsSplit (f : G → QpBar p) (w : ℝ) (top lower : G → QpBar p) : Prop where
  top_part : Piece {w} f top
  lower_part : Piece (Set.Iio w) f lower
  eq : f = top + lower
  join : translateSpan f = translateSpan top ⊔ translateSpan lower
  disjoint : Disjoint (translateSpan top) (translateSpan lower)

/-- Growth for a geometric class function. For a nonzero such function
one may split at its largest weight. Thus the premise for the growth
gap (failure to split off a top semisimple summand) never applies. -/
structure Result (f : G → QpBar p) : Prop where
  finite : FiniteTranslates f
  value_field : ∃ K : IntermediateField ℚ_[p] (QpBar p),
    FiniteDimensional ℚ_[p] K ∧ ∀ x, f x ∈ K
  independent : Independent f
  geometric : (translateRep finite).Geometric
  semisimple : (translateRep finite).Semisimple
  member : ∀ u ∈ translateSpan f, ∃ h : FiniteTranslates u, (translateRep h).Geometric
  threshold : ∀ S δ γ a, 0 < δ → 0 < γ →
    (Admissible S δ γ (fun v => f v.aFrob) a ↔ 2*a ∈ upperBounds (weights (translateRep finite)))
  maximum : f ≠ 0 → ∃ W : ℤ, IsGreatest (weights (translateRep finite)) (W : ℝ)
  splitting : ∀ w ∈ upperBounds (weights (translateRep finite)),
    ∃! pair : (G → QpBar p) × (G → QpBar p), IsSplit f w pair.1 pair.2

variable (K : IntermediateField ℚ_[p] (QpBar p))

/-- Class function, spanned by coefficients of representations over K
that are geometric (at least after scalar extension). -/
def GeoClassOver (f : G → K) : Prop :=
  (∀ x y, f (x * y * x⁻¹) = f y) ∧
  f ∈ Submodule.span K (coefficients (fun X => (X.baseChange (QpBar p)).Geometric))

/-- Resonance, with unconditional splitting when the line occurs.
`splitting` exhibits embedding onto the line with equivariant retraction. -/
structure Resonance (f : G → K) : Prop where
  finite : FiniteTranslates f
  independent : Independent f
  semisimple : (translateRep finite).Semisimple
  splitting : ∀ w : ℤ, (cycloPowOver ℚ p K w : G → K) ∈ translateSpan f →
    ∃ (i : (FRep.line (cycloPowOver ℚ p K w)).Hom (translateRep finite))
      (r : (translateRep finite).Hom (FRep.line (cycloPowOver ℚ p K w))),
      (∀ a : K, (i a).val = a • (cycloPowOver ℚ p K w : G → K)) ∧ Function.LeftInverse r i
  excludes : ∀ S δ γ ρ, 0 < δ → 0 < γ →
    Nonempty (Approximation S δ γ ρ (fun v => (f v.aFrob : QpBar p))) →
    ∀ w : ℤ, ρ < w → (cycloPowOver ℚ p K w : G → K) ∉ translateSpan f

omit [PeriodRings] in
/-- Coefficient models for approximation. -/
theorem coefficients_dictionary (p : ℕ) [Fact p.Prime] :
    IsAlgClosure ℚ_[p] (QpBar p) ∧ Isometry (algebraMap ℚ_[p] (QpBar p)) ∧
    CompleteSpace (Cp p) ∧ Isometry (algebraMap (QpBar p) (Cp p)) ∧
    DenseRange (algebraMap (QpBar p) (Cp p)) :=
  ⟨inferInstance, isometry_algebraMap _ _, inferInstance, isometry_algebraMap _ _, Cp.denseRange p⟩

end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
