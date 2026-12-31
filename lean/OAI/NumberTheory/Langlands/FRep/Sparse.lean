module

public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.SampleSet

/-!
# Sparse variants of the first-trace hypotheses

P7 constituents, ss:sampling. The comparison sample need not meet the reference
sample; only the latter requires a gap condition.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open _root_.Filter Asymptotics

variable {F : Type} [Field F] [NumberField F] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
  (Y : FRep (QpBar p') (AbsGal F)) (ι' : AlgClosure ℚ →+* QpBar p')
variable (E : IntermediateField ℚ (AlgClosure ℚ))

/-- Agreement on a comparison sample. -/
def SparseSameTrace : Prop :=
  ∃ S u, SampleSet S u ∧
    ∀ v ∈ S, ∃ t, X.aFrobTrace v = ι t ∧ Y.aFrobTrace v = ι' t

/-- Arithmetic bound on a reference sample, allowing subpower denominators. -/
structure SparseArithmeticBound (β : ℝ) : Prop where
  finite : FiniteDimensional ℚ E
  nonneg : 0 ≤ β
  bound : ∃ S u, SampleSet S u ∧ Monotone u ∧
    (fun j => u (j + 1)) =o[atTop] (fun j => u j ^ 2) ∧
    ∃ m : FinPlace F → ℕ,
      (fun v => Real.log (m v)) =o[cofinite ⊓ 𝓟 S] (fun v => Real.log v.q) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ S, 0 < m v ∧
        ∃ t ∈ E, X.aFrobTrace v = ι t ∧ IsIntegral ℤ (m v * t) ∧ AllNormLe t (C * (v.q : ℝ) ^ β)

end OAI.NumberTheory.Langlands.FRep
