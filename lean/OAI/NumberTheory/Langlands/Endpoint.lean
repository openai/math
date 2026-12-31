module

public import OAI.NumberTheory.Langlands.TraceAPI
public import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
public import OAI.NumberTheory.Langlands.FRep.Schur

/-!
# Independence of the coefficient prime: manuscript formulation

This spells out the consequences of `TraceTheorem` as in thm:trace. Family statements
are phrased by quantifying over all members compatible with the reference. No uniform
intersection of their cofinite sets is required.

Schur operations use the image of a permutation-algebra operator (integral coefficients)
on a tensor power, so include in particular all the Young symmetrizers.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
  (Y : FRep (QpBar p') (AbsGal F)) (ι' : AlgClosure ℚ →+* QpBar p')

/-- Two labels agree. -/
def LabelsAgree (V : FRep (QpBar p) (AbsGal F)) (W : FRep (QpBar p') (AbsGal F)) : Prop :=
  X.TensorGenerated V ∧ Y.TensorGenerated W ∧ V.SameTrace ι W ι'

/-- Tensor matching, spelling out its compatibility properties.

`equivalence` makes explicit the induced semiring isomorphism and its characterization
by degree-one first traces. Further compatibility properties are phrased relationally.
Multiplicities can be read as Hom dimensions from simples.
-/
structure FullMatch : Prop extends TensorMatch X ι Y ι' where
  equivalence : ∃ e : X.tensorClasses ≃+* Y.tensorClasses,
    ∀ {V W} (hV : X.TensorGenerated V) (hW : Y.TensorGenerated W),
      (e ⟨V.cl, cl_mem_tensorClasses.mpr hV⟩ = ⟨W.cl, cl_mem_tensorClasses.mpr hW⟩ ↔
        V.SameTrace ι W ι')
  simple : ∀ {V W}, X.LabelsAgree ι Y ι' V W → (V.Simple ↔ W.Simple)
  multiplicity : ∀ {U U' V W}, X.LabelsAgree ι Y ι' U U' → X.LabelsAgree ι Y ι' V W →
    U.Simple → U.homDim V = U'.homDim W
  dual : ∀ {V W}, X.LabelsAgree ι Y ι' V W → X.LabelsAgree ι Y ι' V.dual W.dual
  galRes : ∀ {V W}, X.LabelsAgree ι Y ι' V W →
    ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
      (X.galRes f).LabelsAgree ι (Y.galRes f) ι' (V.galRes f) (W.galRes f)
  schur : ∀ {V W}, X.LabelsAgree ι Y ι' V W →
    ∀ {n : ℕ} (s : _root_.Equiv.Perm (Fin n) → ℤ), X.LabelsAgree ι Y ι' (V.schur s) (W.schur s)

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

variable {F : Type} [Field F] [NumberField F]

/-- A member satisfies the comparison hypothesis (cofinite or sparse). -/
def Tested (a b : TraceMember F) : Prop :=
  a.Agrees b ∨ a.X.SparseSameTrace a.ι b.X b.ι

/-- Independence of the coefficient prime, including sparse sampling. -/
def TraceIndependence : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    (a : TraceMember F) (E : IntermediateField ℚ (AlgClosure ℚ)) (β : ℝ),
  (a.X.ArithmeticBound a.ι E β ∨ a.X.SparseArithmeticBound a.ι E β) →
  Tested a a ∧
  ∃ D : IntermediateField ℚ (AlgClosure ℚ), E ≤ D ∧ FiniteDimensional ℚ D ∧
    ∀ b, Tested a b →
      -- Arithmetic assertions for b, at all its good places
      b.X.Recognized b.ι E β ∧
      (∀ v, b.X.BigGood v → ∀ n, ∃ x ∈ E, IsIntegral ℤ x ∧
        (b.X.charpoly v.aFrob).coeff n = b.ι x) ∧
      -- D works uniformly in members, extensions, labels and good places
      b.X.UniformJordanField b.ι D ∧
      ∀ c, Tested a c →
        ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
          -- Canonical identification across members, over each extension
          (b.X.galRes f).FullMatch b.ι (c.X.galRes f) c.ι ∧
          -- Including Jordan agreement at jointly good places
          (b.X.galRes f).JordanMatch b.ι (c.X.galRes f) c.ι

end OAI.NumberTheory.Langlands.WeightMonodromy
