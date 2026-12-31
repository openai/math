module

public import OAI.NumberTheory.Langlands.FRep.TraceMember.Label
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.WD.Map
public import OAI.NumberTheory.Langlands.WD.Fss
public import OAI.NumberTheory.Langlands.WD.Sub
public import OAI.NumberTheory.Langlands.FRep.FRepSubquot

/-!
# Strict compatibility

Endpoint of thm:main. We include sparse sampling.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WD

variable {k l W : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (M : WD k W)

/-- Range of `N^a` modulo range of `N^b`, for `a ≤ b`. -/
noncomputable def rangePiece (a b : ℕ) : FRep k W :=
  M.r.subquot (M.rangePow a) (M.rangePow b)

/-- Kernel of `N^b` modulo kernel of `N^a`, for `a ≤ b`. -/
noncomputable def kerPiece (a b : ℕ) : FRep k W :=
  M.r.subquot (M.kerPow b) (M.kerPow a)

/-- After scalar extension, agreement of the actual pair, Frobenius-semisimplification
and higher monodromy quotients. -/
structure InducesStrict (ι : k →+* l) (D : WD l W) : Prop where
  actual : (M.map ι).Iso D
  fss : (M.fss.map ι).Iso D.fss
  range : ∀ a b, ((M.rangePiece a b).map ι).Iso (D.rangePiece a b)
  ker : ∀ a b, ((M.kerPiece a b).map ι).Iso (D.kerPiece a b)

end OAI.NumberTheory.Langlands.WD

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

/-- Galois invariance including on derived data. -/
def RationalStrict {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    (E : IntermediateField ℚ (AlgClosure ℚ)) (M : WD (AlgClosure ℚ) W) : Prop :=
  ∀ σ : AlgClosure ℚ ≃ₐ[E] AlgClosure ℚ, M.InducesStrict σ.toRingEquiv.toRingHom M

/-- thm:main (strengthened to include compatibility of the actual pair). -/
def StrictCompatibility [LocalWDData] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (a : TraceMember F) (t : ℤ)
    (E : IntermediateField ℚ (AlgClosure ℚ)) (β : ℝ),
  ((a.X.tate t).ArithmeticBound a.ι E β ∨ (a.X.tate t).SparseArithmeticBound a.ι E β) →
  Tested a a ∧
  ∃ D : IntermediateField ℚ (AlgClosure ℚ), E ≤ D ∧ FiniteDimensional ℚ D ∧
    ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
    ∀ b, Tested a b →
      (∀ c, Tested a c → b.Match c f) ∧
      ∀ v : FinPlace K, v.p.val ≠ b.p →
        -- Original members, also after restriction
        (∃ M : WD (AlgClosure ℚ) (LocalWeil v.Comp), RationalStrict E M ∧
          ∀ c, Tested a c → v.p.val ≠ c.p → M.InducesStrict c.ι ((c.X.galRes f).wd v)) ∧
        -- All tensor classes
        ∀ V, b.Label f V →
          ∃ M : WD (AlgClosure ℚ) (LocalWeil v.Comp), RationalStrict D M ∧
            M.InducesStrict b.ι (V.wd v) ∧
            ∀ c, Tested a c → v.p.val ≠ c.p → ∀ W, c.Label f W →
              V.SameTrace b.ι W c.ι → M.InducesStrict c.ι (W.wd v)

end OAI.NumberTheory.Langlands.WeightMonodromy
