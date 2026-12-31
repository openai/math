module

public import OAI.NumberTheory.Langlands.BlochKato.Movie.Produced
public import OAI.NumberTheory.Langlands.Roll.Records
public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.FRep.Extension

/-! # Movie producers -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

variable [PeriodRings]
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

/-- SW arithmetic step. Given one nontrivial class over a number field,
where the underlying coefficient stays simple and nontrivial over all number
field extensions, produce an SW movie with arithmetic weight `-w`.
Internally the producer will pass to a further field. -/
def SWProducer : Prop :=
  ∀ (O : Origins K) {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {w : ℤ},
    X.Geometric → X.HasWeight ι w → 0 ≤ w →
    (∀ {L : Type} [Field L] [NumberField L] (e : ClosureHom F L),
      (X.galRes e).Simple ∧ ¬ (X.galRes e).Iso 1) →
    ∀ (c : X.Z1), c.extension.Geometric → X.mkH1 c ≠ 0 →
      ∃ B : Movie K X.dim 1,
        B.SW ∧ B.Produced O ∧ B.D.ℓ.val = p ∧ B.τ.w = -w


variable [LocalWDData]

/-- SR arithmetic step. Given independent extension classes over the rationals,
produce an SR movie with the right atom mass. The movie contains a supply of
anchors with uniform parameters; the consumer can thus use one packet of
arithmetic levels throughout. -/
def SRProducer : Prop :=
  ∀ (O : Origins K) {S : Roll K}, S.Records →
    ∀ {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal ℚ)} {ι : QpBar p ≃+* ℂ},
      X.Geometric → X.Simple → X.HasWeight ι (-1) →
      ∀ {m : ℕ}, 0 < m → ∀ c : Fin m → X.Z1,
        (∀ i, (c i).extension.Geometric) →
        LinearIndependent (QpBar p) (X.mkH1 ∘ c) →
        ∃ B : Movie K X.dim m,
          B.SR S ((X.ordL ι ∅ : ℝ) / X.dim) ∧ B.Produced O ∧ B.D.ℓ.val = p

end OAI.NumberTheory.Langlands.BlochKato
