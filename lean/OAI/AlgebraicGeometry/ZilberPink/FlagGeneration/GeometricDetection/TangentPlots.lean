module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.PlotDerivative
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.ProgramDepth
public import OAI.AlgebraicGeometry.ZilberPink.Period.InternalSystem

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Realizing field derivations by tangent plots
-/

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Nonstandard Period

section
variable [M : World] [Arith M]

def TangentPlots (X : InternalSystem) (s : ★(X.X.H.Mark)) (K : Subfield (★ℂ))
    (g : Derivation ℚ K K → ★(Plot X.X.H)) : Prop :=
  (∀ D, ☆((⬡(g D)).pt 0 = s)) ∧
    ∀ {k : ★ℕ}, Standard k → ∀ a : ★(X.X.H.A), ☆(a ∈ coordinateStage X.X k) →
      ∃ v : K, (v:★ℂ) = ☆(X.X.H.eval s a) ∧
        ∀ D : Derivation ℚ K K, (D v : ★ℂ) = ☆(hear ⬡(g D) a)

end

private lemma via {L : Type} [Field L] [CharZero L] {K : Subfield L}
    {δ : Derivation ℚ L L} {x y z w : L} (ok : x ∈ K ∧ δ x = y)
    (eqx : x = z) (eqy : y = w) : z ∈ K ∧ δ z = w := by
  rwa [← eqx,← eqy]

lemma plot_nonempty (H : Hall) : Nonempty (Plot H) :=
  ⟨⟨fun _ => H.zero,continuousAt_const, fun _ => analyticAt_const⟩⟩

attribute [local instance] plot_nonempty

private theorem realizes_derivation : ∀ᵂ M, CostCriterion → ∀ (X : InternalSystem)
    (s : ★(X.X.H.Mark)) (K : Subfield (★ℂ)) [IsAlgClosed K]
    (δ : Derivation ℚ (★ℂ) (★ℂ)) (g : ★(Plot X.X.H)),
    ☆(g.pt 0 = s) →
    (∀ i : ★(X.i), ☆(X.X.place s i) ∈ K) →
    (∀ i : ★(X.i), δ ☆(X.X.place s i) = ☆(hear g (X.X.coord i))) →
    ∀ {k : ★ℕ}, Standard k → ∀ a : ★(X.X.H.A), ☆(a ∈ coordinateStage X.X k) →
      ☆(X.X.H.eval s a) ∈ K ∧ δ ☆(X.X.H.eval s a) = ☆(hear g a) := by
  eventually M =>
  intro cr X s K _ δ g pt pin hit k hk a ha
  refine via (‡walk cr (‡heard_walk ☆(X.X.H) ☆s K δ ☆g ☆(Set.range X.X.coord)
    (by transfer [pt]; exact pt) ?_) hk ☆a (by transfer [ha]; exact ha))
    (by transfer; rfl) (by transfer; rfl)
  intro x hx
  obtain ⟨i,e⟩ : ∃ i : ★(X.i), ☆(x = X.X.coord i) := by
    transfer [hx]
    obtain ⟨i,rfl⟩ := hx
    exact ⟨i,rfl⟩
  exact via ⟨pin i,hit i⟩ (by transfer [e]; rw [e]; rfl) (by transfer [e]; rw [e])

theorem tangentPlots : ∀ᵂ M, CostCriterion → ∀ (X : InternalSystem)
    (s : ★(X.X.H.Mark)) (K : Subfield (★ℂ)) [IsAlgClosed K],
    (∀ i : ★(X.i), ☆(X.X.place s i) ∈ K) →
    (∀ δ : Derivation ℚ (★ℂ) (★ℂ), ∃ g : ★(Plot X.X.H), ☆(g.pt 0 = s) ∧
      ∀ i : ★(X.i), δ ☆(X.X.place s i) = ☆(hear g (X.X.coord i))) →
    ∃ g, TangentPlots X s K g := by
  eventually M =>
  intro cr X s K _ pin existsPlot
  choose d ext using prolong K
  choose g pt hear using fun D => existsPlot (d D)
  refine ⟨g,pt,?_⟩
  intro k hk a ha
  have t (D) := ‡realizes_derivation cr X s K (d D) (g D) (pt D) pin (hear D) hk a ha
  exact ⟨⟨_,(t 0).1⟩,rfl,fun D => (ext D _).symm.trans (t D).2⟩
