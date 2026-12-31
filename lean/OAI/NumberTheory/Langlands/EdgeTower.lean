module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
public import OAI.NumberTheory.Langlands.WaveTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Freq

/-!
# Tower rates and PC4 certificates

`Roof` supplies pure analytic estimates for the peeling proof,
including the special ceilings (meets of near-null depths) and
seam-seam guards uniform along the whole peeling grid.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Certificate for peeling on a grid.

The `Safe` predicate has a natural number complexity bound;
100 suffices for all profiles in the induction since each has
a description in terms of F, N of constant length, independent
of grid size. -/
structure Roof (R : Rates K) (q : LieQuotient K) (F : Profile K) (r : ℝ) where
  N : Profile K
  Safe : Profile K → ℕ → Prop
  Y : Pin
  C : ℝ
  le : F ≤ N
  self : Safe F 1
  roof : Safe N 1
  zero : Safe 0 0
  increase {A m n} : Safe A m → m ≤ n → Safe A n
  sup {A B m n} : Safe A m → Safe B n → Safe (A ⊔ B) (max m n)
  inf {A B m n} : Safe A m → Safe B n → Safe (A ⊓ B) (max m n)
  add {A B m n} : Safe A m → Safe B n → Safe (A + B) (m + n)
  sub {A B m n} : Safe A m → Safe B n → Safe (A - B) (m + n)
  smul {A m} {s : ℝ≥0} : Safe A m → s ≤ 1 → Safe (s • A) m
  gentleAt {A m} : Safe A m → GentleAt q A
  mass {A m} : Safe A m → m ≤ 100 → A.mass ≤ r / 1000
  moment {A m} : Safe A m → m ≤ 100 → A.moment ≤ r / 1000
  Y_nonneg : 0 ≤ Y
  Y_through (D) : Y.Through D
  width : Pin.width Y ≤ r / 2
  seals {A B m n} : Safe A m → m ≤ 100 → Safe B n → n ≤ 100 → A ⊓ B = 0 → Seal A B Y
  C_nonneg : 0 ≤ C
  variation {A B m n} : Safe A m → m ≤ 100 → Safe B n → n ≤ 100 → A ≤ B →
    |R.energy B - R.energy A| + (B.moment - A.moment) ≤ C * (B.mass - A.mass)
  tiny {s : ℝ≥0} : s ≤ 1 → ∀ ε > 0,
    ∃ U V, U ⊓ V = s • N ∧
      (GentleAt q U ∧ U.mass ≤ r / 1000 ∧ U.moment ≤ r / 1000 ∧ R.energy U ≤ ε) ∧
      (GentleAt q V ∧ V.mass ≤ r / 1000 ∧ V.moment ≤ r / 1000 ∧ R.energy V ≤ ε)

end OAI.NumberTheory.Langlands.BlochKato.TP

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open _root_.MeasureTheory ArithmeticIntersections BlochKato.TP

variable {B : Base} (T : Tower B)

/-- Convert multiplicity normalization to P1 energy measure normalization. -/
def edgeMeasure (ρ : UDual T.K) : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi / (ρ.dim : ℝ)) • Wave.freq ρ

variable [SecondCountableTopology T.K] [Stabilizers T.K] [HasContact T.K]

/-- Selection predicate for rates. Used as an interface in its own right
for input to tape arguments. -/
structure EdgeCosts (R : Rates T.K) : Prop where
  valid : R.Valid
  roof {q F r} : R.RatedAt q F r → Nonempty (Roof R q F r)
  spectral_energy {F} : Gentle F →
    spectralEnergy T.edgeMeasure (fun z ↦ F.signal z) = ENNReal.ofReal (R.energy F)
  mode_energy {q : LieQuotient T.K} {F} (f : Profile q.G) : GentleAt q F →
    (∀ z, f (TimeGroup.map q.proj z) = F z) →
    modeEnergy (T.motion q).retainedᶜ (T.motion q).law f.signal = ENNReal.ofReal (R.energy F)

/-- Total choice. When T is valid with the canonical instances, see
`BlochKato.TP.HaveEdgeCosts.TowerAPI` for the claims. -/
@[no_expose] def rates : Rates T.K := Classical.epsilon T.EdgeCosts

lemma edgeCosts_of_exists (h : ∃ R, T.EdgeCosts R) : T.EdgeCosts T.rates :=
  Classical.epsilon_spec h

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
