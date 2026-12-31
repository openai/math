module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawX
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Price

/-!
# Raw volumes from prices along a ray with spectator sites
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter MeasureTheory Tensor
open scoped Topology

variable {F S : Type}

/-- The far-site trajectory, the column/center placed at time zero. -/
structure Runway (S : Type) where
  far : ℝ → S

namespace Runway

variable (r : Runway S)
variable {R T C : Type}

def center : S := r.far 0

/-- Format: the row leg at far site, spectators positioned by `D`, columns at center. -/
def fmt (J : ℝ) (D : Format S T) : Format S (R × T × C) :=
  (Format.single (r.far J)).prod (D.prod (.single r.center))

lemma scores_local (J : ℝ) (D : Format S T) (X : Tri F R T C) :
    (r.fmt J D).LocalSum X.scores :=
  .site r.center fun _ _ h => congrArg X.score (h.2.2 (Finset.mem_singleton_self _))

variable [Field F]
variable [Fintype R] [Fintype T] [Fintype C]

def priced (g : Price S F) (D : Format S T) (X : Tri F R T C) (J : ℝ) : ℝ :=
  (g.score (r.fmt J D) X.entries X.scores).unbotD 0

def net (g : Price S F) (D : Format S T) (X : Tri F R T C) (J : ℝ) : ℝ :=
  r.priced g D X J - J * Real.log (Fintype.card R)

/-- Raw volume from a price. -/
def ofPrice (g : Price S F) : RawX F S :=
  ⟨fun D X => limUnder atTop (r.net g D X)⟩
/-- Average. -/
def mean (μ : ProbabilityMeasure (Price S F)) : RawX F S :=
  ⟨fun D X => ∫ g : Price S F, (r.ofPrice g).val D X ∂μ⟩

open scoped Classical in
/-- Width bound with center adjoined. -/
def Covered (g : Price S F) (τ : Tariff F) (pool : Set S) (k : ℝ) : Prop :=
  ∀ t : Finset S, ↑t ⊆ pool → g.width τ (insert r.center t) ≤ k

variable [PseudoMetricSpace S]

/-- Uniform coverage, for prices of all fields and nonarch tariffs. -/
def Cover (pool : Set S) (k : ℝ) : Prop :=
  0 ≤ k ∧ ∀ {L : Type} [Field L] (g : Price S L) (τ : Tariff L),
    g.MetricLaw τ → τ.side = 0 → r.Covered g τ pool k

structure VolLaw (g : Price S F) (τ : Tariff F) : Prop where
  law : (r.ofPrice g).Law τ
  score :
    ∀ {R T C : Type} [Fintype R] [Fintype T] [Fintype C] (D : Format S T)
      {X : Tri F R T C}, X.Sound →
    ∀ J, g.score (r.fmt J D) X.entries X.scores = ↑(r.priced g D X J)
  tendsto :
    ∀ {R T C : Type} [Fintype R] [Fintype T] [Fintype C] (D : Format S T)
      {X : Tri F R T C}, X.Sound →
      Tendsto (r.net g D X) atTop (𝓝 ((r.ofPrice g).val D X))
  priced_pow :
    ∀ {R T C : Type} [Fintype R] [Fintype T] [Fintype C] (D : Format S T)
      {X : Tri F R T C}, X.Sound →
    ∀ J (I : Type) [Fintype I] [DecidableEq I],
      r.priced g (.pi fun _ => D) (X.pow I) J = Fintype.card I * r.priced g D X J
  base :
    ∀ (R T : Type) [Fintype R] [Fintype T] [Nonempty R] [Nonempty T] (b : S),
      (r.ofPrice g).val (.single b) (.base F R T) =
        dist r.center b * Real.log (Fintype.card T)
  reserve :
    ∀ pool k, r.Covered g τ pool k → (r.ofPrice g).Reserve pool k

structure MeanVolLaw (μ : ProbabilityMeasure (Price S F)) (τ : Tariff F) : Prop where
  law : (r.mean μ).Law τ
  integrable_priced :
    ∀ {R T C : Type} [Fintype R] [Fintype T] [Fintype C] (D : Format S T)
      {X : Tri F R T C}, X.Sound →
    ∀ J, Integrable (fun g => r.priced g D X J) μ
  tendsto :
    ∀ {R T C : Type} [Fintype R] [Fintype T] [Fintype C] (D : Format S T)
      {X : Tri F R T C}, X.Sound →
      Tendsto (fun J => ∫ g : Price S F, r.net g D X J ∂μ)
        atTop (𝓝 ((r.mean μ).val D X))
  reserve :
    ∀ pool k, r.Cover pool k → (r.mean μ).Reserve pool k

end Runway

class VolXAPI : Prop where
  price :
    ∀ {S : Type} [PseudoMetricSpace S] {r : Runway S}
      {F : Type} [Field F] {g : Price S F} {τ : Tariff F},
      Isometry r.far → g.MetricLaw τ → τ.side = 0 → r.VolLaw g τ
  mean :
    ∀ {S : Type} [PseudoMetricSpace S] {r : Runway S}
      {F : Type} [Field F] {μ : ProbabilityMeasure (Price S F)} {τ : Tariff F},
      Isometry r.far → (∀ᵐ g : Price S F ∂μ.toMeasure, g.MetricLaw τ) →
      τ.side = 0 → r.MeanVolLaw μ τ
  triangle :
    ∀ {S F : Type} [Field F] {u : RawX F S} {pool k},
      u.Law .trivial → u.Reserve pool k →
    ∀ {R T C C' C'' : Type} [Fintype R] [Fintype T]
      [Fintype C] [Fintype C'] [Fintype C''] (D : Format S T)
      {X : Tri F R T C} {Y : Tri F R T C'} {Z : Tri F R T C''},
      ↑D.support ⊆ pool → X.Sound → Y.Sound → Z.Sound →
      u.val D (X.cat Z) + u.val D Y ≤ u.val D (X.cat Y) + u.val D (Y.cat Z) + 4*k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
