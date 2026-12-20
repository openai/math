module
public import OAI.NumberTheory.HeckeWeil.T.Compare

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open MeasureTheory
open scoped Classical

instance (K : Type) [Field K] : (Tariff.cold K).Full := ⟨False.elim⟩

/-- Forget temperatures and scores. -/
def Gen.collapse {K R : Type} [Field K] (g : Gen K R) : Gen K R :=
  (g.rescore (fun _ => 0) (.const 0)).move (fun _ => 0)

section Kv

variable {K : Type} [Field K] [NumberField K]

/-- Embed into local coefficients. -/
abbrev emb (v : Place K) : K →+* Kv v := (big v).emb

/-- Tariff at a place. -/
abbrev localTariff (v : Place K) {t : ℝ} (ht : 0 < t) : Tariff (Kv v) := (big v).tariff ht

@[simp] lemma norm_emb (v : Place K) (x : K) : ‖emb v x‖ = v.abv x := (big v).isom _

@[simp] lemma localTariff_abv (v : Place K) {t : ℝ} (ht : 0 < t) (x : Kv v) :
    (localTariff v ht).abv x = ‖x‖ := rfl

@[simp] lemma localTariff_arch (v : Place K) {t : ℝ} (ht : 0 < t) :
    (localTariff v ht).arch ↔ v.IsInf := Iff.rfl

@[simp] lemma localTariff_lam (v : Place K) {t : ℝ} (ht : 0 < t) :
    (localTariff v ht).lam = t := rfl

instance (v : Place K) {t : ℝ} (ht : 0 < t) : (localTariff v ht).Full := by
  constructor
  rw [localTariff_arch]
  cases v with
  | fin v => simp
  | inf v => exact fun _ => ⟨.refl ℂ, fun _ => rfl⟩

instance (v : Place K) : CharZero (Kv v) where
  cast_injective m n h := by
    simpa using (emb v).injective (a₁ := (m : K)) (a₂ := (n : K)) (by simpa)

instance (v : Place K) : IsAlgClosed (Kv v) := by
  cases v with
  | fin v => exact inferInstanceAs (IsAlgClosed (AlgebraicClosure v.place.Completion))
  | inf v => exact inferInstanceAs (IsAlgClosed ℂ)

instance (v : FinPlace K) : IsUltrametricDist (Kv (.fin v)) :=
  (big v.place).ultra (by simp)

instance (v : FinPlace K) : NormedAlgebra (Place.fin v).Completion (Kv (.fin v)) :=
  spectralNorm.normedAlgebra (Place.fin v).Completion (AlgebraicClosure (Place.fin v).Completion)

lemma emb_fin (v : FinPlace K) :
    emb (.fin v) = (algebraMap (Place.fin v).Completion (Kv (.fin v))).comp (algebraMap K _) :=
  rfl

instance (v : FinPlace K) : Algebra.IsAlgebraic (Place.fin v).Completion (Kv (.fin v)) :=
  inferInstanceAs (Algebra.IsAlgebraic v.place.Completion (AlgebraicClosure v.place.Completion))

end Kv

/-- Include infinity and all places above two. -/
def Admissible {K : Type} [Field K] [NumberField K] (S : Finset (Place K)) : Prop :=
  (∀ v, Place.inf v ∈ S) ∧ (∀ v : FinPlace K, v.resPrime.val = 2 → Place.fin v ∈ S)

/-- The law has this measure's support and extends its expectation
(in particular on the score and volume observables). -/
structure MatchesMeasure {K : Type} [Field K] {C : Tariff K} (L : Law Site C)
    (μ : Measure (Price Site C)) : Prop where
  support : L.support = μ.support
  avg (f) : Bounded f → Integrable f μ → L.avg f = ∫ P, f P ∂μ
  score {X : Type} [Finite X] {V : View Site X} (hV : V.Separates) {s} (hs : V.Score s)
      (T : X → K) :
    Bounded (fun P : Price Site C => P.scoreReal V s T) ∧
    Integrable (fun P => P.scoreReal V s T) μ
  vol {R : Type} [Finite R] {g : Gen K R} (hg : g.Full) (r : ℝ) :
    Bounded (fun P : Price Site C => P.vol r g) ∧ Integrable (fun P => P.vol r g) μ

/-- Prices for use in the application. -/
structure System (K : Type) [Field K] [NumberField K] where
  H : ExactPrice Site K
  localLaw (v : Place K) {t : ℝ} (ht : 0 < t) : Law Site (localTariff v ht)
  good (v : Place K) {t : ℝ} (ht : 0 < t) : (localLaw v ht).Good
  upper_score_fin (v : Place K) (hv : ¬ v.IsInf) {t : ℝ} (ht : 0 < t)
      {X : Type} [Finite X] {V : View Site X} (hV : V.Separates) {s} (hs : V.Score s)
      (T : X → K) (hi : ∀ x, v.abv (T x) ≤ 1) :
    ∀ P ∈ (localLaw v ht).support, P.score V s (emb v ∘ T) ≤ H.score V s T
  upper_fin (v : Place K) (hv : ¬ v.IsInf) {t : ℝ} (ht : 0 < t)
      {R : Type} [Finite R] {g : Gen K R} (hg : g.Full)
      (h : ∀ i x, v.abv (g.T i x) ≤ 1) (r : ℝ) :
    (localLaw v ht).vol r (g.map (emb v)) ≤ H.law.vol r g
  upper_inf (v : Place K) (hv : v.IsInf) {t : ℝ} (ht : 0 < t)
      {R : Type} [Finite R] {g : Gen K R} (hg : g.Full) (r : ℝ) :
    (localLaw v ht).vol r (g.map (emb v)) - H.law.vol r g ≤
      (localLaw v ht).vol r ((g.map (emb v)).collapse)
  /-- Finite-difference version of the entropy bridge. -/
  pf {R I : Type} [Finite R] [Nonempty R] [Finite I] {t : ℝ} (ht : 0 < t) (r : ℝ)
      {S : Finset (Place K)} (hS : Admissible S)
      {g : Gen K R} (hg : g.Full) {s : Finset Plane} (hs : g.In s)
      (hint : ∀ v : Place K, v ∉ S → ∀ i x, v.abv (g.T i x) ≤ 1)
      {b : g.X → I} (htile : g.TilesBy b)
      (w : I → ℝ) (hw : ∑ᶠ x, Real.exp (-w (b x)) ≤ Nat.card R)
      {η : ℝ} (hη : 0 < η)
      {u : g.X → ℝ} (hu : g.view.Score u) (eqn : ∀ x, u x = g.s x + η * w (b x))
      {d : ℝ} (hd : 0 < d) :
    -(∑ v ∈ S, v.weight) *
      (2 * d * ((H.law.vol r (g.rescore u hu) - H.law.vol r g) / η) +
        20 * tariffUnit r t s * Real.log (Nat.card I)) -
      t ^ 2 / d * Real.log (Nat.card g.X) ≤
    ∑ v ∈ S, v.weight * ((localLaw v ht).vol r (g.map (emb v)) - H.law.vol r g)
  realized {t : ℝ} (ht : 0 < t) :
    ∃ τ : Thermal H big ht, ∀ v, MatchesMeasure (localLaw v ht) (τ.μ v)

/-- Existence of a system. -/
class SystemAPI : Prop where
  exists_system (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K] :
    Nonempty (System K)

/-- A fixed choice. -/
def system (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    [SystemAPI] : System K := Classical.choice (SystemAPI.exists_system K)

end OAI.NumberTheory.HeckeWeil.T
