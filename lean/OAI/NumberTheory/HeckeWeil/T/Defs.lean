module
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (IsBlock soft logBot expBot scaleBot)
open MeasureTheory
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Type} [Field K]

/-- Gaussian width. -/
def width (s : Finset E) : ℝ :=
  letI := borel E
  if h : s.Nonempty then
    Real.sqrt (2 * Real.pi) * ∫ g, s.sup' h (fun x => ⟪g, x⟫) ∂(ProbabilityTheory.stdGaussian E)
  else 0

/-- Pricing parameters. -/
structure Tariff (K : Type) [Field K] where
  abv : AbsoluteValue K ℝ
  arch : Prop
  ultra : ¬arch → IsNonarchimedean abv
  lam : ℝ
  pos : 0 < lam

namespace Tariff

/-- Trivial valuation: tariff for exact prices. -/
def cold (K : Type) [Field K] : Tariff K where
  abv := OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV K
  arch := False
  ultra := by
    intros _ a b
    by_cases ha : a = 0
    · rw [ha, zero_add]
      exact le_max_right _ _
    · apply le_max_of_le_left
      change (if a + b = 0 then (0 : ℝ) else 1) ≤ if a = 0 then 0 else 1
      rw [ite_eq_right ha]
      split <;> norm_num
  lam := 1
  pos := zero_lt_one

variable (C : Tariff K)

/-- Direct-sum correction. -/
def c : ℝ := if C.arch then C.lam / 2 else 0

/-- λ times natural log, including −∞ on zero. -/
def charge (r : ℝ) : WithBot ℝ := scaleBot C.lam (logBot r)

/-- Scalar cost. -/
def scalar (a : K) : WithBot ℝ := C.charge (C.abv a)

end Tariff

/-- Matrix application. -/
def mv {X Y R : Type} [AddCommMonoid R] [Mul R] (A : Matrix Y X R)
    (x : X → R) : Y → R :=
  fun i => ∑ᶠ j, A i j * x j

namespace Tariff

variable (C : Tariff K) {X Y : Type}

/-- Sequence norm (on nonnegative entries). -/
def magnitude (t : X → ℝ) : ℝ :=
  if C.arch then Real.sqrt (∑ᶠ x, t x ^ 2) else (⨆ x, t x)

/-- Entry-list norm: Euclidean at infinity, max otherwise. -/
def F (T : X → K) : ℝ := C.magnitude (C.abv ∘ T)

/-- Operator norm (for finite X, Y). -/
def op (A : Matrix Y X K) : ℝ :=
  ⨆ x : X → K, C.F (mv A x) / C.F x

end Tariff

/-- A local matrix (product of maps on sites, times a scalar). -/
def IsLocal {E X Y : Type} (L : Layout E X) (M : Layout E Y) (A : Matrix Y X K) : Prop :=
  (M.prod L).Pure (fun i => A i.1 i.2)

/-- Price for a given tariff.

* `val L T` is a natural-log price, with bot precisely at zero. Finite arrays suffice for
  all based finite-dimensional tensors. `Layout E X` identifies the index set `X` as
  a product of legs over the sites (or `X` is empty); grouping legs at a site is inherent.
  Reindexing the grouped bases locally and inserting/removing trivial legs preserve price
  by `val_mv` applied both ways.
* Products are tensor products. `val_mv` bounds price change for local operations
  (in particular with spectators: `A ⊗ I` is again local with op norm no larger).
* `direct`: summands already zero-padded into separate coordinate blocks at every
  site of the summing set; zero padding at individual sites preserves price by
  `val_mv` with inclusion and projection.
* `move`: move a single q-dimensional leg, possibly among other legs.
-/
structure Price (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type} [Field K] (C : Tariff K) where
  val {X : Type} [Finite X] (L : Layout E X) (T : X → K) : WithBot ℝ
  val_eq_bot {X : Type} [Finite X] {L : Layout E X} {T : X → K} : val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout E X) (a : K) (T) :
    val L (a • T) = C.scalar a + val L T
  val_mv {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
      {A : Matrix Y X K} (h : IsLocal L M A) (T) :
    val M (mv A T) ≤ val L T + C.charge (C.op A)
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset E} {L : Layout E X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (width s + C.c) (fun i => val L (T i))
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout E Y) (a b : E) (T) :
    val ((Layout.atom b X).prod L) T ≤
      val ((Layout.atom a X).prod L) T + ↑(dist a b * Real.log (Nat.card X))

/-- Exact price: cold, homogeneous and translation-invariant. -/
structure ExactPrice (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Type) [Field K]
    extends Price E (Tariff.cold K) where
  hom {X : Type} [Finite X] (L : Layout E X) (T) {r : ℝ} (hr : 0 < r) :
    val (L.map (r • ·)) T = scaleBot r (val L T)
  transl {X : Type} [Finite X] (L : Layout E X) (T) (e : E) :
    val (L.map (· + e)) T = val L T

namespace Price

variable {C : Tariff K} {X Y : Type} [Finite X] [Finite Y]

/-- Price as real, dummy value zero at zero tensor. -/
def real (P : Price E C) (L : Layout E X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0

set_option linter.dupNamespace false in -- Coord.T in OAI.NumberTheory.HeckeWeil.T
/-- Index for price queries. -/
structure Coord (E K : Type) where
  X : Type
  [fin : Finite X]
  L : Layout E X
  T : X → K

attribute [instance] Coord.fin

/-- Vector of all (real, unbot-ed) quotes. -/
def coords (P : Price E C) (x : Coord E K) : ℝ :=
  P.real x.L x.T

/-- Pointwise convergence. -/
instance : TopologicalSpace (Price E C) :=
  .induced coords inferInstance

instance : MeasurableSpace (Price E C) := borel _

instance : BorelSpace (Price E C) := ⟨rfl⟩

/-- Uniform cost, including spectators (other legs subject to the identity). -/
def Cost (P : Price E C) (L : Layout E X) (M : Layout E Y)
    (A : Matrix Y X K) (a : WithBot ℝ) : Prop :=
  ∀ {Z : Type} [Finite Z] (N : Layout E Z) (T : X × Z → K),
    P.val (M.prod N) (fun i => mv A (fun x => T (x, i.2)) i.1) ≤
      P.val (L.prod N) T + a

end Price

variable [NumberField K]

/-- Coefficient field at a place. -/
structure Coeff (v : Place K) where
  F : Type
  [field : NontriviallyNormedField F]
  emb : K →+* F
  isom (x : K) : ‖emb x‖ = v.abv x
  ultra : ¬ v.IsInf → IsUltrametricDist F

attribute [instance] Coeff.field

/-- Tariff induced by thermal coefficients and temperature. -/
def Coeff.tariff {v : Place K} (k : Coeff v) {t : ℝ} (ht : 0 < t) : Tariff k.F where
  abv := NormedField.toAbsoluteValue _
  arch := v.IsInf
  ultra hv := by
    let := k.ultra hv
    exact IsUltrametricDist.isNonarchimedean_norm
  lam := t
  pos := ht

/-- Compatibility of an individual thermal price with the given exact price and coefficient
field. -/
structure Compatible (H : ExactPrice E K) {v : Place K}
    (k : Coeff v) {t : ℝ} (ht : 0 < t) (P : Price E (k.tariff ht)) : Prop where
  continuous {X : Type} [Finite X] (L : Layout E X) :
    Continuous (fun T => expBot (P.val L T))
  upper {X : Type} [Finite X] (L : Layout E X) (T : X → K) :
    P.val L (k.emb ∘ T) ≤
      H.val L T + (k.tariff ht).charge ((k.tariff ht).F (k.emb ∘ T))
  inherit_cost {X Y : Type} [Finite X] [Finite Y]
      {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} {a : WithBot ℝ} :
    H.Cost L M A a → P.Cost L M (A.map k.emb)
      (a + (k.tariff ht).charge ((k.tariff ht).op (A.map k.emb)))

/-- A simultaneous family of thermal laws at fixed λ. -/
structure Thermal (H : ExactPrice E K) (k : ∀ v : Place K, Coeff v)
    {t : ℝ} (ht : 0 < t) where
  μ (v : Place K) : Measure (Price E ((k v).tariff ht))
  prob (v : Place K) : IsProbabilityMeasure (μ v)
  radon (v : Place K) : (μ v).Regular
  compatible (v : Place K) : ∀ P ∈ (μ v).support, Compatible H (k v) ht P
  /-- Translation invariance of the law. -/
  stationary (v : Place K) (e : E) :
    ∃ τ : Price E ((k v).tariff ht) → Price E ((k v).tariff ht),
      Continuous τ ∧ (μ v).map τ = μ v ∧
      (∀ P {X : Type} [Finite X] (L : Layout E X) (T),
        (τ P).val L T = P.val (L.map (· + e)) T)
  integrable (v : Place K) {X : Type} [Finite X] (L : Layout E X) (T : X → (k v).F) :
    Integrable (fun P => P.real L T) (μ v)
  arithmetic {X : Type} [Finite X] (L : Layout E X) {T : X → K} (hT : T ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ HasSum (fun v : Place K =>
      v.weight * ((∫ P, P.real L ((k v).emb ∘ T) ∂(μ v)) - H.real L T)) s

attribute [instance] Thermal.prob Thermal.radon

/-- Coefficients in the completion. At infinity we take ℂ via `InfinitePlace.embedding`
(as we use this only for totally imaginary K). -/
def completion : (v : Place K) → Coeff v
  | .inf v => {
    F := ℂ
    emb := v.embedding
    isom := v.norm_embedding_eq
    ultra := fun h => False.elim (h rfl) }
  | .fin v => {
    F := v.place.Completion
    emb := algebraMap K _
    isom := v.place.norm_algebraMap
    ultra := v.place.isUltrametricDist }

/-- Target proposition: arithmetic tensor prices. -/
def ArithmeticPrices : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (d : ℕ) (_ : 2 ≤ d),
    ∃ H : ExactPrice (EuclideanSpace ℝ (Fin d)) K,
      ∀ (t : ℝ) (ht : 0 < t), Nonempty (Thermal H completion ht)

/-- Like `completion`, but use algebraic closure of completion at finite places. -/
def big : (v : Place K) → Coeff v
  | .inf v => completion (.inf v)
  | .fin v =>
    let F := AlgebraicClosure v.place.Completion
    letI : NontriviallyNormedField F :=
      spectralNorm.nontriviallyNormedField v.place.Completion F
    letI : NormedAlgebra v.place.Completion F := spectralNorm.normedAlgebra _ _
    { F := F
      emb := (algebraMap v.place.Completion F).comp (algebraMap K _)
      isom := by intro x; rw [RingHom.comp_apply, norm_algebraMap', Place.norm_algebraMap]
      ultra := by
        intro _
        apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
        exact isNonarchimedean_spectralNorm (K := v.place.Completion) (L := F) }

/-- Extended coefficient field (for `big`). -/
abbrev Kv (v : Place K) := (big v).F

/-- Extended target with local algebraic closures. -/
def BigArithmeticPrices : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (_ : 2 ≤ Module.finrank ℝ E),
    ∃ H : ExactPrice E K, ∀ (t : ℝ) (ht : 0 < t), Nonempty (Thermal H big ht)

end OAI.NumberTheory.HeckeWeil.T
