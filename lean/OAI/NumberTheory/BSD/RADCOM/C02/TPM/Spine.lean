module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs
public import OAI.NumberTheory.EllipticRank.Star.Hub

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

variable {K : Type} [Field K]

namespace OAI.NumberTheory.BSD.RADCOM.TPM

section Sites

scoped instance (priority := 10) lpZero {X : Type} [Zero X] : Zero (WithLp 2 X) :=
  ⟨WithLp.toLp _ 0⟩

abbrev Duet (X Y : Type) := WithLp 2 (X × Y)

/-- Our final geometry: Euclidean base × seven tripods. -/
abbrev Grove (E : Type) :=
  Duet E (PiLp 2 fun _ : Fin 7 => OAI.NumberTheory.EllipticRank.Star.Tripod)

abbrev Grove.base {E : Type} (x : E) : Grove E := WithLp.toLp _ (x,0)

def Grove.over {E : Type} (f : E → E) (x : Grove E) : Grove E :=
  WithLp.toLp _ (f x.fst, x.snd)

/-- Pointed, conical, any pair in one chart. -/
def Charts (S : Type) [MetricSpace S] [Zero S] [SMul ℝ S] : Prop :=
  ∀ x y : S,
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (f : E → S),
      Isometry f ∧ f 0 = 0 ∧ (∀ a : ℝ, 0 ≤ a → ∀ p, f (a • p) = a • f p) ∧
      x ∈ Set.range f ∧ y ∈ Set.range f

end Sites

variable {S : Type}

/-- Support-local surcharge for the list inequality. -/
def postage (r : S → ℝ) (s : Finset S) (τ : ℝ) :=
  (∑ x ∈ s, r x) + (s.card + 2) * τ

/-- Decomposition of a tensor, unused terms can be zero. -/
structure Split {X : Type} (T : X → K) where
  I : Type
  [fintype : Fintype I]
  [nonempty : Nonempty I]
  piece : I → X → K
  total : ∑ i, piece i = T

attribute [instance] Split.fintype Split.nonempty

/-- Offer for a list. Δ is change in price. -/
def Offer {X : Type} (T : X → K) (Δ : (X → K) → ℝ)
    (τ stamp : ℝ) (σ₀ : Arch K) (v : Flavor K) (cap : ℝ) : Prop :=
  ∃ h : Split T, ∀ i, h.piece i ≠ 0 →
    Δ (h.piece i) + τ * v.mass (v.emb σ₀ ∘ h.piece i) + stamp * Real.log (Nat.card h.I) < cap

def Team (s : Finset (Flavor K)) : Prop :=
  (∀ σ, .arch σ ∈ s) ∧ .cold ∉ s

/-- Offers at a team cannot all be low. -/
def Balance {X : Type} (T : X → K) (Δ : (X → K) → ℝ) (stamp : ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → ∀ (σ₀ : Arch K) (s : Finset (Flavor K)), Team s →
    ∀ cap : Flavor K → ℝ, (∀ v ∈ s, Offer T Δ τ (stamp τ) σ₀ v (cap v)) →
    0 ≤ ∑ v ∈ s, cap v

abbrev Ice (S K : Type) [Field K] :=
  QPrice S (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV K) true 0

def Lists (r : S → ℝ) (H : Ice S K) : Prop :=
  ∀ {X : Type} [Finite X] (s : Finset S), s.Nonempty →
    ∀ L : Layout S X, L.supp ⊆ s →
    ∀ T, T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    Balance T (fun U => H.real L U - H.real L T) (postage r s)

/-- Exact cold price. -/
structure Frost (S : Type) [MetricSpace S] [SMul ℝ S] (K : Type) [Field K] where
  ice : Ice S K
  exact_dist (x y : S) : ice.dist x y = dist x y
  hom {X : Type} [Finite X] (L : Layout S X) (T) {r : ℝ} (hr : 0 < r) :
    ice.real (L.map (r • ·)) T = r * ice.real L T

def Ready (S : Type) [MetricSpace S] [Zero S] [SMul ℝ S] (K : Type) [Field K] : Prop :=
  ∃ H : Frost S K, Lists (dist 0) H.ice

/-- Candidate price at one flavor/temperature. -/
structure Quote (S : Type) [MetricSpace S] (v : Flavor K) (t : ℕ+) where
  price : QPrice S v.av v.na (v.k / (t : ℝ))
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout S Y) (T) (x y : S) :
    price.real ((Layout.atom y X).prod L) T ≤
      price.real ((Layout.atom x X).prod L) T + dist x y * Real.log (Nat.card X)
  burst {X Y I : Type} [Finite X] [Finite Y] [Finite I] [Nonempty I]
    {L : Layout S X} {M : Layout S Y} (f : I → Y → X)
    (hf : ∀ i, M.Local L (f i)) (inj : Function.Injective (Function.uncurry f))
    {T U} (hU : U ≠ 0) (eq : ∀ i, T ∘ f i = U) :
    price.real M U + (if v.na then 0 else 1 / (t : ℝ)) * Real.log (Nat.card I) ≤
      price.real L T

section
variable [MetricSpace S] [SMul ℝ S]

/-- One flavor/temperature law. -/
structure Law (σ₀ : Arch K) (H : Frost S ℂ) (v : Flavor K) (t : ℕ+) where
  Ω : Type 1
  μ : Mean Ω
  q : Ω → Quote S v t
  dom (ω) {X : Type} [Finite X] (L : Layout S X) (T : X → K) :
    (q ω).price.real L (v.emb σ₀ ∘ T) ≤
      H.ice.real L (σ₀ ∘ T) + v.k / (t : ℝ) * v.mass (v.emb σ₀ ∘ T)

def Law.excess {σ₀ : Arch K} {H : Frost S ℂ} {v : Flavor K} {t : ℕ+}
    (l : Law σ₀ H v t)
    {X : Type} [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  l.μ.avg (fun ω => (l.q ω).price.real L (v.emb σ₀ ∘ T)) - H.ice.real L (σ₀ ∘ T)

end

structure Sky (S : Type) [MetricSpace S] [SMul ℝ S] (σ₀ : Arch K) where
  frost : Frost S ℂ
  law (v : Flavor K) (t : ℕ+) : Law σ₀ frost v t
  cold (t : ℕ+) (ω) {X : Type} [Finite X] (L : Layout S X) (T : X → ℂ) :
    ((law .cold t).q ω).price.real L T = frost.ice.real L T
  pf (t : ℕ+) {X : Type} [Finite X] (L : Layout S X) (T : X → K)
    (hT : ∀ x, IsIntegral ℤ (T x)) (s : Finset (Flavor K)) (hs : Team s) :
    0 ≤ ∑ v ∈ s, (law v t).excess L T

namespace Sky
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {σ₀ : Arch K}
    (A : Sky (Grove E) σ₀)

def Symmetric : Prop :=
  ∀ (v : Flavor K) (t : ℕ+) (ω) {X : Type} [Finite X]
    (L : Layout (Grove E) X) (T)
    (f : E → E), Isometry f →
    ((A.law v t).q ω).price.real (L.map (Grove.over f)) T =
    ((A.law v t).q ω).price.real L T

def Tight : Prop :=
  ∀ (v : Flavor K) (t : ℕ+) (ω) (s : Finset E), s.Nonempty →
    (((A.law v t).q ω).price.pull Grove.base).width s =
      OAI.NumberTheory.HeckeWeil.T.width s + (if v.na then 0 else 1 / (t : ℝ))

end Sky

def Seed : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    Ready E K

def Grow : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (S : Type) [MetricSpace S] [Zero S] [SMul ℝ S], Charts S →
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Ready (Duet S E) K) →
    Ready (Duet S OAI.NumberTheory.EllipticRank.Star.Tripod) K

def Warmup : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (S : Type) [MetricSpace S] [Zero S] [SMul ℝ S], Charts S →
    Ready S K → ∀ σ₀ : Arch K, Nonempty (Sky S σ₀)

def Symmetrize : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K] (σ₀ : Arch K),
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Nonempty (Sky (Grove E) σ₀)) →
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      ∃ A : Sky (Grove E) σ₀, A.Symmetric

def Parity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K] (σ₀ : Arch K)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    (∃ A : Sky (Grove E) σ₀, A.Symmetric) →
    ∃ A : Sky (Grove E) σ₀, A.Symmetric ∧ A.Tight

end OAI.NumberTheory.BSD.RADCOM.TPM
