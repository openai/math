module

public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace
public import OAI.NumberTheory.Langlands.Satake.Cell
public import OAI.NumberTheory.Langlands.IndSpec.ArchIndDefs
public import OAI.NumberTheory.Langlands.ArchBlock
public import OAI.NumberTheory.Langlands.Blocks.Blocks
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Compact dictionary at actual automorphic representations

For checking the statements. The data `A : Atlas F n` satisfying `A.Sound` simply fix
choices / realizations (measures, models of principal series, etc.). May be readily
understood without inspecting those constructions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Carta

open Langlands

open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace

set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev Global := HilbRep (MGL n (Adele F))
abbrev Local {L : Type} [Field L] [NumberField L] (v : Place L) :=
  HilbRep (MGL n v.Comp)

/-- Ordered archimedean parameters, with shape for parabolic induction. -/
structure Shape where
  I : Type
  [fin : Fintype I]
  [ord : LinearOrder I]
  b : I → ArchBlock
  shape : ∑ i, (b i).dim = n
attribute [instance] Shape.fin Shape.ord
variable {n} in
def Shape.labels (s : Shape n) : Multiset ArchBlock := Finset.univ.val.map s.b

structure Atlas where
  degree : Place F → ℕ
  norm : MGL n (Adele F) → ℝ
  single (v : Place F) : MGL n v.Comp → MGL n (Adele F)
  haar : Measure (MGL n (Adele F))
  center : Subgroup (MGL n (Adele F)) -- rational points times split center
  space : Measure (MGL n (Adele F) ⧸ center)
  unip (l r : ℕ) (h : l + r = n) : Subgroup (MGL n (Adele F))

  period (l r) (h : l + r = n) : Measure (unip l r h)
  K (v : Place F) : Subgroup (MGL n v.Comp)
  axis (v : InfinitePlace F) : v.Comp →+* ℂ
  model (v : InfinitePlace F) : Shape n → Local n v.toPlace

variable {F n}

namespace Atlas

variable (A : Atlas F n)
local notation "G" => MGL n (Adele F)

abbrev Space := G ⧸ A.center
def project (g : G) : A.Space := (g⁻¹ : G)

/-- Vanishing constant terms in L² convention. -/
def Cuspidal (f : A.Space → ℂ) : Prop :=
  ∀ (l r : ℕ) (h : l + r = n), 0 < l → 0 < r →
    ∀ᵐ g ∂A.haar, ∫ u, f (A.project ((u : A.unip l r h).val * g)) ∂A.period l r h = 0

/-- Irreducible unitary cusp. Spectral convention: after some imaginary power twist,
embeds in cuspidal L² on the automorphic quotient by the split center. -/
structure Cusp (π : Global F n) : Prop where
  unitary : π.Unitary
  irred : π.Irred
  spectral : ∃ (t : ℝ) (T : π →ₗᵢ[ℂ] Lp ℂ 2 A.space),
    (∀ g v, T (((A.norm g : ℂ) ^ (Complex.I * t)) • π.ρ g v)
      =ᵐ[A.space] fun x => T v (g⁻¹ • x)) ∧
    (∀ v, A.Cuspidal (T v))

/-- Local component, via embedding. -/
structure Component (π : Global F n) (v : Place F) (σ : Local n v) : Prop where
  unitary : σ.Unitary
  irred : σ.Irred

  embeds : ∃ T : σ →ₗᵢ[ℂ] π, ∀ g u, T (σ.ρ g u) = π.ρ (A.single v g) (T u)

def Fixed (v : Place F) (σ : Local n v) (x : σ) : Prop :=
  ∀ k ∈ A.K v, σ.ρ k x = x

def Spherical (v : Place F) (σ : Local n v) : Prop :=
  ∃ x : σ, x ≠ 0 ∧ A.Fixed v σ x

structure Hecke (v : FinPlace F) (σ : Local n v.toPlace) (roots : Multiset ℂ) : Prop where
  spherical : A.Spherical v σ
  card : roots.card = n
  eigen (r : ℕ) : r ≤ n → ∀ x, A.Fixed v σ x →
    ∑ W : Satake.Cell n v.Comp r, σ.ρ W.rep x =
      ((Real.sqrt v.q : ℂ) ^ (r * (n - r)) * roots.esymm r) • x

def SatakeMatch (π : Global F n) (v : FinPlace F) (roots : Multiset ℂ) : Prop :=
  ∃ σ, A.Component π v σ ∧ A.Hecke v σ roots

def Valid (v : InfinitePlace F) (s : Shape n) : Prop :=
  ∀ i, (s.b i).degree = A.degree v ∧ (s.b i).Unitary

def ArchMatch (π : Global F n) (v : InfinitePlace F) (s : Shape n) : Prop :=
  A.Valid v s ∧ A.Component π v (A.model v s)

/-! ### Spelling out the meaning of all data -/

def projectMatrix (v : Place F) : G →* MGL n v.Comp :=
  MGL.map (Adele.eval v).toRingHom

abbrev rational : MGL n F →* G := MGL.map (algebraMap F (Adele F))


def localNorm (v : Place F) {m : ℕ} (g : MGL m v.Comp) : ℝ :=
  ‖g.val.det‖ ^ A.degree v

/-- Field facts on display so that construction of completion needn't be checked. -/
structure Fields : Prop where
  dense (v : Place F) : DenseRange (algebraMap F v.Comp)
  norm (v : Place F) (x : F) : ‖algebraMap F v.Comp x‖ = v.abv x
  ring (v : FinPlace F) (x : v.Comp) : x ∈ v.toPlace.ring ↔ ‖x‖ ≤ 1
  diagonal (x : F) (v : Place F) : algebraMap F (Adele F) x v = algebraMap F v.Comp x
  degree_pos (v : Place F) : 0 < A.degree v
  uniformizer (v : FinPlace F) : ∃ ϖ : v.Comp, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧
    ‖ϖ‖ ^ A.degree v = (v.q : ℝ)⁻¹ ∧ ∀ y : v.Comp, ‖y‖ < 1 → ‖y‖ ≤ ‖ϖ‖
  axis (v : InfinitePlace F) : Isometry (A.axis v)
  range (v : InfinitePlace F) :
    (A.degree v = 1 ∧ Set.range (A.axis v) = Set.range Complex.ofReal) ∨
    (A.degree v = 2 ∧ Function.Surjective (A.axis v))

structure Charts : Prop where
  total (g : G) :
    (Function.mulSupport fun v => A.localNorm v (projectMatrix v g)).Finite ∧
    A.norm g = ∏ᶠ v, A.localNorm v (projectMatrix v g)
  single (v : Place F) (g : MGL n v.Comp) :
    projectMatrix v (A.single v g) = g ∧
    ∀ w, w ≠ v → projectMatrix w (A.single v g) = 1
  integral (v : FinPlace F) (k : MGL n v.Comp) :
    k ∈ A.K v ↔ (∀ i j, ‖k i j‖ ≤ 1) ∧ ∀ i j, ‖(k⁻¹) i j‖ ≤ 1
  lattice (v : FinPlace F) {r : ℕ} (W : Satake.Cell n v.Comp r) :
    Satake.colLattice W.rep = W.lattice
  archK (v : InfinitePlace F) (k : MGL n v.Comp) :
    k ∈ A.K v ↔ ∀ x : Fin n → v.Comp,
      Real.sqrt (∑ i, ‖(x ᵥ* k.val) i‖ ^ 2) = Real.sqrt (∑ i, ‖x i‖ ^ 2)
  compact (v : Place F) : IsCompact (A.K v : Set (MGL n v.Comp))

def Scalar (g : G) (a : ℝ) : Prop :=
  (∀ v : FinPlace F, projectMatrix v g = 1) ∧
  (∀ (v : InfinitePlace F) i j,
    A.axis v ((projectMatrix v g) i j) = if i = j then a else 0)

structure QuotientModel : Prop where
  borel : BorelSpace G
  haar : A.haar.IsHaarMeasure
  split (a : ℝ) : 0 < a → ∃ z, A.Scalar z a
  center (g : G) :
    g ∈ A.center ↔ ∃ γ z a, 0 < a ∧ A.Scalar z a ∧ g = rational γ * z
  closed : IsClosed (A.center : Set G)
  quotientBorel : BorelSpace A.Space
  invariant (g : G) : MeasurePreserving (g • ·) A.space A.space
  finite : IsFiniteMeasure A.space
  nonzero : A.space ≠ 0


structure Periods : Prop where
  unip (l r : ℕ) (h : l + r = n) (g : G) :
    g ∈ A.unip l r h ↔ ∀ i j : Fin n, (l ≤ i.val ∨ j.val < l) →
      g.val i j = if i = j then 1 else 0
  prob (l r : ℕ) (h : l + r = n) : IsProbabilityMeasure (A.period l r h)
  -- invariant measure once passing to the quotient
  period (l r : ℕ) (h : l + r = n) (p : A.unip l r h → ENNReal) (hp : Measurable p)
      (inv : ∀ x : A.unip l r h, x.val ∈ rational.range → ∀ y, p (x * y) = p y)
      (u : A.unip l r h) :
    ∫⁻ y, p (y * u) ∂A.period l r h = ∫⁻ y, p y ∂A.period l r h
  regular (w : Lp ℂ 2 A.space) (f : A.Space → ℂ) (hf : Measurable f)
      (e : w =ᵐ[A.space] f) :
    (A.Cuspidal f ↔ A.Cuspidal w) ∧
    ∀ l r (h : l + r = n), ∀ᵐ g ∂A.haar,
      Integrable (fun u : A.unip l r h => f (A.project (u.val * g))) (A.period l r h)


/-! Compact picture of (normalized) induction: `IndSpec.CompactModel` in `IndSpec.ArchIndDefs`
is precisely completion of continuous sections with prescribed transformation law,
norm from averaging over K, and action by right translation. -/

variable {I : Type} [Fintype I] [LinearOrder I]
variable (v : Place F) (s : Blocks n I)

def delta (g : ∀ i, MGL (s.size i) v.Comp) : ℝ :=
  ∏ i, ∏ j with i < j,
    A.localNorm v (g i) ^ s.size j / A.localNorm v (g j) ^ s.size i

/-- Inducing from lower standard parabolic. -/
structure Parabolic (P : Subgroup (MGL n v.Comp))
    (spec : IndSpec (MGL n v.Comp) P (∀ i, MGL (s.size i) v.Comp)) : Prop where
  mem (g) : g ∈ P ↔ ∀ i j, i < j → ∀ x y, g.val (s.coord i x) (s.coord j y) = 0
  compact : spec.K = A.K v
  emb : spec.emb = P.subtype
  proj (p : P) (i x y) : (spec.proj p i).val x y = p.val.val (s.coord i x) (s.coord i y)
  half (p : P) : spec.half p = (Real.sqrt (A.delta v s (spec.proj p)))⁻¹
  mean : ∃ μ : Measure spec.K, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
    ∀ f, spec.kMean f = ∫ k, f k.val ∂μ


def IsExternal (σ : ∀ i, Local (s.size i) v)
    (τ : HilbRep (∀ i, MGL (s.size i) v.Comp)) : Prop :=
  τ.Unitary ∧
  ∃ pure : (∀ i, σ i) → τ,
    Dense (Submodule.span ℂ (Set.range pure) : Set τ) ∧
    (∀ x y, ⟪pure x, pure y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) ∧
    (∀ g x, τ.ρ g (pure x) = pure fun i => (σ i).ρ (g i) (x i))

def Induced (σ : ∀ i, Local (s.size i) v) (π : Local n v) : Prop :=
  ∃ P spec, A.Parabolic v s P spec ∧
    ∃ τ, IsExternal v s σ τ ∧ ∃ j, spec.CompactModel τ π j

variable (w : InfinitePlace F)

/-- Coefficient for inducing block. Square root in plane case automatically gives zero
on the other component. -/
def bare : (b : ArchBlock) → MGL b.dim w.Comp → ℂ
  | .real e _, g => (A.axis w g.val.det / ‖g.val.det‖) ^ e.val
  | .complex m _, g => (A.axis w g.val.det / ‖g.val.det‖) ^ m
  | .plane k _, g =>
    let entry : Fin 2 → Fin 2 → ℂ := fun i j => A.axis w (g.val i j)
    ((2 * (Real.sqrt (A.axis w g.val.det).re : ℂ)) /
      (entry 0 0 + entry 1 1 + Complex.I * (entry 1 0 - entry 0 1))) ^ (k.val + 1)

structure Block (b : ArchBlock) (σ : Local b.dim w.toPlace) : Prop where
  unitary : σ.Unitary
  irred : σ.Irred

  coefficient : (fun g => (A.localNorm w g : ℂ) ^ b.exponent * A.bare w b g) ∈ σ.diagonal

structure Series : Prop where
  model (w : InfinitePlace F) (s : Shape n) : A.Valid w s →
    (A.model w s).Unitary ∧ (A.model w s).Irred ∧
    ∃ σ : ∀ i, Local (s.b i).dim w.toPlace,
      (∀ i, A.Block w (s.b i) (σ i)) ∧
      A.Induced w ⟨_, s.shape⟩ σ (A.model w s)
  unique_labels (w : InfinitePlace F) (s t : Shape n) :
    A.Valid w s → A.Valid w t →
    ((A.model w s).IsIso (A.model w t) ↔ s.labels = t.labels)

/-- Soundness checks. -/
structure Sound : Prop where
  fields : A.Fields
  charts : A.Charts
  quotient : A.QuotientModel
  periods : A.Periods
  series : A.Series


/-- Spherical and archimedean Ramanujan for π, and well-definedness. -/
structure Regular (π : Global F n) : Prop where
  components (v : Place F) : ∃ τ, ∀ σ, A.Component π v σ ↔ σ.IsIso τ
  cofinite : ∀ᶠ v in cofinite, ∃ r, A.SatakeMatch π v r
  eigen (v : FinPlace F) (σ) : A.Component π v σ → A.Spherical v σ →
    ∃ r : Multiset ℂ, (∀ z ∈ r, ‖z‖ = 1) ∧ (∀ s, A.Hecke v σ s ↔ s = r) ∧
    (∀ s, A.SatakeMatch π v s ↔ s = r)
  infinity (v : InfinitePlace F) : ∃ s, A.ArchMatch π v s

structure Charter : Prop extends A.Sound where
  cusp (π) : A.Cusp π → ∀ σ : Global F n, σ.IsIso π → A.Cusp σ
  regular (π) : A.Cusp π → A.Regular π

end Atlas

end OAI.NumberTheory.Langlands.Carta
