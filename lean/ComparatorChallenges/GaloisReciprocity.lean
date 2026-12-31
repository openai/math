module

public import Mathlib

/-! # Galois reciprocity for general linear groups -/

@[expose] public noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix InnerProductSpace

namespace OAI.NumberTheory.Langlands

/-- Finite places of a number field. Write `FinPlace` for dot notation. -/
abbrev FinPlace (K : Type) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K)

/-- All places of a number field. -/
inductive Place (K : Type) [Field K] [NumberField K] where
  | finite (v : FinPlace K)
  | infinite (v : InfinitePlace K)

variable {K : Type} [Field K] [NumberField K]

instance : Coe (FinPlace K) (Place K) := ⟨.finite⟩

instance : Coe (InfinitePlace K) (Place K) := ⟨.infinite⟩

/-- A finite place viewed as a place. -/
abbrev FinPlace.toPlace (v : FinPlace K) : Place K := v

noncomputable def FinPlace.q (v : FinPlace K) : ℕ := Ideal.absNorm v.asIdeal

abbrev MGL (n : ℕ) (R : Type) [Semiring R] := GL (Fin n) R

def integers (L : Type) [NormedField L] [IsUltrametricDist L] : ValuationSubring L :=
  NormedField.valuation.valuationSubring

abbrev resField (L : Type) [NormedField L] [IsUltrametricDist L] :=
  ResidueField (integers L)

namespace Satake

/-- Indexing type for the r-th minuscule Hecke operator. -/
structure Cell (n : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (r : ℕ) where
  sub : Submodule (resField K) (Fin n → resField K)
  rk : Module.finrank (resField K) sub + r = n

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℕ}

/-- Column lattice of an invertible matrix. -/
def colLattice (g : MGL n K) : Set (Fin n → K) :=
  Set.range fun v : Fin n → integers K => g.val *ᵥ fun i => (v i : K)

/-- Lattice defined by a residue subspace. -/
def Cell.lattice (W : Cell n K r) : Set (Fin n → K) :=
  (fun v : Fin n → integers K => fun i => (v i : K)) ''
    {v | (fun i => residue (integers K) (v i)) ∈ W.sub}

open Classical in
/-- A coset representative, chosen to have column lattice `W.lattice` if possible. -/
def Cell.rep (W : Cell n K r) : MGL n K :=
  if h : ∃ g, colLattice g = W.lattice then h.choose else 1

end Satake

universe u

/-- A representation of a topological group on a Hilbert space, with continuous orbit
maps. For locally compact groups (or unitary representations) this implies joint
continuity. -/
structure HilbRep (G : Type*) [Group G] [TopologicalSpace G] where
  V : Type
  [normed : NormedAddCommGroup V]
  [ips : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  ρ : G →* V →L[ℂ] V
  continuous_ρ (x : V) : Continuous fun g => ρ g x

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace HilbRep

attribute [instance] normed ips complete

instance : CoeSort (HilbRep G) Type := ⟨V⟩

attribute [coe] V

variable (π σ : HilbRep G)

/-- The norm on the representation space is invariant. -/
def Unitary : Prop :=
  ∀ (g : G) (x : π), ‖π.ρ g x‖ = ‖x‖

/-- Stability of a subspace (not necessarily closed). -/
def Stable (S : Submodule ℂ π) : Prop :=
  ∀ (g : G) {x : π}, x ∈ S → π.ρ g x ∈ S

/-- Topologically irreducible. -/
def Irred : Prop :=
  Nontrivial π ∧
    ∀ (S : Submodule ℂ π), IsClosed (S : Set π) → π.Stable S → S = ⊥ ∨ S = ⊤

/-- Equivariance. Unbundled, so it can be used e.g. on a CLM or a linear isometry. -/
def Intertwines (f : π → σ) : Prop :=
  ∀ (g : G) (x : π), f (π.ρ g x) = σ.ρ g (f x)

/-- The representations are isometrically equivalent. -/
def IsIso : Prop :=
  ∃ e : π ≃ₗᵢ[ℂ] σ, π.Intertwines σ e

attribute [-instance] CStarModule.toInner in
/-- The set of diagonal matrix coefficients. -/
def diagonal : Set (G → ℂ) :=
  Set.range (fun x : π => fun g => ⟪x, π.ρ g x⟫_ℂ)

end HilbRep

end OAI.NumberTheory.Langlands

namespace OAI.MeasureTheory.Langlands

instance instMeasurableSpaceMatrix {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))

end OAI.MeasureTheory.Langlands

namespace OAI.NumberTheory.Langlands

open scoped InnerProductSpace
open _root_.MeasureTheory

/-- Archimedean parameter block. -/
inductive ArchBlock where
| real (e : Fin 2) (s : ℂ)
| plane (k : ℕ+) (s : ℂ)
| complex (m : ℤ) (s : ℂ)

namespace ArchBlock

/-- Degree over ℝ (the place at which the block is used must have this degree). -/
def degree : ArchBlock → ℕ
  | real .. => 1
  | plane .. => 1
  | complex .. => 2

/-- Dimension of the block. -/
def dim : ArchBlock → ℕ
  | real .. => 1
  | plane .. => 2
  | complex .. => 1

/-- Exponent of normalized modulus. -/
def exponent : ArchBlock → ℂ
  | real _ s | plane _ s | complex _ s => s

/-- Unitarity. -/
def Unitary (b : ArchBlock) : Prop := b.exponent.re = 0

/-- Twist by exponent. -/
def twist (b : ArchBlock) (t : ℂ) : ArchBlock :=
  match b with
  | real e s => real e (s + t)
  | plane k s => plane k (s + t)
  | complex m s => complex m (s + t)

/-- Characters on ℂˣ after restriction (angular weight, modulus exponent). -/
def weights : ArchBlock → Multiset (ℤ × ℂ)
  | real _ s => {(0, s)}
  | plane k s => {((k.val : ℤ), s), (-(k.val : ℤ), s)}
  | complex m s => {(m, s)}

end ArchBlock

namespace Carta

variable (n : ℕ)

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

end Carta

structure Blocks (n : ℕ) (ι : Type) [Fintype ι] [LinearOrder ι] where
  size : ι → ℕ
  total : ∑ i, size i = n

namespace Blocks

variable {n : ℕ} {ι : Type}

section Coordinate

variable [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
/-- Offset of block `i`. -/
def offset (i : ι) : ℕ := ∑ j, if j < i then s.size j else 0

end Coordinate

end Blocks

end OAI.NumberTheory.Langlands

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory

class AEMeasurableLeftTranslations {G : Type*} [MeasurableSpace G] [Mul G] (μ : Measure G) : Prop where
  aemeasurable (g : G) : AEMeasurable (g * ·) μ

end OAI.MeasureTheory.Langlands

namespace OAI.NumberTheory.Langlands

open scoped InnerProductSpace
open _root_.MeasureTheory

structure IndSpec (G P M : Type) [Group G] [Group P] [Group M] where
  K : Subgroup G
  emb : P →* G
  proj : P →* M
  half : P →* ℝ

namespace IndSpec

attribute [-instance] CStarModule.toInner CommCStarAlgebra.toNormedCommRing

open MeasureTheory.Langlands

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] (s : IndSpec G P M)

open Classical in
/-- Average on `K` with probability Haar measure (in the compact
second-countable topological group case). The a.e. condition expresses left
invariance on a general σ-algebra as in `invariant_mapOrZero_iff`. -/
def kMean (f : G → ℂ) : ℂ :=
  letI := borel s.K
  if h : ∃ μ : Measure s.K, (μ.IsMulLeftInvariant ∧ AEMeasurableLeftTranslations μ) ∧
      IsProbabilityMeasure μ then
    ∫ k : s.K, f k ∂h.choose
  else 0

variable (τ : HilbRep M)

omit [TopologicalSpace G] in
/-- Transformation law of a section. -/
def Transforms (f : G → τ) : Prop :=
  ∀ (p : P) (g : G), f (s.emb p * g) = (s.half p : ℂ) • τ.ρ (s.proj p) (f g)

/-- Continuous sections in the induced representation. -/
def sections : Submodule ℂ (G → τ) where
  carrier := {f | Continuous f ∧ s.Transforms τ f}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.add hg, fun p x => ?_⟩
    rw [Pi.add_apply, hf', hg', Pi.add_apply, map_add, smul_add]
  zero_mem' := by
    refine ⟨continuous_const, fun p x => ?_⟩
    simp only [Pi.zero_apply, map_zero, smul_zero]
  smul_mem' := by
    rintro z f ⟨hf, hf'⟩
    refine ⟨continuous_const.smul hf, fun p x => ?_⟩
    rw [Pi.smul_apply, hf', Pi.smul_apply, map_smul, smul_comm]

/-- Compact-model property. `π` with `j` is obtained by completion
for the indicated inner product and the action extends right translation. -/
structure CompactModel (π : HilbRep G) (j : s.sections τ →ₗ[ℂ] π) : Prop where
  dense : DenseRange j
  inner_eq (f f') :
    ⟪j f, j f'⟫_ℂ = s.kMean (fun g => ⟪f.val g, f'.val g⟫_ℂ)
  action (g : G) (f f' : s.sections τ) (e : ∀ x, f'.val x = f.val (x * g)) :
    π.ρ g (j f) = j f'

end IndSpec

variable {K : Type} [Field K] [NumberField K]

namespace FinPlace

attribute [-instance] IsAffineAddMonoid.toFG in
local instance (v : FinPlace K) : Finite (𝓞 K ⧸ v.asIdeal) :=
  (Ideal.absNorm_ne_zero_iff _).mp (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)

noncomputable def p (v : FinPlace K) : Nat.Primes :=
  ⟨ringChar (𝓞 K ⧸ v.asIdeal), CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) _⟩

end FinPlace

universe u

/-- A (small) finite-dimensional representation. -/
structure FRep (k : Type) (G : Type u) [Field k] [Group G] where
  /-- Underlying vector space. -/
  V : Type
  [add : AddCommGroup V]
  [module' : Module k V]
  [finite : FiniteDimensional k V]
  /-- The action. -/
  ρ : Representation k G V

namespace FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

attribute [instance] add module' finite

instance : CoeSort (FRep k G) Type := ⟨V⟩

attribute [coe] V

/-- Bundle a representation. -/
abbrev of {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) : FRep k G :=
  ⟨W, ρ⟩

/-- Dimension. -/
def dim : ℕ := Module.finrank k X

/-- Subrepresentations. -/
abbrev Subrep := Subrepresentation X.ρ

/-- Irreducible. Defeq `Representation.IsIrreducible`. -/
def Simple : Prop := IsSimpleOrder X.Subrep

/-- Continuous representation, tested on all scalar matrix coefficients. -/
def IsContinuous [TopologicalSpace k] [TopologicalSpace G] : Prop :=
  ∀ (x : X) (f : X →ₗ[k] k), Continuous (fun g : G => f (X.ρ g x))

/-- Restriction/pullback. -/
@[instance_reducible]
def comp (f : H →* G) : FRep k H := of (X.ρ.comp f)

/-- An intertwining linear equivalence. -/
abbrev Equiv := X.ρ.Equiv Y.ρ

/-- Isomorphic. -/
def Iso : Prop := Nonempty (X.Equiv Y)

end FRep

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Challenges

open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace _root_.RestrictedProduct

variable (F : Type) [Field F] [NumberField F]

/-- Completions with their dense embeddings. At a finite place the norm induces
the adic valuation. Its normalization in the idèle norm is fixed below. -/
structure Completions where
  K : Place F → Type
  [field (v : Place F) : NontriviallyNormedField (K v)]
  [complete (v : Place F) : CompleteSpace (K v)]
  [ultra (v : FinPlace F) : IsUltrametricDist (K v.toPlace)]
  emb (v : Place F) : F →+* K v
  dense (v : Place F) : DenseRange (emb v)
  finiteNorm (v : FinPlace F) : ∃ (b : NNReal) (hb : 1 < b),
    ∀ x : F, ‖emb v x‖ = v.adicAbv hb x
  archNorm (v : InfinitePlace F) (x : F) : ‖emb v x‖ = v x
  [cells (v : FinPlace F) (n r : ℕ) : Finite (Satake.Cell n (K v.toPlace) r)]

attribute [instance] Completions.field Completions.complete Completions.ultra Completions.cells

variable {F} (C : Completions F) (n : ℕ)

instance (v : Place F) : MeasurableSpace (C.K v) := borel _

instance (v : FinPlace F) (r : ℕ) : Fintype (Satake.Cell n (C.K v.toPlace) r) :=
  Fintype.ofFinite _

def Completions.ring (v : Place F) : Subring (C.K v) :=
  match v with
  | .finite u => (integers (C.K u.toPlace)).toSubring
  | .infinite _ => ⊤

abbrev Adeles := Πʳ v : Place F, [C.K v, C.ring v]

instance : MeasurableSpace (Adeles C) := borel _

abbrev Global := HilbRep (MGL n (Adeles C))
abbrev Local (v : Place F) := HilbRep (MGL n (C.K v))

/-- Choices of quotient, Haar measures, and local inclusions for GL(n). -/
structure Atlas where
  diag : F →+* Adeles C
  degree : Place F → ℕ
  norm : MGL n (Adeles C) → ℝ
  single (v : Place F) : MGL n (C.K v) → MGL n (Adeles C)
  haar : Measure (MGL n (Adeles C))
  center : Subgroup (MGL n (Adeles C)) -- rational points times split center
  space : Measure (MGL n (Adeles C) ⧸ center)
  unip (l r : ℕ) (h : l + r = n) : Subgroup (MGL n (Adeles C))

  period (l r) (h : l + r = n) : Measure (unip l r h)
  K (v : Place F) : Subgroup (MGL n (C.K v))
  axis (v : InfinitePlace F) : (C.K v) →+* ℂ

variable {C n}

namespace Atlas

variable (A : Atlas C n)
local notation "G" => MGL n (Adeles C)

abbrev Space := G ⧸ A.center
def project (g : G) : A.Space := (g⁻¹ : G)

/-- Vanishing constant terms in L² convention. -/
def Cuspidal (f : A.Space → ℂ) : Prop :=
  ∀ (l r : ℕ) (h : l + r = n), 0 < l → 0 < r →
    ∀ᵐ g ∂A.haar, ∫ u, f (A.project ((u : A.unip l r h).val * g)) ∂A.period l r h = 0

/-- Irreducible unitary cusp. Spectral convention: after some imaginary power twist,
embeds in cuspidal L² on the automorphic quotient by the split center. -/
structure Cusp (π : Global C n) : Prop where
  unitary : π.Unitary
  irred : π.Irred
  spectral : ∃ (t : ℝ) (T : π →ₗᵢ[ℂ] Lp ℂ 2 A.space),
    (∀ g v, T (((A.norm g : ℂ) ^ (Complex.I * t)) • π.ρ g v)
      =ᵐ[A.space] fun x => T v (g⁻¹ • x)) ∧
    (∀ v, A.Cuspidal (T v))

/-- Local component, via embedding. -/
structure Component (π : Global C n) (v : Place F) (σ : Local C n v) : Prop where
  unitary : σ.Unitary
  irred : σ.Irred

  embeds : ∃ T : σ →ₗᵢ[ℂ] π, ∀ g u, T (σ.ρ g u) = π.ρ (A.single v g) (T u)

def Fixed (v : Place F) (σ : Local C n v) (x : σ) : Prop :=
  ∀ k ∈ A.K v, σ.ρ k x = x

def Spherical (v : Place F) (σ : Local C n v) : Prop :=
  ∃ x : σ, x ≠ 0 ∧ A.Fixed v σ x

structure Hecke (v : FinPlace F) (σ : Local C n v.toPlace) (roots : Multiset ℂ) : Prop where
  spherical : A.Spherical v σ
  card : roots.card = n
  eigen (r : ℕ) : r ≤ n → ∀ x, A.Fixed v σ x →
    ∑ W : Satake.Cell n (C.K v.toPlace) r, σ.ρ W.rep x =
      ((Real.sqrt v.q : ℂ) ^ (r * (n - r)) * roots.esymm r) • x

def SatakeMatch (π : Global C n) (v : FinPlace F) (roots : Multiset ℂ) : Prop :=
  ∃ σ, A.Component π v σ ∧ A.Hecke v σ roots

def projectMatrix (C : Completions F) (v : Place F) : MGL n (Adeles C) →* MGL n (C.K v) :=
  Matrix.GeneralLinearGroup.map (_root_.RestrictedProduct.evalRingHom _ v)

abbrev rational : MGL n F →* G := Matrix.GeneralLinearGroup.map A.diag

def localNorm (v : Place F) {m : ℕ} (g : MGL m (C.K v)) : ℝ :=
  ‖g.val.det‖ ^ A.degree v

/-- Field facts on display so that construction of completion needn't be checked. -/

def Scalar (g : G) (a : ℝ) : Prop :=
  (∀ v : FinPlace F, projectMatrix C v g = 1) ∧
  (∀ (v : InfinitePlace F) i j,
    A.axis v ((projectMatrix C v g) i j) = if i = j then a else 0)

/-- These conditions determine the adèlic quotient and its constant terms.
They are part of the conclusion. -/
structure Sound : Prop where
  diagonal (x : F) (v : Place F) : A.diag x v = C.emb v x
  degree_pos (v : Place F) : 0 < A.degree v
  uniformizer (v : FinPlace F) : ∃ ϖ : (C.K v), 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧
    ‖ϖ‖ ^ A.degree v = (v.q : ℝ)⁻¹ ∧ ∀ y : (C.K v), ‖y‖ < 1 → ‖y‖ ≤ ‖ϖ‖
  axis (v : InfinitePlace F) : Isometry (A.axis v)
  range (v : InfinitePlace F) :
    (A.degree v = 1 ∧ Set.range (A.axis v) = Set.range Complex.ofReal) ∨
    (A.degree v = 2 ∧ Function.Surjective (A.axis v))

  total (g : G) :
    (Function.mulSupport fun v => A.localNorm v (projectMatrix C v g)).Finite ∧
    A.norm g = ∏ᶠ v, A.localNorm v (projectMatrix C v g)
  single (v : Place F) (g : MGL n (C.K v)) :
    projectMatrix C v (A.single v g) = g ∧
    ∀ w, w ≠ v → projectMatrix C w (A.single v g) = 1
  integral (v : FinPlace F) (k : MGL n (C.K v)) :
    k ∈ A.K v ↔ (∀ i j, ‖k i j‖ ≤ 1) ∧ ∀ i j, ‖(k⁻¹) i j‖ ≤ 1
  lattice (v : FinPlace F) {r : ℕ} (W : Satake.Cell n (C.K v.toPlace) r) :
    Satake.colLattice W.rep = W.lattice
  archK (v : InfinitePlace F) (k : MGL n (C.K v)) :
    k ∈ A.K v ↔ ∀ x : Fin n → (C.K v),
      Real.sqrt (∑ i, ‖(x ᵥ* k.val) i‖ ^ 2) = Real.sqrt (∑ i, ‖x i‖ ^ 2)
  compact (v : Place F) : IsCompact (A.K v : Set (MGL n (C.K v)))

  borel : BorelSpace G
  haar : A.haar.IsHaarMeasure
  split (a : ℝ) : 0 < a → ∃ z, A.Scalar z a
  center (g : G) :
    g ∈ A.center ↔ ∃ γ z a, 0 < a ∧ A.Scalar z a ∧ g = A.rational γ * z
  closed : IsClosed (A.center : Set G)
  quotientBorel : BorelSpace A.Space
  invariant (g : G) : MeasurePreserving (g • ·) A.space A.space
  finite : IsFiniteMeasure A.space
  nonzero : A.space ≠ 0

  unip (l r : ℕ) (h : l + r = n) (g : G) :
    g ∈ A.unip l r h ↔ ∀ i j : Fin n, (l ≤ i.val ∨ j.val < l) →
      g.val i j = if i = j then 1 else 0
  prob (l r : ℕ) (h : l + r = n) : IsProbabilityMeasure (A.period l r h)
  -- invariant measure once passing to the quotient
  period (l r : ℕ) (h : l + r = n) (p : A.unip l r h → ENNReal) (hp : Measurable p)
      (inv : ∀ x : A.unip l r h, x.val ∈ A.rational.range → ∀ y, p (x * y) = p y)
      (u : A.unip l r h) :
    ∫⁻ y, p (y * u) ∂A.period l r h = ∫⁻ y, p y ∂A.period l r h
  regular (w : Lp ℂ 2 A.space) (f : A.Space → ℂ) (hf : Measurable f)
      (e : w =ᵐ[A.space] f) :
    (A.Cuspidal f ↔ A.Cuspidal w) ∧
    ∀ l r (h : l + r = n), ∀ᵐ g ∂A.haar,
      Integrable (fun u : A.unip l r h => f (A.project (u.val * g))) (A.period l r h)

end Atlas

end OAI.NumberTheory.Langlands.Challenges

namespace OAI.NumberTheory.Langlands.Challenges.GaloisTheory

open Function Filter _root_.Topology _root_.NumberField
open scoped TensorProduct

/-- Algebraic closures with extensions of the norms of complete local fields.
The theorem supplies these choices. -/
class Closures where
  Ω (K : Type) [Field K] : Type
  [field (K : Type) [Field K] : Field (Ω K)]
  [alg (K : Type) [Field K] : Algebra K (Ω K)]
  [closed (K : Type) [Field K] : IsAlgClosure K (Ω K)]
  norm (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] :
    { w : AbsoluteValue (Ω K) ℝ // ∀ x, w (algebraMap K _ x) = ‖x‖ }

attribute [instance_reducible] Closures.field Closures.alg
attribute [instance] Closures.field Closures.alg Closures.closed

section
variable [Ω : Closures]

abbrev Closure (K : Type) [Field K] := Ω.Ω K
abbrev Galois (K : Type) [Field K] := Gal(Closure K/K)

instance (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] :
    NormedField (Closure K) := (Ω.norm K).1.toNormedField

instance (K : Type) [Field K] [CharZero K] : CharZero (Closure K) :=
  charZero_of_injective_algebraMap (algebraMap K (Closure K)).injective

abbrev Coeff (p : ℕ) [Fact p.Prime] := Closure ℚ_[p]
abbrev Gp (p : ℕ) [Fact p.Prime] := Galois ℚ_[p]

section
/-- Data of de Rham (B) and semistable (S) period rings. -/
structure Beaker (p : ℕ) [Fact p.Prime] where
  B : Type
  [field : Field B]
  [algebra : Algebra ℚ_[p] B]
  plus : Subalgebra ℚ_[p] B
  t : B
  const : Coeff p →ₐ[ℚ_[p]] B
  gal : Gp p →* (B →ₐ[ℚ_[p]] B)
  S : Type
  [ring : CommRing S]
  [base : Algebra ℚ_[p] S]
  inc : S →ₐ[ℚ_[p]] B
  φ : S →ₐ[ℚ_[p]] S
  N : S →ₗ[ℚ_[p]] S
  act : Gp p →* (S →ₐ[ℚ_[p]] S)

attribute [instance] Beaker.field Beaker.algebra Beaker.ring Beaker.base

variable {F : Type} [Field F] [NumberField F]

/-- Data of a completion, a localization embedding and
the Weil group (degrees for arithmetic Frobenius). -/
structure Site (v : FinPlace F) where
  K : Type
  [field : NontriviallyNormedField K]
  [ultra : IsUltrametricDist K]
  [complete : CompleteSpace K]
  inc : F →+* K
  bar : Closure F →+* Closure K
  gal : Galois K →* Galois F
  W : Type
  [group : Group W]
  send : W →* Galois K
  deg : W → ℤ
  frob : W

attribute [instance] Site.field Site.ultra Site.complete Site.group

end

structure Pair (k W : Type) [Field k] [Group W] where
  r : FRep k W
  N : Module.End k r

abbrev GaloisRep (p : ℕ) [Fact p.Prime] (K : Type) [Field K] :=
  FRep (Coeff p) (Galois K)

structure Vista (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [NumberField F] {v : FinPlace F} (s : Site v) where
  good : GaloisRep p s.K → Prop

  wd : GaloisRep p s.K → Pair (Coeff p) s.W

section
variable {p : ℕ} [Fact p.Prime]

/-- Ingredients. -/
structure Recipe (b : Beaker p) where
  C : Type
  [field : NormedField C]
  [complete : CompleteSpace C]
  incl : Coeff p →+* C
  T : Type
  [tilt : CommRing T]
  val : T → ℕ → C
  ε : T
  flat : T
  ξ : WittVector p T
  Q : Type
  [laurent : CommRing Q]
  [awayAlg : Algebra (WittVector p T) Q]
  [away : IsLocalization.Away (p : WittVector p T) Q]
  F : Q →+* Q
  pd : Subring Q
  D : Type
  [plus : CommRing D]
  [base : Algebra ℚ_[p] D]
  θ : D →+* C
  t : D
  w : Q →+* D
  inB : D →ₐ[ℚ_[p]] b.B
  cris : Subalgebra ℚ_[p] b.B
  poly : Polynomial cris ≃+* b.S

attribute [instance] Recipe.field Recipe.complete Recipe.tilt Recipe.laurent
  Recipe.awayAlg Recipe.away Recipe.plus Recipe.base

namespace Recipe

variable {b : Beaker p} (r : Recipe b)

abbrev up := algebraMap (WittVector p r.T) r.Q
abbrev ofW := r.w.comp r.up
abbrev teich (x : r.T) := r.ofW (WittVector.teichmuller p x)

def Log (x z : r.D) : Prop :=
  ∀ n : ℕ, r.t ^ n ∣ z - ∑ i ∈ Finset.range n,
    -(Ring.inverse ((i+1 : ℕ) : r.D) * (1 - x) ^ (i+1))

structure DeRham : Prop where
  iso : Isometry r.incl
  dense : DenseRange r.incl

  -- T = tilt integers.
  inj : Injective r.val
  sequences (a) : a ∈ Set.range r.val ↔ ‖a 0‖ ≤ 1 ∧ ∀ i, a (i+1) ^ p = a i
  mul (x y n) : r.val (x * y) n = r.val x n * r.val y n
  add (x y n) :
    Tendsto (fun i => (r.val x (n+i) + r.val y (n+i)) ^ (p ^ i))
      atTop (𝓝 (r.val (x+y) n))
  primitive (i) : IsPrimitiveRoot (r.val r.ε i) (p ^ i)
  flat : r.val r.flat 0 = p

  -- Ainf, Q → D. Quotients Q/ξⁿ ≅ D/tⁿ.
  ainf : Injective r.ofW
  sharp (x) : r.θ (r.teich x) = r.val x 0
  integral (a) : ‖r.θ (r.ofW a)‖ ≤ 1
  kernel (a) : r.θ (r.ofW a) = 0 ↔ r.ξ ∣ a
  scalar : ∃ f : ℤ_[p] →+* WittVector p r.T,
    ∀ z, r.ofW (f z) = algebraMap ℚ_[p] r.D z
  adic (n : ℕ) (a) :
    r.t ^ n ∣ r.w a ↔ r.up r.ξ ^ n ∣ a
  approx (n : ℕ) (x) : ∃ a, r.t ^ n ∣ x - r.w a

  residue : Surjective r.θ
  uniformizer (x) : r.θ x = 0 ↔ r.t ∣ x
  complete (a : ℕ → r.D) :
    (∀ n m, n ≤ m → r.t ^ n ∣ a m - a n) → ∃! x, ∀ n : ℕ, r.t ^ n ∣ x - a n
  denom (n : ℕ) : IsUnit ((n+1 : ℕ) : r.D)
  log : r.Log (r.teich r.ε) r.t
  plus : r.inB.range = b.plus
  include_inj : Injective r.inB
  frac (x) : ∃ a b', b' ≠ 0 ∧ x * r.inB b' = r.inB a
  t : r.inB r.t = b.t
  t_ne : b.t ≠ 0
  const (z) : ∃ x, r.inB x = b.const z ∧ r.θ x = r.incl z

  stable (g x) : x ∈ b.plus → b.gal g x ∈ b.plus
  galois (g) : ∃ c : r.C →+* r.C, ∃ h : r.T →+* r.T,
    Continuous c ∧ (∀ z, c (r.incl z) = r.incl (g z)) ∧
    (∀ x i, r.val (h x) i = c (r.val x i)) ∧
    ∀ a, b.gal g (r.inB (r.ofW a)) = r.inB (r.ofW (WittVector.map h a))

/-- Element of the p-adic completion (representative). -/
def Compatible (a : ℕ → r.Q) : Prop :=
  (∀ n, a n ∈ r.pd) ∧
  ∀ n m, n ≤ m → ∃ x ∈ r.pd, a m - a n = (p:r.Q) ^ n * x

/-- Limit in B+; each finite jet uses the lattice image of Ainf. -/
def Limit (a : ℕ → r.Q) (x : r.D) : Prop :=
  ∀ d h : ℕ, ∀ᶠ n in atTop, ∃ y,
    r.t ^ d ∣ x - r.w (a n) - p ^ h * r.ofW y

abbrev constant (x : r.cris) := r.poly (Polynomial.C x)
abbrev variableX := r.poly Polynomial.X

structure Semistable : Prop where
  -- Divided-power subring; F Witt Frobenius
  factorial (n : ℕ) : IsUnit (n.factorial : r.Q)
  pd (R : Subring r.Q) :
    r.pd ≤ R ↔ (∀ a, r.up a ∈ R) ∧
      ∀ n : ℕ, Ring.inverse (n.factorial : r.Q) * r.up r.ξ ^ n ∈ R
  frobenius : ∃ h : r.T →+* r.T,
    (∀ x, h x = x ^ p) ∧ ∀ a, r.F (r.up a) = r.up (WittVector.map h a)
  stable (x) : x ∈ r.pd → r.F x ∈ r.pd

  completion (a) : r.Compatible a → ∃! x, r.Limit a x
  zero (a) : r.Compatible a →
    (r.Limit a 0 ↔ ∀ n, ∃ x ∈ r.pd, a n = p ^ n * x)
  contains : ∃ a, r.Compatible a ∧ ∃ n : ℕ, r.Limit a (p ^ n * r.t)
  crystalline (R : Subalgebra ℚ_[p] b.B) :
    r.cris ≤ R ↔ b.t⁻¹ ∈ R ∧ ∀ a, r.Compatible a → ∀ x, r.Limit a x → r.inB x ∈ R

  -- Semistable ring, operators.
  inj : Injective b.inc
  constants (x) : b.inc (r.constant x) = x
  log : ∃ x z, p * x = r.teich r.flat ∧ r.Log x z ∧ b.inc r.variableX = r.inB z
  φ (a) : r.Compatible a → ∃ x y, r.Limit a x ∧ r.Limit (r.F ∘ a) y ∧
    ∃ c : r.cris, ↑c = r.inB x ∧ b.inc (b.φ (r.constant c)) = r.inB y
  φX : b.φ r.variableX = p * r.variableX
  N (a) : b.N (r.poly a) = -r.poly (Polynomial.derivative a)
  action (g x) : b.inc (b.act g x) = b.gal g (b.inc x)

end Recipe

def Standard (b : Beaker p) : Prop :=
  ∃ r : Recipe b, r.DeRham ∧ r.Semistable

end

namespace Sound

variable {p : ℕ} [Fact p.Prime]

section

variable {G : Type} [Group G] (X : FRep (Coeff p) G)

abbrev scalars : Module ℚ_[p] X := Module.compHom X (algebraMap ℚ_[p] (Coeff p))

attribute [local instance] scalars

local instance tower : IsScalarTower ℚ_[p] (Coeff p) X :=
  ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩

variable {A B : Type} [AddCommGroup A] [Module ℚ_[p] A] [AddCommGroup B] [Module ℚ_[p] B]

variable (A) in
abbrev T := X ⊗[ℚ_[p]] A

abbrev tensor (Y : FRep (Coeff p) G) (f : X →ₗ[Coeff p] Y) (g : A →ₗ[ℚ_[p]] B) :
    T X A →ₗ[Coeff p] T Y B :=
  TensorProduct.AlgebraTensorModule.map f g

abbrev times {R : Type} [CommRing R] [Algebra ℚ_[p] R] (a : R) :=
  tensor X X LinearMap.id (LinearMap.mul ℚ_[p] R a)

end

attribute [local instance] scalars tower

variable {F : Type} [Field F] [NumberField F] {v : FinPlace F} {s : Site v}
variable (b : Beaker p) (u : Vista p s)

variable (p s) in
/-- Identify algebraic closures at p. -/
structure Lift where
  bar : Closure s.K ≃+* Coeff p
  isometry : Isometry (fun x => bar (algebraMap s.K _ x))
  gal : Galois s.K →* Gp p
  conjugate (g x) : bar (g x) = gal g (bar x)
  f : ℕ
  size : v.q = p ^ f

section
variable (c : Lift p s)

section

variable (X : GaloisRep p s.K)

/-- De Rham periods. -/
def DdR : Submodule (Coeff p) (T X b.B) :=
  ⨅ g, LinearMap.ker (tensor X X (X.ρ g) (b.gal (c.gal g)).toLinearMap - LinearMap.id)

/-- Invariants span over B (already stable under coefficient scalar action). -/
def DeRham : Prop :=
  Submodule.span (Coeff p) { y | ∃ a : b.B, ∃ x ∈ DdR b c X, times X a x = y } = ⊤

variable (H : OpenSubgroup (Galois s.K))

/-- Unramified part of fixed field. -/
def L₀ : IntermediateField ℚ_[p] (Coeff p) :=
  IntermediateField.fixedField (c.gal.comp H.toSubgroup.subtype).range ⊓
    IntermediateField.adjoin ℚ_[p] { z | ∃ n : ℕ, p.Coprime n ∧ z ^ n = 1 }

def descent (g : Galois s.K) :=
  tensor X X (X.ρ g) (b.act (c.gal g)).toLinearMap

/-- Semistable periods at H. -/
def D : Submodule (Coeff p) (T X b.S) :=
  ⨅ g : H, LinearMap.ker (descent b c X g - LinearMap.id)

def Semistable : Prop :=
  Module.finrank (Coeff p) (D b c X H) = Module.finrank ℚ_[p] (L₀ c H) * FRep.dim X

end

section

variable (H : OpenSubgroup (Galois s.K))
variable (τ : L₀ c H →ₐ[ℚ_[p]] Coeff p)

/-- Identification with the pair on any chosen component; we use H normal.
Statements on pairs only concern good objects semistable at H. -/
structure Fontaine where
  base : L₀ c H →ₐ[ℚ_[p]] b.S
  via (a) : b.inc (base a) = b.const a
  φ (X) : D b c X H ≃ₗ[Coeff p] D b c X H
  frobenius (X x) : (φ X x).val = tensor X X LinearMap.id b.φ.toLinearMap x
  t (X) : (u.wd X).r →ₗ[Coeff p] D b c X H
  identifies (X) : u.good X → Semistable b c X H →
    Injective (t X) ∧
    (∀ x : D b c X H, x ∈ Set.range (t X) ↔
      ∀ a, times X (base a) x = τ a • x.val) ∧
    (∀ x, (t X ((u.wd X).N x)).val = tensor X X LinearMap.id b.N (t X x)) ∧
    (∀ w x, (t X ((u.wd X).r.ρ w x)).val =
      descent b c X (s.send w) ((φ X ^ (-(s.deg w * c.f))) (t X x)))

end

structure AtP : Prop where
  good (X) : u.good X ↔ FRep.IsContinuous X ∧ DeRham b c X
  dde (X) : FiniteDimensional (Coeff p) (DdR b c X)
  base (H) : FiniteDimensional ℚ_[p] (L₀ c H)
  dst (X H) : FiniteDimensional (Coeff p) (D b c X H)
  enough (X) : u.good X → ∀ H, ∃ J : OpenSubgroup (Galois s.K), J ≤ H ∧
    J.toSubgroup.Normal ∧ ∀ H' ≤ J, Semistable b c X H'
  wd (H : OpenSubgroup (Galois s.K)) : H.toSubgroup.Normal →
    ∀ τ, Nonempty (Fontaine b u c H τ)

end

def exponential {V : Type} [AddCommGroup V] [Module (Coeff p) V]
    (A : Module.End (Coeff p) V) : Module.End (Coeff p) V :=
  letI := Module.compHom V (algebraMap ℚ (Coeff p))
  IsNilpotent.exp A

/-- Identification via Deligne's formula at a specified tame cocycle. -/
structure Deligne (c : s.W → Coeff p) where
  t (X) (h : u.good X) : (u.wd X).r ≃ₗ[Coeff p] X
  formula (X h w x) : X.ρ (s.send w) (t X h x) =
    t X h (exponential (c w • (u.wd X).N) ((u.wd X).r.ρ w x))

variable (p s) in
/-- Tame parameter via roots of uniformizer. -/
structure Tame where
  π : s.K
  uniformizer : π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ x : s.K, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖
  root : ℕ → Closure s.K
  z : ℕ → Closure s.K
  val : root 0 = algebraMap _ _ π
  compat (n) : root (n+1) ^ p = root n ∧ z (n+1) ^ p = z n
  primitive (n) : IsPrimitiveRoot (z n) (p ^ n)
  exponent : s.W → ℤ_[p]
  kummer (w n) : s.send w (root n) =
    z n ^ (PadicInt.toZModPow n (exponent w)).val * root n
  c : s.W → Coeff p
  value (w) : c w = algebraMap ℚ_[p] (Coeff p) (exponent w)
  cocycle (w w') : c (w * w') = c w + (v.q : Coeff p) ^ (s.deg w) * c w'
  nonzero (U : Set (Galois s.K)) : IsOpen U → 1 ∈ U →
    ∃ w, s.send w ∈ U ∧ s.deg w = 0 ∧ c w ≠ 0

structure Away : Prop where
  good (X) : u.good X ↔ FRep.IsContinuous X
  -- All shifts (in particular can set to zero at a Frobenius), and basis scalings
  wd : ∃ t : Tame p s, ∀ d a : Coeff p, d ≠ 0 →
    Nonempty (Deligne u (fun w => d * (t.c w + a * ((v.q : Coeff p) ^ s.deg w - 1))))

end Sound

/-- Local prescriptions. -/
structure Sound {p : ℕ} [Fact p.Prime] (b : Beaker p)
    {F : Type} [Field F] [NumberField F] {v : FinPlace F} {s : Site v} (u : Vista p s) : Prop where
  here : v.p.val = p → ∃ c, Sound.AtP b u c
  away : v.p.val ≠ p → Sound.Away u

variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Field F] [NumberField F]

section
variable {v : FinPlace F}

/-- The site really is the normalized completion (and choice
of localization), and W really is the Weil group: degree-zero
identifies with all inertia, and the distinguished element of
degree one lifts arithmetic Frobenius. -/
structure Site.Spec (s : Site v) : Prop where
  dense : DenseRange s.inc
  norm_p : ‖(v.p.val : s.K)‖ = (v.p.val : ℝ)⁻¹
  center (x : 𝓞 F) : ‖s.inc x‖ < 1 ↔ x ∈ v.asIdeal
  «over» (x) : s.bar (algebraMap F _ x) = algebraMap s.K _ (s.inc x)
  equivariant (g x) : s.bar (s.gal g x) = g (s.bar x)
  continuous : Continuous s.gal
  injective : Injective s.send
  degree (x y) : s.deg (x * y) = s.deg x + s.deg y
  inertia (g : Galois s.K) :
    (∃ x, s.deg x = 0 ∧ s.send x = g) ↔ ∀ a, ‖a‖ ≤ 1 → ‖g a - a‖ < 1
  one : s.deg s.frob = 1
  lift (a) : ‖a‖ ≤ 1 → ‖s.send s.frob a - a ^ v.q‖ < 1

variable {s : Site v} {k W : Type} [Field k] [Group W]

structure Pair.Valid (s : Site v) (d : Pair k s.W) : Prop where
  nil : IsNilpotent d.N
  relation (g) : d.r.ρ g * d.N = (v.q : k) ^ s.deg g • (d.N * d.r.ρ g)
  smooth : ∃ U ∈ 𝓝 (1 : Galois s.K),
    ∀ g, s.deg g = 0 → s.send g ∈ U → d.r.ρ g = 1

end

/-- Global theory data for F. -/
structure World (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] where
  s (v : FinPlace F) : Site v
  view (v : FinPlace F) : Vista p (s v)

namespace World

variable (w : World p F) (X : GaloisRep p F) (v : FinPlace F)

abbrev loc := X.comp (w.s v).gal
abbrev D := (w.view v).wd (w.loc X v)

def Unramified : Prop :=
  ∀ g, (w.s v).deg g = 0 → (w.loc X v).ρ ((w.s v).send g) = 1

def FinitelyRamified : Prop := {v | ¬w.Unramified X v}.Finite

def Geometric : Prop :=
  X.IsContinuous ∧ w.FinitelyRamified X ∧
    ∀ v : FinPlace F, v.p.val = p → (w.view v).good (w.loc X v)

/-- The places and Weil–Deligne representations have the stated local constructions. -/
structure SoundAt (w : World p F) (b : Beaker p) : Prop where
  sites (v : FinPlace F) : (w.s v).Spec
  localTheory (v : FinPlace F) : Sound b (w.view v)
  valid (X : GaloisRep p F) : w.Geometric X → ∀ v, (w.D X v).Valid (w.s v)

end World

end

end OAI.NumberTheory.Langlands.Challenges.GaloisTheory

namespace OAI.NumberTheory.Langlands.Challenges

open Filter _root_.MeasureTheory _root_.NumberField
open scoped Matrix InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

namespace Atlas

variable (A : Atlas C n)

variable {I : Type} [Fintype I] [LinearOrder I]
variable (v : Place F) (s : Blocks n I)

def delta (g : ∀ i, MGL (s.size i) (C.K v)) : ℝ :=
  ∏ i, ∏ j with i < j,
    A.localNorm v (g i) ^ s.size j / A.localNorm v (g j) ^ s.size i

/-- Inducing from lower standard parabolic. -/
structure Parabolic (coord : ∀ i, Fin (s.size i) → Fin n) (P : Subgroup (MGL n (C.K v)))
    (spec : IndSpec (MGL n (C.K v)) P (∀ i, MGL (s.size i) (C.K v))) : Prop where
  mem (g) : g ∈ P ↔ ∀ i j, i < j → ∀ x y, g.val (coord i x) (coord j y) = 0
  compact : spec.K = A.K v
  emb : spec.emb = P.subtype
  proj (p : P) (i x y) : (spec.proj p i).val x y = p.val.val (coord i x) (coord i y)
  half (p : P) : spec.half p = (Real.sqrt (A.delta v s (spec.proj p)))⁻¹
  mean : ∃ μ : Measure spec.K, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
    ∀ f, spec.kMean f = ∫ k, f k.val ∂μ


def IsExternal (σ : ∀ i, Local C (s.size i) v)
    (τ : HilbRep (∀ i, MGL (s.size i) (C.K v))) : Prop :=
  τ.Unitary ∧
  ∃ pure : (∀ i, σ i) → τ,
    Dense (Submodule.span ℂ (Set.range pure) : Set τ) ∧
    (∀ x y, ⟪pure x, pure y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) ∧
    (∀ g x, τ.ρ g (pure x) = pure fun i => (σ i).ρ (g i) (x i))

def Induced (σ : ∀ i, Local C (s.size i) v) (π : Local C n v) : Prop :=
  ∃ (coord : ∀ i, Fin (s.size i) → Fin n), ∃ P spec,
    (∀ i j, (coord i j).val = s.offset i + j.val) ∧ A.Parabolic v s coord P spec ∧
    ∃ τ, IsExternal v s σ τ ∧ ∃ j, spec.CompactModel τ π j

variable (w : InfinitePlace F)

/-- Coefficient for inducing block. Square root in plane case automatically gives zero
on the other component. -/
def bare : (b : ArchBlock) → MGL b.dim (C.K w) → ℂ
  | .real e _, g => (A.axis w g.val.det / ‖g.val.det‖) ^ e.val
  | .complex m _, g => (A.axis w g.val.det / ‖g.val.det‖) ^ m
  | .plane k _, g =>
    let entry : Fin 2 → Fin 2 → ℂ := fun i j => A.axis w (g.val i j)
    ((2 * (Real.sqrt (A.axis w g.val.det).re : ℂ)) /
      (entry 0 0 + entry 1 1 + Complex.I * (entry 1 0 - entry 0 1))) ^ (k.val + 1)

structure Block (b : ArchBlock) (σ : Local C b.dim (Place.infinite w)) : Prop where
  unitary : σ.Unitary
  irred : σ.Irred

  coefficient : (fun g => (A.localNorm w g : ℂ) ^ b.exponent * A.bare w b g) ∈ σ.diagonal

/-- The archimedean component is the indicated normalized parabolic induction. -/
def AtInfinity (π : Global C n) (v : InfinitePlace F) (s : Carta.Shape n) : Prop :=
  (∀ i, (s.b i).degree = A.degree v ∧ (s.b i).Unitary) ∧
  ∃ σ, A.Component π v σ ∧ ∃ τ : ∀ i, Local C (s.b i).dim (Place.infinite v),
    (∀ i, A.Block v (s.b i) (τ i)) ∧ A.Induced v ⟨_, s.shape⟩ τ σ

end Atlas

/-- One representative per isomorphism class of unitary cuspidal representations. -/
structure Cusps (A : Atlas C n) where
  P : Type
  rep : P → Global C n
  cusp (π) : A.Cusp (rep π)
  exhaust (σ) : A.Cusp σ → ∃ π, σ.IsIso (rep π)
  unique (π τ) : (rep π).IsIso (rep τ) → π = τ
  loc (π : P) (v : FinPlace F) : Local C n v.toPlace
  component (π) (v : FinPlace F) : A.Component (rep π) v (loc π v)
  shape (π : P) (v : InfinitePlace F) : Carta.Shape n
  infinity (π v) : A.AtInfinity (rep π) v (shape π v)
  cofinite (π) : ∀ᶠ v in cofinite, ∃ α, A.SatakeMatch (rep π) v α

namespace GaloisTheory

section
variable [Closures] {p : ℕ} [Fact p.Prime] {A : Atlas C n}

namespace Sound

attribute [local instance] scalars tower

variable {v : FinPlace F} {s : Site v} (b : Beaker p) (c : Lift p s) (X : GaloisRep p s.K)

def lattice (j : ℤ) :=
  LinearMap.range (LinearMap.mul ℚ_[p] b.B (b.t ^ j) ∘ₗ b.plus.val.toLinearMap)

/-- The filtered piece on the τ-component of the de Rham periods. -/
def step (τ : s.K →+* Coeff p) (j : ℤ) : Submodule (Coeff p) (T X b.B) :=
  DdR b c X ⊓ LinearMap.range (tensor X X LinearMap.id (lattice b j).subtype) ⊓
  ⨅ a : s.K, LinearMap.ker (times X (b.const (c.bar (algebraMap s.K _ a))) -
    τ a • LinearMap.id)

end Sound

/-- The exponents of the restriction to ℂˣ after twisting by |det|^(-w/2) are integral. -/
def AlgebraicCusp (B : Cusps A) (π : B.P) (w : ℤ) : Prop :=
  ∀ v, ∀ a ∈ (((B.shape π v).labels.map (·.twist (-(w : ℂ)/2))).bind ArchBlock.weights),
    ∃ z : ℤ, a.2 + (a.1 : ℂ)/2 = z

def SamePair {k W : Type} [Field k] [Group W] (D E : Pair k W) : Prop :=
  ∃ f : D.r.ρ.Equiv E.r.ρ, ∀ x, f (D.N x) = E.N (f x)

variable (w : World p F) (ι : Coeff p ≃+* ℂ)
  (φ : ∀ v, (w.s v).W) (B : Cusps A)

def IrreducibleGeometric (n : ℕ) (X : GaloisRep p F) : Prop :=
  X.Simple ∧ w.Geometric X ∧ X.dim = n

/-- Satake parameters for the unitary normalization, using geometric Frobenius. -/
def AtPrime (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : FinPlace F) : Prop :=
  let g := (w.s v).gal ((w.s v).send (φ v))⁻¹
  A.SatakeMatch (B.rep π) v
    (((X.ρ g).charpoly.roots).map fun z => (v.q : ℂ)^(-(a : ℂ)/2) * ι z)

def Match (X : GaloisRep p F) (π : B.P) (a : ℤ) : Prop :=
  ∀ᶠ v in cofinite, AtPrime w ι φ B X π a v

/-- Unramifiedness of the Weil–Deligne pair and its normalized geometric
Frobenius roots, including places over the coefficient prime. -/
def FiniteMatch (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : FinPlace F) : Prop :=
  let d := w.D X v
  let unram := d.N = 0 ∧ ∀ g, (w.s v).deg g = 0 → d.r.ρ g = 1
  (A.Spherical v (B.loc π v) ↔ unram) ∧
    (unram → A.SatakeMatch (B.rep π) v
      (((d.r.ρ (w.s v).frob⁻¹).charpoly.roots).map fun z => (v.q : ℂ)^(-(a : ℂ)/2) * ι z))

/-- Hodge–Tate labels read from the filtered de Rham periods at the embedding η. -/
def HodgeTate (b : Beaker p) (X : GaloisRep p F) (η : F →+* Coeff p) (h : Multiset ℤ) : Prop :=
  ∃ v : FinPlace F, v.p.val = p ∧ ∃ (τ : (w.s v).K →+* Coeff p) (c : Sound.Lift p (w.s v)),
    Isometry τ ∧ τ.comp (w.s v).inc = η ∧
    ∀ j : ℤ, Module.finrank (Coeff p) (Sound.step b c (w.loc X v) τ j) =
      (h.filter (· ≤ -j)).card

open Classical in
/-- Both orientations of the angular weights at infinity. -/
def Angles (b : Beaker p) (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : InfinitePlace F) : Prop :=
  ∀ e : C.K v →+* ℂ, Isometry e →
    ∃ h, HodgeTate w b X (ι.symm.toRingHom.comp (e.comp (C.emb v))) h ∧
      let t := ((B.shape π v).labels.map (·.twist (-(a : ℂ)/2))).bind ArchBlock.weights
      (if e = A.axis v then t else t.map fun z => (-z.1, z.2)) =
        h.map fun i => (a + 2*i, -(a : ℂ)/2)

/-- Real blocks contribute their signs to the trace at j, and plane blocks contribute zero. -/
def Signs (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : InfinitePlace F) : Prop :=
  ∃ (i : Closure F →+* ℂ) (g : Galois F),
    (∀ x, i (algebraMap F _ x) = A.axis v (C.emb v x)) ∧
    (∀ x, i (g x) = star (i x)) ∧
    ι (LinearMap.trace (Coeff p) X (X.ρ g)) = Complex.I ^ a *
      ((B.shape π v).labels.map (ArchBlock.rec (motive := fun _ => ℂ)
        (fun e _ => (-1 : ℂ)^e.val) (fun _ _ => 0) (fun _ _ => 1))).sum

structure Correspondence (b : Beaker p) : Prop where
  forward (X) : IrreducibleGeometric w n X → ∃! t : B.P × ℤ, Match w ι φ B X t.1 t.2
  backward (π a) : AlgebraicCusp B π a →
    ∃ X, IrreducibleGeometric w n X ∧ Match w ι φ B X π a
  unique (X Y π a) : IrreducibleGeometric w n X → IrreducibleGeometric w n Y →
    Match w ι φ B X π a → Match w ι φ B Y π a → X.Iso Y
  algebraic (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a → AlgebraicCusp B π a
  good (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v : FinPlace F, v.p.val ≠ p → w.Unramified X v → AtPrime w ι φ B X π a v
  finite (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v, FiniteMatch w ι B X π a v
  angles (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v, Angles w ι B b X π a v
  signs (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v : InfinitePlace F, v.IsReal → Signs ι B X π a v
  localCompatibility (X Y π τ a) : IrreducibleGeometric w n X → IrreducibleGeometric w n Y →
    Match w ι φ B X π a → Match w ι φ B Y τ a →
    ∀ v, (B.loc π v).IsIso (B.loc τ v) ↔ SamePair (w.D X v) (w.D Y v)

end

/-- Global Galois reciprocity for GL(n) over every number field. Matching almost
everywhere gives a bijection up to isomorphism, with exact unramified Weil–Deligne
matching, comparison of finite local classes, Hodge–Tate weights and real signs. -/
theorem galoisReciprocity :
    ∃ _ : Closures, ∀ (p : ℕ) [Fact p.Prime], ∃ b : Beaker p, Standard b ∧
      Nonempty (Coeff p ≃+* ℂ) ∧
      ∀ (F : Type) [Field F] [NumberField F],
        ∃ (w : World p F) (φ : ∀ v, (w.s v).W) (C : Completions F),
          w.SoundAt b ∧ (∀ v, (w.s v).deg (φ v) = 1) ∧
          ∀ n : ℕ, n ≠ 0 → ∃ (A : Atlas C n) (B : Cusps A), A.Sound ∧ Nonempty B.P ∧
            ∀ ι : Coeff p ≃+* ℂ, Correspondence w ι φ B b := by
  sorry

end GaloisTheory

end OAI.NumberTheory.Langlands.Challenges
