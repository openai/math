module

public import Mathlib

/-! # The global Langlands group -/

@[expose] public noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix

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

end HilbRep

end OAI.NumberTheory.Langlands

namespace OAI.MeasureTheory.Langlands

instance instMeasurableSpaceMatrix {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))

end OAI.MeasureTheory.Langlands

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

abbrev GLC (n : ℕ) := (Matrix (Fin n) (Fin n) ℂ)ˣ

def roots (g : GLC n) : Multiset ℂ := g.val.charpoly.roots

/-- Raw test for no proper nontrivial invariant subspaces;
used at positive rank, where this means irreducible. -/
def Irreducible {G : Type} [Group G] (ρ : G →* GLC n) : Prop :=
  ∀ V : Submodule ℂ (Fin n → ℂ),
    (∀ g x, x ∈ V → (ρ g).val.mulVec x ∈ V) →
      V = ⊥ ∨ V = ⊤

/-- Irreducible and unitarizable; used at positive rank. -/
def Eligible {G : Type} [Group G] [TopologicalSpace G] (ρ : G →ₜ* GLC n) : Prop :=
  Irreducible ρ.toMonoidHom ∧ ∃ p : GLC n, ∀ g, (p * ρ g * p⁻¹).val ∈ unitary _

def Unramified (B : Atlas C n) (π : Global C n) (v : FinPlace F) : Prop :=
  ∃ α, B.SatakeMatch π v α

section
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

def Above (w : FinPlace E) (v : FinPlace F) : Prop := w.asIdeal.LiesOver v.asIdeal

def Inertia (w : FinPlace E) (σ : Gal(E/F)) : Prop :=
  ∀ x : 𝓞 E, σ • x - x ∈ w.asIdeal

/-- Geometric Frobenius lift (in a Galois extension, with w above v). -/
def Geometric (v : FinPlace F) (w : FinPlace E) (σ : Gal(E/F)) : Prop :=
  ∀ x : 𝓞 E, σ⁻¹ • x - x ^ v.q ∈ w.asIdeal
end

/-- All cusps have Hecke data almost everywhere, and at every spherical place. -/
def Regular (A : ∀ n, Atlas C n) : Prop :=
  ∀ n, n ≠ 0 → (A n).Sound ∧ ∀ π, (A n).Cusp π →
    (∀ᶠ v in cofinite, Unramified (A n) π v) ∧
    ∀ (v : FinPlace F) σ, (A n).Component π v σ → (A n).Spherical v σ → Unramified (A n) π v

variable (A : ∀ n, Atlas C n)

abbrev Z (K : Type) := Multiplicative ℝ × K

section

variable {K : Type} [Group K] [TopologicalSpace K]
  (φ : FinPlace F → Z K) (I : FinPlace F → Subgroup (Z K))

/-- Matching by Satake parameters at almost every place. -/
def Matches (π : Global C n) (ρ : Z K →ₜ* GLC n) : Prop :=
  (A n).Cusp π ∧ Eligible ρ ∧ ∀ᶠ v in cofinite, (A n).SatakeMatch π v (roots (ρ (φ v)))

/-- Gives a bijection of isomorphism classes and exact comparison at unramified places. -/
structure Correspondence (n : ℕ) : Prop where
  toMatrix (π) : (A n).Cusp π → ∃ ρ, Matches A φ π ρ
  toCusp (ρ : Z K →ₜ* GLC n) : Eligible ρ → ∃ π, Matches A φ π ρ
  classes (π π' : Global C n) (ρ ρ') :
    Matches A φ π ρ → Matches A φ π' ρ' →
      (π.IsIso π' ↔ ∃ p : GLC n, ∀ x, p * ρ x * p⁻¹ = ρ' x)
  unramified (π : Global C n) (ρ) : Matches A φ π ρ →
    ∀ v, (Unramified (A n) π v ↔ ∀ x ∈ I v, ρ x = 1) ∧
      (Unramified (A n) π v → (A n).SatakeMatch π v (roots (ρ (φ v))))

/-- Compact inertia-like subgroups and Frobenius elements really compatible with those
in Galois theory, as tested in all finite Galois extensions. -/
def Compatible {L : Type} [Field L] [Algebra F L] (gal : Z K →ₜ* Gal(L/F)) : Prop :=
  (∀ v,
    (φ v).1.toAdd = -Real.log v.q ∧
    (∀ x ∈ I v, x.1 = 1) ∧ IsCompact (I v : Set (Z K)) ∧ φ v ∈ Subgroup.normalizer (I v)) ∧
  Function.Surjective gal ∧
  (∀ x, gal x = 1 ↔ x ∈ connectedComponent 1) ∧
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E],
    ∃ (i : E →ₐ[F] L) (r : Gal(L/F) →ₜ* Gal(E/F)),
      Function.Surjective r ∧ (∀ σ x, i (r σ x) = σ (i x)) ∧
      ∀ v, ∃ w : FinPlace E, Above w v ∧ Geometric v w (r (gal (φ v))) ∧
        ∀ σ, Inertia w σ ↔ ∃ x ∈ I v, r (gal x) = σ

end

/-- The global Langlands group and its cuspidal correspondence, including
inertia and Frobenius compatibility at the unramified places. -/
theorem globalLanglandsGroup (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), Regular A ∧
      ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
        (_ : T2Space K) (_ : CompactSpace K)
        (φ : FinPlace F → Z K) (I : FinPlace F → Subgroup (Z K))
        (L : Type) (_ : Field L) (_ : Algebra F L) (_ : IsAlgClosure F L)
        (gal : Z K →ₜ* Gal(L/F)),
        Compatible φ I gal ∧ ∀ n, n ≠ 0 → Correspondence A φ I n := by
  sorry

end OAI.NumberTheory.Langlands.Challenges
