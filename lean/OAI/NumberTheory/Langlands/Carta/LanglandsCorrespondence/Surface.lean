module

public import Mathlib.FieldTheory.KrullTopology
public import OAI.NumberTheory.Langlands.Carta.Atlas

/-!
# Langlands corollaries: Artin, transfer, correspondence

Capsules for P6. These are auxiliary, intentionally compact corollaries, not
replacements for the full results. This file focuses on the unramified local
comparison. Also see `Full` and `Ramified` for ramified comparison. Same
coefficient convention as P6 (geometric Frobenius; dual of the manuscript's X).

Statements at the end; closure module `Closure`.
Compare P6 `intro:main`, `intro:fun`, and `intro:artin` (revised edition).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open NumberField Filter

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

/-! ## Preliminaries -/

abbrev GLC (n : ℕ) := (Matrix (Fin n) (Fin n) ℂ)ˣ

variable {n : ℕ}

def roots (g : GLC n) : Multiset ℂ := g.val.charpoly.roots

def ConjugateUnitary (g : GLC n) : Prop :=
  ∃ p : GLC n, (p * g * p⁻¹).val ∈ unitary _

/-- Raw test for no proper nontrivial invariant subspaces;
used at positive rank, where this means irreducible. -/
def Irreducible {G : Type} [Group G] (ρ : G →* GLC n) : Prop :=
  ∀ V : Submodule ℂ (Fin n → ℂ),
    (∀ g x, x ∈ V → (ρ g).val.mulVec x ∈ V) →
      V = ⊥ ∨ V = ⊤

/-- Irreducible and unitarizable; used at positive rank. -/
def Eligible {G : Type} [Group G] [TopologicalSpace G] (ρ : G →ₜ* GLC n) : Prop :=
  Irreducible ρ.toMonoidHom ∧ ∃ p : GLC n, ∀ g, (p * ρ g * p⁻¹).val ∈ unitary _

variable {F : Type} [Field F] [NumberField F]

/-- Has a Satake match, so for a cusp this means spherical by `Charter`. -/
def Unramified (B : Atlas F n) (π : Global F n) (v : FinPlace F) : Prop :=
  ∃ α, B.SatakeMatch π v α

section
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

def Above (w : FinPlace E) (v : FinPlace F) : Prop := w.asIdeal.LiesOver v.asIdeal

def Inertia (w : FinPlace E) (σ : Gal(E/F)) : Prop :=
  ∀ x : 𝓞 E, σ • x - x ∈ w.asIdeal

/-- Geometric Frobenius lift (in a Galois extension, with w above v). -/
def Geometric (v : FinPlace F) (w : FinPlace E) (σ : Gal(E/F)) : Prop :=
  ∀ x : 𝓞 E, σ⁻¹ • x - x ^ v.asIdeal.absNorm ∈ w.asIdeal
end

variable (A : ∀ n, Atlas F n)

def Chartered : Prop := ∀ n : ℕ, n ≠ 0 → (A n).Charter

/-! ## Artin and transfer -/

/-- An unramified level of Strong Artin, with exact unramifiedness criterion
and comparison at all unramified places. -/
def Artin : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E],
    (∀ v : FinPlace F, ∃ w : FinPlace E, Above w v) ∧
    (∀ (v : FinPlace F) (w : FinPlace E), Above w v → ∃ σ, Geometric v w σ) ∧
    ∀ n : ℕ, n ≠ 0 → ∀ ρ : Gal(E/F) →* GLC n, Irreducible ρ →
      ∃ π, (A n).Cusp π ∧
        ∀ v (w : FinPlace E), Above w v →
          (Unramified (A n) π v ↔ ∀ σ, Inertia w σ → ρ σ = 1) ∧
          (Unramified (A n) π v → ∀ σ, Geometric v w σ →
            (A n).SatakeMatch π v (roots (ρ σ)))

/-- Existence of an isobar (given by a tuple of cusps) with prescribed Satake matching.
Each `S j` and the output `r S` are required to be conjugate to unitary, in particular
semisimple. -/
def Transfer : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (m : ℕ) (π : ∀ j, Global F (n j))
    (r : (∀ j, GLC (n j)) →ₜ* GLC m),
    (∀ j, n j ≠ 0) → m ≠ 0 → (∀ j, (A (n j)).Cusp (π j)) →
    ∃ (k : ℕ) (b : Fin k → ℕ) (τ : ∀ i, Global F (b i)),
      (∀ i, b i ≠ 0) ∧ ∑ i, b i = m ∧ (∀ i, (A (b i)).Cusp (τ i)) ∧
      ∀ v, (∀ j, Unramified (A (n j)) (π j) v) →
        ∃ (S : ∀ j, GLC (n j)) (α : Fin k → Multiset ℂ),
          (∀ j, ConjugateUnitary (S j) ∧ (A (n j)).SatakeMatch (π j) v (roots (S j))) ∧
          ConjugateUnitary (r S) ∧ roots (r S) = ∑ i, α i ∧
          ∀ i, (A (b i)).SatakeMatch (τ i) v (α i)

/-! ## Correspondence -/

abbrev Z (K : Type) := Multiplicative ℝ × K

section

variable {K : Type} [Group K] [TopologicalSpace K]
  (φ : FinPlace F → Z K) (I : FinPlace F → Subgroup (Z K))

/-- Matching *defined* by Satake (at chosen Frobenii) almost everywhere. -/
def Matches (π : Global F n) (ρ : Z K →ₜ* GLC n) : Prop :=
  (A n).Cusp π ∧ Eligible ρ ∧ ∀ᶠ v in cofinite, (A n).SatakeMatch π v (roots (ρ (φ v)))

/-- Gives a bijection of isomorphism classes and exact comparison at unramified places. -/
structure Correspondence (n : ℕ) : Prop where
  toMatrix (π) : (A n).Cusp π → ∃ ρ, Matches A φ π ρ
  toCusp (ρ : Z K →ₜ* GLC n) : Eligible ρ → ∃ π, Matches A φ π ρ
  classes (π π' : Global F n) (ρ ρ') :
    Matches A φ π ρ → Matches A φ π' ρ' →
      (π.IsIso π' ↔ ∃ p : GLC n, ∀ x, p * ρ x * p⁻¹ = ρ' x)
  unramified (π : Global F n) (ρ) : Matches A φ π ρ →
    ∀ v, (Unramified (A n) π v ↔ ∀ x ∈ I v, ρ x = 1) ∧
      (Unramified (A n) π v → (A n).SatakeMatch π v (roots (ρ (φ v))))

/-- Compact inertia-like subgroups and Frobenius elements really compatible with those
in Galois theory, as tested in all finite Galois extensions. -/
def Compatible {L : Type} [Field L] [Algebra F L] (gal : Z K →ₜ* Gal(L/F)) : Prop :=
  (∀ v,
    (φ v).1.toAdd = -Real.log v.asIdeal.absNorm ∧
    (∀ x ∈ I v, x.1 = 1) ∧ IsCompact (I v : Set (Z K)) ∧ φ v ∈ Subgroup.normalizer (I v)) ∧
  Function.Surjective gal ∧
  (∀ x, gal x = 1 ↔ x ∈ connectedComponent 1) ∧
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E],
    ∃ (i : E →ₐ[F] L) (r : Gal(L/F) →ₜ* Gal(E/F)),
      Function.Surjective r ∧ (∀ σ x, i (r σ x) = σ (i x)) ∧
      ∀ v, ∃ w : FinPlace E, Above w v ∧ Geometric v w (r (gal (φ v))) ∧
        ∀ σ, Inertia w σ ↔ ∃ x ∈ I v, r (gal x) = σ

end

variable (F)

structure World where
  atlas : ∀ n, Atlas F n
  K : Type
  [grp : Group K]
  [top : TopologicalSpace K]
  [isTop : IsTopologicalGroup K]
  [haus : T2Space K]
  [compact : CompactSpace K]
  frob : FinPlace F → Z K
  inertia : FinPlace F → Subgroup (Z K)
  L : Type
  [fld : Field L]
  [alg : Algebra F L]
  [algClosure : IsAlgClosure F L]
  gal : Z K →ₜ* Gal(L/F)

attribute [instance] World.grp World.top World.isTop World.haus World.compact
  World.fld World.alg World.algClosure

variable {F}

def Sound (W : World F) : Prop :=
  Chartered W.atlas ∧ Compatible W.frob W.inertia W.gal ∧
    ∀ n : ℕ, n ≠ 0 → Correspondence W.atlas W.frob W.inertia n

/-! ## Conclusions -/

def Transfers : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ A : ∀ n, Atlas F n, Chartered A ∧ Artin A ∧ Transfer A

/-- Each number field has a Langlands group with a bijection, even at the unramified level. -/
def Reciprocity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ W : World F, Sound W

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence
