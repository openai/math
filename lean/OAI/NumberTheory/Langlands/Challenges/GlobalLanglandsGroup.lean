module

public import OAI.NumberTheory.Langlands.Challenges.GeneralizedRamanujan
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Closure

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Challenges

open Filter _root_.NumberField _root_.Topology Bridge

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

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
  obtain ⟨W, hb, hc, h⟩ := Carta.LanglandsCorrespondence.reciprocity F
  refine ⟨completions F, fun n => atlas (W.atlas n), ?_, W.K, W.grp, W.top, W.isTop,
    W.haus, W.compact, W.frob, W.inertia, W.L, W.fld, W.alg, W.algClosure, W.gal, hc, ?_⟩
  · intro n hn
    refine ⟨sound _ (hb n hn), ?_⟩
    intro π hp
    have r := (hb n hn).regular π ((cusp _).mp hp)
    refine ⟨r.cofinite.mono fun v hv => hv.imp fun _ => (satake _).mpr, ?_⟩
    intro v σ hs hk
    obtain ⟨α, _, _, e⟩ := r.eigen v σ ((component _).mp hs) hk
    exact ⟨α, (satake _).mpr ((e α).mpr rfl)⟩
  · intro n hn
    have e (π : Global (completions F) n) (ρ : Z W.K →ₜ* GLC n) :
        Matches (fun i => atlas (W.atlas i)) W.frob π ρ ↔
          Carta.LanglandsCorrespondence.Matches W.atlas W.frob π ρ :=
      and_congr (cusp _) (and_congr Iff.rfl
        (Filter.eventually_congr (Filter.Eventually.of_forall fun _ => satake _)))
    have r := h n hn
    constructor
    · intro π hp
      obtain ⟨ρ, hm⟩ := r.toMatrix π ((cusp _).mp hp)
      exact ⟨ρ, (e π ρ).mpr hm⟩
    · intro ρ hr
      obtain ⟨π, hm⟩ := r.toCusp ρ hr
      exact ⟨π, (e π ρ).mpr hm⟩
    · intro π τ ρ σ hp ht
      exact r.classes π τ ρ σ ((e π ρ).mp hp) ((e τ σ).mp ht)
    · intro π ρ hp v
      obtain ⟨hu, he⟩ := r.unramified π ρ ((e π ρ).mp hp) v
      have u : Unramified (atlas (W.atlas n)) π v ↔
          Carta.LanglandsCorrespondence.Unramified (W.atlas n) π v :=
        exists_congr fun _ => satake _
      exact ⟨u.trans hu, fun hv => (satake _).mpr (he (u.mp hv))⟩

end OAI.NumberTheory.Langlands.Challenges
