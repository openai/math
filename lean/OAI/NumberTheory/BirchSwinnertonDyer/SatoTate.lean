module

public import Mathlib
public import OAI.NumberTheory.BirchSwinnertonDyer.FrobeniusData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Sato
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Goal

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Equidistribution

open Abelian Matrix Filter MeasureTheory
open scoped Topology

/-- Scalar extension map from ℤℓ. -/
def scalar (v : View) : ℤ_[v.ℓ] →+* ℂ :=
  (algebraMap ℚ_[v.ℓ] ℂ).comp (algebraMap ℤ_[v.ℓ] ℚ_[v.ℓ])

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Kernel of a character as a subgroup of `GL`. -/
abbrev charKer {M : Subgroup (GL n ℂ)} (χ : M →* ℂ) : Subgroup (GL n ℂ) :=
  χ.ker.map M.subtype

/-- `U` is a maximal compact subgroup of `M`. -/
def IsMaxCompact (M U : Subgroup (GL n ℂ)) : Prop :=
  U ≤ M ∧ IsCompact (U : Set (GL n ℂ)) ∧
    ∀ H : Subgroup (GL n ℂ), H ≤ M → IsCompact (H : Set (GL n ℂ)) → U ≤ H → H ≤ U

/-- `y` is the semisimple part of `x`. -/
def Jordan (x y : GL n ℂ) : Prop :=
  ∀ z : ℂ, ∀ v ∈ Module.End.maxGenEigenspace (Matrix.toLin' x.val) z,
    (Matrix.toLin' y.val) v = z • v

/-- The normalized element belongs to N and its Jordan semisimple part
has N-conjugacy class intersecting U in precisely the U-class of u. -/
def ClassAt (N : Subgroup (GL n ℂ)) {U : Subgroup (GL n ℂ)}
    (q : ℕ) (g : GL n ℂ) (u : U) : Prop :=
  ∃ x y : N, (Real.sqrt q : ℂ) • x.val.val = g.val ∧ Jordan x.val y.val ∧
    ∀ u' : U, IsConj u u' ↔ ∃ k : N, (k * y * k⁻¹).val = u'.val

variable {K : Type} [Field K]

/-- Bases for the Tate modules, with the Galois actions in these bases. -/
structure TateBases (A : Points K) where
  n : ℕ
  t (ℓ : Nat.Primes) : (Fin n → ℤ_[ℓ]) ≃+ tate A ℓ
  linear (ℓ : Nat.Primes) (a : ℤ_[ℓ]) (x) (r : ℕ) :
    (t ℓ (a • x)).val r = (a.toZModPow r).val • (t ℓ x).val r
  rhoZ (ℓ : Nat.Primes) : Galois K →* GL (Fin n) ℤ_[ℓ]
  action (ℓ g x) :
    t ℓ ((rhoZ ℓ g).val *ᵥ x) = onTate (A.act g) (t ℓ x)

def TateBases.rho {A : Points K} (b : TateBases A) (c : View) : Galois K →* GL (Fin b.n) ℂ :=
  (GeneralLinearGroup.map (scalar c)).comp (b.rhoZ c.ℓ)

/-- For any abelian variety over a number field, the normalized Frobenius
classes are equidistributed for the pushforward of Haar probability on a
maximal compact subgroup of the kernel of the cyclotomic character.
The same classes work for all ℓ-adic realizations away from the residue
characteristic and finitely many exceptional primes. -/
theorem sato_tate (K : Type) [Field K] [NumberField K] :
    (∀ ℓ : Nat.Primes, Nonempty (Algebra ℚ_[ℓ] ℂ)) ∧
    ∃ F : FrobeniusData K, ∀ A : Points K, A.IsAV → ∃ b : TateBases A, 0 < b.n →
      ∃ (M : Subgroup (GL (Fin b.n) ℂ)) (χ : M →* ℂ) (j : View → Galois K →* M),
        OverQ M ∧ (⇑χ) ∈ reg M ∧
        (∀ c, M.subtype.comp (j c) = b.rho c ∧ ZDense M (Set.range (j c)) ∧
          χ.comp (j c) = cyclo K c.ℓ) ∧
        (∃ U, IsMaxCompact (charKer χ) U) ∧
        ∀ U, IsMaxCompact (charKer χ) U →
        ∀ [CompactSpace U] [MeasurableSpace U] [BorelSpace U],
        ∃ u : F.V → U,
          (∀ᶠ v in cofinite, ∀ c : View, c.ℓ ≠ F.p v →
            F.inertia v ≤ (b.rho c).ker ∧ ClassAt (charKer χ) (F.q v) (j c (F.frob v)).val (u v)) ∧
          ∀ s ∈ cofinite, ∀ f : C(ConjClasses U, ℂ),
            Tendsto (fun t : ℝ =>
              let I := {v ∈ s | (F.q v : ℝ) ≤ t}
              (∑ᶠ v ∈ I, f (ConjClasses.mk (u v))) / I.ncard)
              atTop (𝓝 (∫ y, f y ∂((haarProb U).map ConjClasses.mk))) := by
  let i : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let := i.toRingHom.toAlgebra
  let ι : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨goal.1, FrobeniusData.ofFrame (canonical K), ?_⟩
  intro A hA
  obtain ⟨⟨m⟩, hm⟩ := goal.2 K A ι hA
  refine ⟨⟨m.n, m.t, m.linear, m.rhoZ, m.action⟩, ?_⟩
  intro hn
  obtain ⟨hgood, unram, M, χ, j, env, hU, law⟩ := (hm m hn).1
  refine ⟨M, χ, j, env.rational, env.regular,
    fun c => ⟨env.extends_rep c, env.dense c, env.cyclotomic c⟩, hU, ?_⟩
  intro U hu _ _ _
  obtain ⟨u, h⟩ := law U hu
  refine ⟨u, hgood.mono fun v hv c hc => ⟨unram c v hv hc, h.common c v hv hc⟩, ?_⟩
  let c : View := ⟨⟨2, Nat.prime_two⟩, Classical.choice (goal.1 _)⟩
  let := c.alg
  exact (Law.goal.distributed c.ℓ (j c) _ _ (h.regular c)).initial

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Equidistribution

end
