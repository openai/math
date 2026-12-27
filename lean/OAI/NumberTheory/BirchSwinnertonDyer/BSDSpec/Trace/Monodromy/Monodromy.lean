module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceComponent


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian Filter

namespace Monodromy

/-- Subrepresentation fixed by the commutator subgroup (the largest subrepresentation
with abelian image). -/
def ab {G : Type} [Group G] (V : Rho G) : Rho G :=
  Rho.of (V.ρ.toInvariants (commutator G))

variable {K : Type} [Field K] [NumberField K]

/-- Allowed weights: start with representations of pure integral Frobenius spectra,
then allow sums, duals, Tate twists, subquotients. -/
inductive Weighted (F : Frame K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : Rho (Galois K) → Prop
  | pure (V : Rho (Galois K)) (w : ℕ)
      (h : ∀ᶠ v in cofinite, PureAt ⊤ (F.q v) w (V.roots (F.frob v))) :
      Weighted F ℓ V
  | prod {V W} : Weighted F ℓ V → Weighted F ℓ W → Weighted F ℓ (V.prod W)
  | dual {V} : Weighted F ℓ V → Weighted F ℓ V.dual
  | twist {V} (i : ℤ) :
      Weighted F ℓ V → Weighted F ℓ (V.twist ((zpowGroupHom i).comp (cyclo K ℓ)))
  | sub {V W : Rho (Galois K)} (f : V.ρ.IntertwiningMap W.ρ) :
      Function.Injective f → Weighted F ℓ W → Weighted F ℓ V
  | quot {V W : Rho (Galois K)} (f : W.ρ.IntertwiningMap V.ρ) :
      Function.Surjective f → Weighted F ℓ W → Weighted F ℓ V

/-- Power sums of eigenvalues in E (i.e., the monic polynomial with these roots is over E). -/
def Rational (E : IntermediateField ℚ ℂ) (Λ : Multiset ℂ) : Prop :=
  ∀ n : ℕ, (Λ.map (· ^ n)).sum ∈ E

/-- A realization with cofinite E-rationality. -/
structure Realization (F : Frame K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (E : IntermediateField ℚ ℂ) (V : Rho (Galois K)) : Prop where
  semisimple : V.Semisimple
  weak : Weak ℓ V.char
  unram : ∀ᶠ v in cofinite, F.inertia v ≤ V.ρ.ker
  weighted : Weighted F ℓ V
  finite : FiniteDimensional ℚ E
  rational : ∀ᶠ v in cofinite, Rational E (V.roots (F.frob v))

/-- Monodromy group (identity component only). -/
def group {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Galois K →* GL n ℂ) : Subgroup (GL n ℂ) :=
  component (zcl ρ.range)

/-- Conclusions on the connected monodromy groups.
Regular isomorphism; if irreducible, conjugacy as subgroups. -/
def GroupMatch {n : Type} [Fintype n] [DecidableEq n] (M N : Subgroup (GL n ℂ)) : Prop :=
  ((Rho.ofGL M.subtype).Irred ↔ (Rho.ofGL N.subtype).Irred) ∧
  ∃ e : M ≃* N, RegularMap e ∧ RegularMap e.symm ∧
    ((Rho.ofGL M.subtype).Irred → ∃ P : GL n ℂ, ∀ x : M, (e x : GL n ℂ) = P * (x : GL n ℂ) * P⁻¹)

/-- Compatibility conclusion (applied to the abelian parts). -/
def Match (F : Frame K) (ℓ ℓ' : Nat.Primes) (E : IntermediateField ℚ ℂ)
    (X Y : Rho (Galois K)) : Prop :=
  ∀ v, F.p v ≠ ℓ → F.p v ≠ ℓ' →
    (F.inertia v ≤ X.ρ.ker ↔ F.inertia v ≤ Y.ρ.ker) ∧
    (F.inertia v ≤ X.ρ.ker →
      X.roots (F.frob v) = Y.roots (F.frob v) ∧ Rational E (X.roots (F.frob v)))

def Claim (F : Frame K) : Prop :=
  ∀ (ℓ ℓ' : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ] (E : IntermediateField ℚ ℂ),
    -- The abelian part
    (∀ V W : Rho (Galois K),
      Realization F ℓ E V → Realization F ℓ' E W → AgreeRoots F V W →
        Match F ℓ ℓ' E (ab V) (ab W)) ∧
    -- The connected monodromy group
    (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ ρ' : Galois K →* GL n ℂ),
      Realization F ℓ E (Rho.ofGL ρ) → Realization F ℓ' E (Rho.ofGL ρ') →
      AgreeRoots F (Rho.ofGL ρ) (Rho.ofGL ρ') →
        GroupMatch (group ρ) (group ρ'))

def Goal (F : Framing) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Claim (F K)

end Monodromy

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
