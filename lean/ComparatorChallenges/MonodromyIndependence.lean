module

public import Mathlib

@[expose] public noncomputable section

set_option autoImplicit false

-- Match the algebraic instances used in the representation definitions.
attribute [-instance] CommCStarAlgebra.toNormedCommRing IsDomain.of_isSimpleRing
attribute [local instance 2000] Module.Free.of_divisionRing Subspace.instModuleDualFiniteDimensional

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

variable {K : Type} [Field K]

abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

open NumberField

abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)

variable [NumberField K]

def q (v : FinitePrime K) : ℕ := v.asIdeal.absNorm

/-- A place of the algebraic closure above v, via its normalized absolute value. -/
structure Prolong (v : FinitePrime K) where
  abs : AbsoluteValue (AlgebraicClosure K) ℝ
  nonarch : IsNonarchimedean abs
  above (x : K) : abs (algebraMap _ _ x) ≤ 1 ↔ (v.valuation K) x ≤ 1
  normalization : ∀ p : Nat.Primes, p.val ∣ q v → abs p.val = (p.val : ℝ)⁻¹

namespace Prolong
variable {v : FinitePrime K} (w : Prolong v)

def Decomposition (σ : Galois K) : Prop := ∀ x, w.abs (σ x) = w.abs x

def Inertia (σ : Galois K) : Prop :=
  w.Decomposition σ ∧ ∀ x, w.abs x ≤ 1 → w.abs (σ x - x) < 1

/-- A lift of arithmetic Frobenius. -/
def Arithmetic (σ : Galois K) : Prop :=
  w.Decomposition σ ∧ ∀ x, w.abs x ≤ 1 → w.abs (σ x - x ^ q v) < 1

end Prolong

scoped instance instFactPrimeValNat_oAI (ℓ : Nat.Primes) : Fact ℓ.val.Prime := ⟨ℓ.prop⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

/-- Finite dimensional complex representation. -/
structure Rho (G : Type) [Group G] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [mod : Module ℂ carrier]
  [finite : FiniteDimensional ℂ carrier]
  ρ : Representation ℂ G carrier

namespace Rho

variable {G : Type} [Group G]

attribute [instance] addCommGroup mod finite

instance : CoeSort (Rho G) Type := ⟨carrier⟩

abbrev of {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ G E) : Rho G where
  carrier := E
  ρ := ρ

variable (V W : Rho G)

def char : G → ℂ := V.ρ.character

/-- Spectrum with algebraic multiplicities. -/
def roots (g : G) : Multiset ℂ := (V.ρ g).charpoly.roots

abbrev prod : Rho G := of (V.ρ.prod W.ρ)

abbrev dual : Rho G := of V.ρ.dual

abbrev twist (χ : G →* ℂ) : Rho G := of (E := V) {
  toFun g := χ g • V.ρ g
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, map_mul, smul_mul_smul_comm]
}

abbrev Irred : Prop := V.ρ.IsIrreducible

abbrev Semisimple : Prop := V.ρ.IsSemisimpleRepresentation

end Rho

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian

/-- Labeling (`index` is bijective) and choices of prolongations and
arithmetic Frobenius lifts for every finite prime of `K`.
`q` is the residue cardinality, `p` the underlying rational prime, and
`inertia` the inertia group at the chosen prolongation. -/
structure FrobeniusData (K : Type) [Field K] [NumberField K] where
  V : Type
  index : V ≃ FinitePrime K
  q : V → ℕ
  p : V → Nat.Primes
  prolong (v : V) : Prolong (index v)
  frob : V → Galois K
  inertia : V → Subgroup (Galois K)
  q_eq (v : V) : q v = Abelian.q (index v)
  p_dvd (v : V) : (p v).val ∣ q v
  arithmetic (v : V) : (prolong v).Arithmetic (frob v)
  mem_inertia (v : V) (σ) : σ ∈ inertia v ↔ (prolong v).Inertia σ

/-- ℓ-adic cyclotomic character with scalars extended to ℂ. -/
def cyclo (K : Type) [Field K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    Galois K →* ℂ :=
  let χ := (cyclotomicCharacter (AlgebraicClosure K) ℓ.val).comp
    (MulSemiringAction.toRingAut (Galois K) (AlgebraicClosure K))
  let i := (algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  i.toMonoidHom.comp ((Units.coeHom ℤ_[ℓ]).comp χ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open scoped BSDSpec.Abelian

/-- ℓ-adic continuity, using the weak topology from all algebraic linear
functionals over ℚ_ℓ. For compact source, equivalently the function takes
values in a finite-dimensional ℚ_ℓ-subspace and is continuous there:
if not contained in any such subspace, a linear functional can be
unbounded on the image; on finite-dimensional subspaces this is just
coordinate continuity. No ℂ topology used. -/
def Weak (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] {X : Type*} [TopologicalSpace X]
    (c : X → ℂ) : Prop :=
  ∀ f : ℂ →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Continuous (fun x => f (c x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian Filter

structure PureAt (E : IntermediateField ℚ ℂ) (q : ℕ) (w : ℕ) (Λ : Multiset ℂ) : Prop where
  moment (n : ℕ) : (Λ.map (· ^ n)).sum ∈ E
  integral : ∀ x ∈ Λ, IsIntegral ℤ x
  norm : ∀ x ∈ Λ, ∀ σ : ℂ →+* ℂ, ‖σ x‖ = (q : ℝ) ^ ((w : ℝ) / 2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Algebra generated by the entries of `x` and of its pointwise inverse. Declared
`irreducible` to control elaboration cost of expressions like `f ∈ regAlong x`;
unfold with `unfold regAlong`. -/
@[irreducible]
def regAlong {S : Type} (x : S → GL n ℂ) : Subalgebra ℂ (S → ℂ) :=
  Algebra.adjoin ℂ (
    (Set.range fun ij : n × n => fun s => (x s).val ij.1 ij.2) ∪
    (Set.range fun ij : n × n => fun s => (x s)⁻¹.val ij.1 ij.2))

/-- Regular functions on `GL`. -/
abbrev regGL (n : Type) [Fintype n] [DecidableEq n] : Subalgebra ℂ (GL n ℂ → ℂ) :=
  regAlong id

/-- Restrictions of regular functions. -/
abbrev reg (M : Subgroup (GL n ℂ)) : Subalgebra ℂ (M → ℂ) :=
  regAlong M.subtype

/-- Precomposition preserves regular functions. -/
def RegularMap {M : Subgroup (GL m ℂ)} {N : Subgroup (GL n ℂ)} (φ : M → N) : Prop :=
  ∀ f ∈ reg N, (fun g => f (φ g)) ∈ reg M

/-- Zariski closure in `GL`. -/
def zclosure (S : Set (GL n ℂ)) : Set (GL n ℂ) :=
  {g | ∀ f ∈ regGL n, (∀ x ∈ S, f x = 0) → f g = 0}

def ZClosed (S : Set (GL n ℂ)) : Prop := zclosure S ⊆ S

/-- Zariski closure as subgroup (subgroup generation here does not change the set). -/
def zcl (M : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) :=
  Subgroup.closure (zclosure M)

attribute [local instance 2000] FiniteDimensional.finiteDimensional_self in
/-- Representation in coordinates (column vector convention). -/
abbrev Rho.ofGL {G : Type} [Group G] (V : G →* GL n ℂ) : Rho G :=
  of ((Matrix.toLinAlgEquiv' (n := n) (R := ℂ)).toMonoidHom.comp
    ((Units.coeHom _).comp V))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Intersection of all relatively Zariski clopen subsets of `M` containing 1.
Criterion for `x ∈ M`: for every partition of `M` by Zariski closed sets
`A` and `B` with `1 ∈ A`, we have `x ∈ A`. -/
def componentSet (M : Subgroup (GL n ℂ)) : Set (GL n ℂ) :=
  {x | x ∈ M ∧
    ∀ A B, ZClosed A → ZClosed B →
      (M : Set (GL n ℂ)) ⊆ A ∪ B → (∀ y ∈ M, y ∈ A → y ∈ B → False) →
      1 ∈ A → x ∈ A}

/-- Identity component as a subgroup of `GL` (generation does not change the set). -/
def component (M : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) :=
  Subgroup.closure (componentSet M)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian Filter

namespace Monodromy

/-- Subrepresentation fixed by the commutator subgroup (the largest subrepresentation
with abelian image). -/
def ab {G : Type} [Group G] (V : Rho G) : Rho G :=
  Rho.of (V.ρ.toInvariants (commutator G))

variable {K : Type} [Field K] [NumberField K]

/-- Power sums of eigenvalues in E (i.e., the monic polynomial with these roots is over E). -/
def Rational (E : IntermediateField ℚ ℂ) (Λ : Multiset ℂ) : Prop :=
  ∀ n : ℕ, (Λ.map (· ^ n)).sum ∈ E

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

end Monodromy

namespace FrobeniusData

open Monodromy

variable {K : Type} [Field K] [NumberField K]

def AgreeRoots (F : FrobeniusData K) (V W : Rho (Galois K)) : Prop :=
  ∀ᶠ v in cofinite, V.roots (F.frob v) = W.roots (F.frob v)

/-- Allowed weights: start with representations of pure integral Frobenius spectra,
then allow sums, duals, Tate twists, subquotients. -/
inductive Weighted (F : FrobeniusData K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : Rho (Galois K) → Prop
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

attribute [local instance 2000] CommCStarAlgebra.toNormedCommRing in
/-- A realization with cofinite E-rationality. -/
structure Realization (F : FrobeniusData K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (E : IntermediateField ℚ ℂ) (V : Rho (Galois K)) : Prop where
  semisimple : V.Semisimple
  weak : Weak ℓ V.char
  unram : ∀ᶠ v in cofinite, F.inertia v ≤ V.ρ.ker
  weighted : Weighted F ℓ V
  finite : FiniteDimensional ℚ E
  rational : ∀ᶠ v in cofinite, Rational E (V.roots (F.frob v))

/-- Compatibility conclusion (applied to the abelian parts). -/
def Match (F : FrobeniusData K) (ℓ ℓ' : Nat.Primes) (E : IntermediateField ℚ ℂ)
    (X Y : Rho (Galois K)) : Prop :=
  ∀ v, F.p v ≠ ℓ → F.p v ≠ ℓ' →
    (F.inertia v ≤ X.ρ.ker ↔ F.inertia v ≤ Y.ρ.ker) ∧
    (F.inertia v ≤ X.ρ.ker →
      X.roots (F.frob v) = Y.roots (F.frob v) ∧ Rational E (X.roots (F.frob v)))

end FrobeniusData

namespace Monodromy

/-- For compatible semisimple realizations, the abelian parts are compatible
and the connected algebraic monodromy groups are isomorphic, with conjugacy
when their defining representations are irreducible. -/
theorem monodromy_independence (K : Type) [Field K] [NumberField K] :
    ∃ F : FrobeniusData K,
    ∀ (ℓ ℓ' : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ] (E : IntermediateField ℚ ℂ),
      -- The abelian part
      (∀ V W : Rho (Galois K),
        F.Realization ℓ E V → F.Realization ℓ' E W → F.AgreeRoots V W →
          F.Match ℓ ℓ' E (ab V) (ab W)) ∧
      -- The connected monodromy group
      (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ ρ' : Galois K →* GL n ℂ),
        F.Realization ℓ E (Rho.ofGL ρ) → F.Realization ℓ' E (Rho.ofGL ρ') →
        F.AgreeRoots (Rho.ofGL ρ) (Rho.ofGL ρ') →
          GroupMatch (group ρ) (group ρ')) := by
  sorry

end Monodromy

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

end
