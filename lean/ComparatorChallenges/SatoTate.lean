module

public import Mathlib

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

-- Use the same category instance as the scheme definitions.
attribute [-instance] CategoryTheory.catToReflQuiver

/-! ### Abelian varieties -/

/-- Points of a commutative group scheme over a ring (as yet, just data). -/
structure Points (R : Type) [CommRing R] where
  pt {S : Type} [CommRing S] : (R →+* S) → Type
  [group {S : Type} [CommRing S] (f : R →+* S) : AddCommGroup (pt f)]
  map {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T} :
    (i : S →+* T) → i.comp f = g → pt f →+ pt g

attribute [instance] Points.group

variable {R S : Type} [CommRing R] [CommRing S] {K : Type} [Field K]

namespace Points

abbrev pts (A : Points R) (S : Type) [CommRing S] [Algebra R S] := A.pt (algebraMap R S)

open AlgebraicGeometry CategoryTheory

abbrev affine (f : R →+* S) : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom f))

/-- Representation by a scheme. In particular ensures functoriality.
Schemes here and algebras of points are in universe 0. -/
structure Model (A : Points R) where
  obj : Over (Spec (.of R))
  equiv {S : Type} [CommRing S] (f : R →+* S) : A.pt f ≃ (affine f ⟶ obj)
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (h : i.comp f = g) (x : A.pt f) :
    (equiv g (A.map i h x)).left = Spec.map (CommRingCat.ofHom i) ≫ (equiv f x).left

/-- An abelian variety: a proper smooth geometrically integral
commutative group scheme over a field. -/
def IsAV (A : Points K) : Prop :=
  ∃ m : A.Model, IsProper m.obj.hom ∧ Smooth m.obj.hom ∧ GeometricallyIntegral m.obj.hom

end Points

abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

abbrev Points.geom (A : Points K) := A.pts (AlgebraicClosure K)

def Points.act (A : Points K) (σ : Galois K) : A.geom →+ A.geom :=
  A.map σ.toAlgHom.toRingHom (RingHom.ext σ.commutes)

open NumberField

abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)

section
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

end

/-! ### H¹ -/

def tate (A : Points K) (ℓ : Nat.Primes) : AddSubgroup (ℕ → A.geom) where
  carrier := {x | x 0 = 0 ∧ ∀ n, ℓ.val • x (n+1) = x n}
  zero_mem' := ⟨rfl, fun _ => smul_zero _⟩
  add_mem' := by
    rintro x y ⟨h,h'⟩ ⟨g,g'⟩
    exact ⟨by simp [h,g], fun n => by simp [smul_add, h', g']⟩
  neg_mem' := by
    rintro x ⟨h,h'⟩
    exact ⟨by simp [h], fun n => by simp [h']⟩

variable {A : Points K} {ℓ : Nat.Primes}

def onTate (u : A.geom →+ A.geom) (x : tate A ℓ) : tate A ℓ :=
  ⟨fun n => u (x.val n), by
    obtain ⟨x, h, h'⟩ := x
    exact ⟨by simp [h], fun n => by rw [← map_nsmul]; simp [h']⟩⟩

scoped instance instFactPrimeValNat_oAI (ℓ : Nat.Primes) : Fact ℓ.val.Prime := ⟨ℓ.prop⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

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

attribute [-instance] IsDomain.of_isSimpleRing in
/-- ℓ-adic cyclotomic character with scalars extended to ℂ. -/
def cyclo (K : Type) [Field K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    Galois K →* ℂ :=
  let χ := (cyclotomicCharacter (AlgebraicClosure K) ℓ.val).comp
    (MulSemiringAction.toRingAut (Galois K) (AlgebraicClosure K))
  let i := (algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  i.toMonoidHom.comp ((Units.coeHom ℤ_[ℓ]).comp χ)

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

/-- Restrictions of regular functions. -/
abbrev reg (M : Subgroup (GL n ℂ)) : Subalgebra ℂ (M → ℂ) :=
  regAlong M.subtype

/-- Dense for Zariski topology induced from `GL`. -/
def ZDense (M : Subgroup (GL n ℂ)) (S : Set M) : Prop :=
  ∀ f ∈ reg M, (∀ x ∈ S, f x = 0) → ∀ x, f x = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open MeasureTheory

/-- Haar probability, i.e., mass one. -/
def haarProb (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure ⊤

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato

open Abelian Matrix

/-- Choice of ℓ-adic realization into ℂ. -/
structure View where
  ℓ : Nat.Primes
  alg : Algebra ℚ_[ℓ] ℂ

attribute [scoped instance] View.alg

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato

open Abelian Matrix Filter MeasureTheory

set_option autoImplicit false

-- Conjugacy classes: quotient topology and its Borel sets.
scoped instance instTopologicalSpaceConjClasses_oAI (H : Type) [Group H] [TopologicalSpace H] :
    TopologicalSpace (ConjClasses H) :=
  .coinduced ConjClasses.mk inferInstance

scoped instance instMeasurableSpaceConjClassesOfTopologicalSpace_oAI (H : Type) [Group H] [TopologicalSpace H] :
    MeasurableSpace (ConjClasses H) := borel _

variable {K : Type} [Field K] [NumberField K]
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Cut out in GL by rational polynomial equations. -/
def OverQ (M : Subgroup (GL n ℂ)) : Prop :=
  ∀ x : GL n ℂ, (∀ f ∈ Algebra.adjoin ℚ (Set.range fun ij : n × n =>
    fun g : GL n ℂ => g.val ij.1 ij.2), (∀ g ∈ M, f g = 0) → f x = 0) → x ∈ M

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato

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
  sorry

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Equidistribution

end
