module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift

/-!
# Specification: H¹ comparison with étale cohomology

See `Comparison` below. We use classical étale cohomology:
ℓ-adic by inverse limit, and H¹ via derived functors (Ext),
on the big étale site.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Etale

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

abbrev J := Scheme.etaleTopology.{0}
abbrev Sh := Sheaf J Ab.{1}

scoped instance : IsGrothendieckAbelian.{1} Sh := by
  have : EssentiallySmall.{1} Scheme.{0} := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J Ab.{1}

/-- Free abelian sheaf on an object of the big site. -/
def free : Scheme.{0} ⥤ Sh :=
  uliftYoneda.{1} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf J Ab.{1}

def constant : Ab.{0} ⥤ Sh :=
  AddCommGrpCat.uliftFunctor ⋙ constantSheaf J Ab.{1}

def coeff (m : ℕ) : Sh := constant.obj (.of (ZMod m))

variable {X Y : Scheme.{0}}

/-- H¹(X,ℤ/m). -/
def FinH (X : Scheme.{0}) (m : ℕ) : Type 1 :=
  Abelian.Ext (free.obj X) (coeff m) 1

instance (X : Scheme.{0}) (m : ℕ) : AddCommGroup (FinH X m) :=
  inferInstanceAs (AddCommGroup (Abelian.Ext.{1} (free.obj X) (coeff m) 1))

/-- Pullback in finite-coefficient cohomology. -/
def pre (m : ℕ) (f : X ⟶ Y) : FinH Y m →+ FinH X m :=
  (Abelian.Ext.mk₀ (free.map f)).precomp _ (zero_add 1)

def red {m n : ℕ} (h : m ∣ n) : coeff n ⟶ coeff m :=
  constant.map (AddCommGrpCat.ofHom (ZMod.castHom h (ZMod m)).toAddMonoidHom)

/-- Reduction of coefficients in cohomology. -/
def reduce {m n : ℕ} (h : m ∣ n) : FinH X n →+ FinH X m :=
  (Abelian.Ext.mk₀ (red h)).postcomp _ (add_zero 1)

/-- H¹(X,ℤℓ): compatible sequences. -/
def H (X : Scheme.{0}) (ℓ : Nat.Primes) : AddSubgroup ((n : ℕ) → FinH X (ℓ.1 ^ n)) where
  carrier := {x | ∀ n, reduce (pow_dvd_pow ℓ.1 n.le_succ) (x (n + 1)) = x n}
  zero_mem' _ := map_zero _
  add_mem' hx hy n := by rw [Pi.add_apply, map_add, hx, hy, Pi.add_apply]
  neg_mem' hx n := by rw [Pi.neg_apply, map_neg, hx, Pi.neg_apply]

/-- Pullback in cohomology. -/
def pull {ℓ : Nat.Primes} (f : X ⟶ Y) : H Y ℓ →+ H X ℓ where
  toFun x := ⟨fun n => pre _ f (x.val n), fun n => by
    dsimp only
    rw [← x.property n]
    exact Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (free.map f)) (x.val (n+1))
      (Abelian.Ext.mk₀ (red _)) rfl rfl rfl⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

variable {K : Type} [Field K] {A : Points K} (m : A.Model)

abbrev base (K : Type) [Field K] :=
  Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))

/-- Base change of A to K̄. -/
abbrev variety := pullback m.obj.hom (base K)

def induced (f : m.obj ⟶ m.obj) : variety m ⟶ variety m :=
  pullback.map _ _ _ _ f.left (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- Automorphism from σ, via the base factor of the fiber product. -/
def galois (σ : Galois K) : variety m ⟶ variety m :=
  pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)) (𝟙 _)
    (by simp) (by
      rw [Category.comp_id, base, ← Spec.map_comp]
      congr 1
      ext a
      exact (σ.commutes a).symm)

/-- A functor-of-points endomorphism u and a representing morphism f. -/
def Represents (u : A.Hom A) (f : m.obj ⟶ m.obj) : Prop :=
  ∀ {S : Type} [CommRing S] (r : K →+* S) (x : A.pt r),
    m.equiv r (u.app r x) = m.equiv r x ≫ f

/-- Finite freeness with residue scalar action;
extending scalars recovers `H1`, intertwining the indicated operators
(compatibility expressed on generators `1 ⊗ₜ x`). -/
def Matches (ℓ : Nat.Primes) : Prop :=
  ∃ _ : Module ℤ_[ℓ] (H (variety m) ℓ),
    (∀ (a : ℤ_[ℓ]) (x : H (variety m) ℓ) (n : ℕ),
      (a • x).val n = (a.toZModPow n).val • x.val n) ∧
    Module.Free ℤ_[ℓ] (H (variety m) ℓ) ∧
    Module.Finite ℤ_[ℓ] (H (variety m) ℓ) ∧
    ∀ [Algebra ℚ_[ℓ] ℂ] (V : H1 A ℓ),
      letI := Algebra.compHom ℂ (algebraMap ℤ_[ℓ] ℚ_[ℓ])
      ∃ e : ℂ ⊗[ℤ_[ℓ]] (H (variety m) ℓ) ≃ₗ[ℂ] V.V,
        (∀ σ x, e (1 ⊗ₜ pull (galois m σ) x) = V.ρ σ (e (1 ⊗ₜ x))) ∧
        ∀ u f, Represents m u f → ∀ x, e (1 ⊗ₜ pull (induced m f) x) = V.pull u (e (1 ⊗ₜ x))

/-- The ℓ-adic étale H¹ gives the representation `H1` used for BSD and twists,
compatibly with pullback by endomorphisms. -/
def Comparison : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : Points K), A.IsAV →
    ∀ m : A.Model,
    (∀ u, ∃! f, Represents m u f) ∧ ∀ ℓ, Matches m ℓ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Etale
