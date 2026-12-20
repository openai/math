module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Groups
public import OAI.NumberTheory.BSD.RADCOM.EC.H.IsBC
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Cohomology of bundles

For an admissible space, cohomology of a bundle computed via Čech
cohomology on an atlas. These definitions, and induced maps, are total;
their properties will need admissibility.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}

namespace Bundle

/-- Cohomology on an admissible space. -/
abbrev H (V : Bundle X m) (n : ℕ) := Cech.HC V (Cech.fam X) n

end Bundle
namespace Cech

/-- Model for the comparison map: determined when the indicated projection is an isomorphism. -/
structure Comparison (V : Bundle X m) (T : ι → X.Sub) (n : ℕ) where
  val : HC V T n →ₗ[A] V.H n
  spec : Bijective (cRef V (.inl T (fam X)) n) →
    ∀ x, val (cRef V (.inl T (fam X)) n x) = cRef V (.inr T (fam X)) n x

open Classical in
opaque comparison (V : Bundle X m) (T : ι → X.Sub) (n : ℕ) : Comparison V T n :=
  if h : Bijective (cRef V (.inl T (fam X)) n)
  then
    let e := LinearEquiv.ofBijective _ h
    ⟨(cRef V (.inr T (fam X)) n).comp e.symm.toLinearMap,
      fun _ x => congrArg (cRef V (.inr T (fam X)) n) (e.symm_apply_apply x)⟩
  else ⟨0,fun k => (h k).elim⟩

/-- Comparison from Čech cohomology for a basic cover to intrinsic cohomology. -/
def toH (V : Bundle X m) (T : ι → X.Sub) (n : ℕ) : HC V T n →ₗ[A] V.H n :=
  (comparison V T n).val

end Cech
namespace Bundle

/-- Action of a bundle homomorphism on cohomology. -/
def Hmap {V : Bundle X m} {W : Bundle X p} {f : Matrix p m X.Fn}
    (hf : f ∈ V.hom W) (n : ℕ) : V.H n →ₗ[A] W.H n :=
  Cech.cMap _ hf n

variable (V : Bundle X m)

/-- From sections to degree-zero cohomology. -/
def toH0 : V.sects →ₗ[A] V.H 0 := Cech.cSection _ _

structure PullModel (u : Y ⟶ X) (n : ℕ) where
  val : V.H n →ₗ[A] (V.pull u).H n
  eqn (x) : val x = Cech.toH _ _ _ (Cech.cPull _ _ u n x)

opaque pullModel (u : Y ⟶ X) (n : ℕ) : PullModel V u n :=
  ⟨(Cech.toH _ _ _).comp (Cech.cPull _ _ u n),fun _ => rfl⟩

/-- Pullback on cohomology. -/
def Hpull (u : Y ⟶ X) (n : ℕ) : V.H n →ₗ[A] (V.pull u).H n :=
  (pullModel V u n).val

structure BaseModel (φ : A →+* B) (n : ℕ) where
  val : V.H n →ₛₗ[φ] (V.base φ).H n
  eqn (x) : val x = Cech.toH _ _ _ (Cech.cBase _ _ φ n x)

opaque baseModel (φ : A →+* B) (n : ℕ) : BaseModel V φ n :=
  ⟨(Cech.toH _ _ _).comp (Cech.cBase _ _ φ n),fun _ => rfl⟩

/-- Extension of scalars on cohomology. -/
def Hbase (φ : A →+* B) (n : ℕ) : V.H n →ₛₗ[φ] (V.base φ).H n :=
  (baseModel V φ n).val

/-- Cohomology vanishes outside degree `i`. -/
def Concentrated (i : ℕ) : Prop := ∀ n, n ≠ i → Subsingleton (V.H n)

/-- Vanishing of positive-degree cohomology. -/
abbrev Acyclic : Prop := V.Concentrated 0

/-- Vanishing of all cohomology. -/
def Vanishes : Prop := ∀ n, Subsingleton (V.H n)

/-- Cohomology is finite projective over `A` and commutes with any base extension. -/
structure GoodBaseChange : Prop where
  finite n : Module.Finite A (V.H n)
  projective n : Module.Projective A (V.H n)
  bc {B : Type} [CommRing B] (φ : A →+* B) (n : ℕ) : IsBC (V.Hbase φ n)

end Bundle

namespace Line

variable (L : Line X)

abbrev H (n : ℕ) := L.bundle.H n

def toH0 : L.sects →ₗ[A] L.H 0 :=
  L.bundle.toH0.comp L.sectsEquiv.toLinearMap

def Hpull (u : Y ⟶ X) (n : ℕ) : L.H n →ₗ[A] (L.pull u).H n :=
  L.bundle.Hpull u n

def Hbase (φ : A →+* B) (n : ℕ) : L.H n →ₛₗ[φ] (L.base φ).H n :=
  L.bundle.Hbase φ n

abbrev Concentrated (i : ℕ) : Prop := L.bundle.Concentrated i
abbrev Acyclic : Prop := L.bundle.Acyclic
abbrev Vanishes : Prop := L.bundle.Vanishes
abbrev GoodBaseChange : Prop := L.bundle.GoodBaseChange

/-- A line providing ample charts with cohomologically positive large powers. -/
structure Polar : Prop where
  ample : L.AmpleCover
  positive : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n • L).Acyclic ∧ (n • L).GoodBaseChange

variable {L} {M : Line X} {s : X.Fn}

lemma bundle_hom (hs : s ∈ (M-L).sects) :
    Matrix.of (fun _ _ => s) ∈ L.bundle.hom M.bundle :=
  (mem_bundle_hom L M).mpr hs

/-- Multiplication by a section on cohomology. -/
def Hmap (hs : s ∈ (M-L).sects) (n : ℕ) : L.H n →ₗ[A] M.H n :=
  Bundle.Hmap (bundle_hom hs) n

end Line

/-- In this LR setting we use "projective" to mean admitting a polarization
as above. This definition is geared toward cohomological applications. -/
class Space.Projective (X : Space A) : Prop where
  exists_polar : ∃ L : Line X, L.Polar

lemma Line.Polar.projective {L : Line X} (h : L.Polar) : X.Projective := ⟨L,h⟩

instance (priority := 100) Space.Projective.admissible [h : X.Projective] : X.Admissible := by
  obtain ⟨_,hp⟩ := h.exists_polar
  exact hp.ample.admissible

end OAI.NumberTheory.BSD.RADCOM.AG
