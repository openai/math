module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic

/-! # Core of an algebra: right adjoint to inclusion of perfect algebras -/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]

open CategoryTheory

-- We only need this explicit model for existence.
namespace CoreAux
variable {R S : Type} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime] [ZeroCast R p]

variable (R) in
def seq : Subring (ℕ → R) where
  carrier := {x | ∀ n, pfrob R p (x (n+1)) = x n}
  one_mem' := fun _ ↦ map_one _
  mul_mem' := fun hx hy n ↦ by rw [Pi.mul_apply, map_mul, hx, hy, Pi.mul_apply]
  zero_mem' := fun _ ↦ map_zero _
  add_mem' := fun hx hy n ↦ by rw [Pi.add_apply, map_add, hx, hy, Pi.add_apply]
  neg_mem' := fun hx n ↦ by rw [Pi.neg_apply, map_neg, hx, Pi.neg_apply]

def ev (n : ℕ) : seq R p →+* R := (Pi.evalRingHom _ n).comp (seq R p).subtype

instance : PerfectRing (seq R p) p where
  bijective_frobenius := by
    apply Function.bijective_iff_has_inverse.mpr
    let shift : seq R p → seq R p := fun x ↦ ⟨fun n ↦ x.val (n+1), fun n ↦ x.2 (n+1)⟩
    refine ⟨shift, fun x ↦ ?_, fun x ↦ ?_⟩
    · refine Subtype.ext <| funext fun n ↦ ?_
      show ev p (n+1) (x ^ p) = _
      rw [map_pow]
      exact x.2 n
    · refine Subtype.ext <| funext fun n ↦ ?_
      show ev p n ((shift x)^p) = _
      rw [map_pow]
      exact x.2 n

variable [ZeroCast S p] [PerfectRing S p]

def liftAt (f : S →+* R) : ℕ → S →+* R
  | 0 => f
  | n+1 => (liftAt f n).comp (pfrobEquiv S p).symm.toRingHom

def lift (f : S →+* R) : S →+* seq R p :=
  (RingHom.pi (liftAt p f)).codRestrict _ <| fun x n ↦ by
    show liftAt p f n ((pfrobEquiv S p).symm x) ^ p = liftAt p f n x
    rw [← map_pow]
    congr 1
    exact (pfrobEquiv S p).apply_symm_apply _

lemma ext {f g : S →+* seq R p} (h : ∀ x, ev p 0 (f x) = ev p 0 (g x)) : f = g := by
  refine RingHom.ext fun x ↦ Subtype.ext <| funext fun n ↦ ?_
  show ev p n (f x) = ev p n (g x)
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    obtain ⟨y, rfl⟩ : ∃ y, y^p = x := (pfrobEquiv S p).surjective x
    simp only [map_pow]
    exact ((f y).2 n).trans <| (ih y).trans ((g y).2 n).symm

end CoreAux

@[expose] public section

/-- Data of a perfect algebra mapping universally to `A`. -/
structure CoreData (p : ℕ) (A : CommAlgCat.{0} k) where
  alg : CommAlgCat.{0} k
  perfect : PerfectRing alg p
  proj : alg ⟶ A
  universal (B : CommAlgCat.{0} k) [PerfectRing B p] (f : B ⟶ A) :
    ∃! g : B ⟶ alg, g ≫ proj = f

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

open CoreAux in
lemma coreData_nonempty (A : CommAlgCat.{0} k) : Nonempty (CoreData p A) := by
  let := (lift p (algebraMap k A)).toAlgebra
  let proj : CommAlgCat.of k (seq A p) ⟶ A :=
    CommAlgCat.ofHom ({ ev p 0 with commutes' := fun _ ↦ rfl } : seq A p →ₐ[k] A)
  refine ⟨⟨_, inferInstanceAs <| PerfectRing (seq A p) p, proj, ?_⟩⟩
  intro B _ f
  let r := lift p f.hom.toRingHom
  have hr : r.comp (algebraMap k B) = algebraMap k (seq A p) :=
    CoreAux.ext p fun x ↦ f.hom.commutes x
  let g : B →ₐ[k] seq A p := { r with commutes' := DFunLike.congr_fun hr }
  refine ⟨CommAlgCat.ofHom g, rfl, fun h hh ↦ ?_⟩
  exact CommAlgCat.hom_ext <| AlgHom.coe_ringHom_injective <|
    CoreAux.ext p fun x ↦ ConcreteCategory.congr_hom hh x

/-- A choice of perfect core data. -/
def coreData (A : CommAlgCat.{0} k) : CoreData p A := (coreData_nonempty p A).some

/-- Right adjoint to inclusion of perfect algebras, on objects. -/
def core (A : CommAlgCat.{0} k) : CommAlgCat.{0} k := (coreData p A).alg

namespace core

instance (A : CommAlgCat.{0} k) : PerfectRing (core p A) p := (coreData p A).perfect

variable {A B C : CommAlgCat.{0} k}

/-- Projection to the original algebra. -/
def proj (A : CommAlgCat.{0} k) : core p A ⟶ A := (coreData p A).proj

lemma ext [PerfectRing A p] {f g : A ⟶ core p B}
    (h : f ≫ proj p B = g ≫ proj p B) : f = g :=
  ((coreData p B).universal A _).unique h rfl

/-- Lift a morphism from a perfect algebra. -/
def lift [PerfectRing A p] (f : A ⟶ B) : A ⟶ core p B :=
  ((coreData p B).universal A f).choose

@[reassoc (attr := simp)]
lemma lift_proj [PerfectRing A p] (f : A ⟶ B) : lift p f ≫ proj p B = f :=
  ((coreData p B).universal A f).choose_spec.1

instance (A : CommAlgCat.{0} k) [PerfectRing A p] : IsIso (proj p A) :=
  ⟨lift p (𝟙 A), ext p (by simp), by simp⟩

/-- Functoriality of the perfect core. -/
def map (f : A ⟶ B) : core p A ⟶ core p B :=
  lift p (proj p A ≫ f)

@[reassoc (attr := simp)]
lemma map_proj (f : A ⟶ B) : map p f ≫ proj p B = proj p A ≫ f :=
  lift_proj ..

@[simp]
lemma map_id : map p (𝟙 A) = 𝟙 _ := ext p (by simp)

lemma map_comp (f : A ⟶ B) (g : B ⟶ C) :
    map p (f ≫ g) = map p f ≫ map p g := ext p (by simp)

@[simp] lemma map_proj_self (A : CommAlgCat.{0} k) :
    map p (proj p A) = proj p (core p A) := ext p (by simp)

end core

end

end OAI.NumberTheory.Langlands.AG
