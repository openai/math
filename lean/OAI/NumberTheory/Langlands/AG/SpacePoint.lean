module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Underlying topological space of a space

For a space `X` (a functor on rings), its set of points `X.Pt` is the colimit
of `PrimeSpectrum A` over all `A`-points of `X`. We give it the final topology.
For `X = Spec A` this naturally agrees with `PrimeSpectrum A` itself.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

/-- Comap on prime spectra associated to a morphism of commutative algebras. -/
def primeMap (φ : A ⟶ B) : PrimeSpectrum B → PrimeSpectrum A :=
  PrimeSpectrum.comap φ.hom.toRingHom

lemma mem_primeMap (φ : A ⟶ B) (p : PrimeSpectrum B) (a : A) :
    a ∈ (primeMap φ p).asIdeal ↔ φ a ∈ p.asIdeal :=
  Iff.rfl

@[simp] lemma primeMap_id (p : PrimeSpectrum A) : primeMap (𝟙 A) p = p := rfl

@[simp] lemma primeMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) (p : PrimeSpectrum C) :
    primeMap (φ ≫ ψ) p = primeMap φ (primeMap ψ p) :=
  rfl

@[fun_prop]
lemma continuous_primeMap (φ : A ⟶ B) : Continuous (primeMap φ) :=
  PrimeSpectrum.continuous_comap _

namespace Space

variable {X Y Z : Space k}

/-- Representative for a point. -/
structure PointRep (X : Space k) where
  A : CommAlgCat.{0} k
  x : X A
  p : PrimeSpectrum A


def PointRep.Rel (a b : PointRep X) : Prop :=
  ∃ φ : a.A ⟶ b.A, X.map φ a.x = b.x ∧ primeMap φ b.p = a.p

/-- Underlying topological space. -/
def Pt (X : Space k) : Type 1 :=
  Quot (PointRep.Rel (X := X))

/-- The continuous map from `PrimeSpectrum A` induced by an `A`-point. -/
def point (x : X A) (p : PrimeSpectrum A) : X.Pt :=
  Quot.mk _ ⟨A, x, p⟩

@[simp]
lemma point_map (φ : A ⟶ B) (x : X A) (p : PrimeSpectrum B) :
    point (X.map φ x) p = point x (primeMap φ p) :=
  (Quot.sound (r := PointRep.Rel (X := X)) ⟨φ, rfl, rfl⟩).symm

@[elab_as_elim, induction_eliminator, cases_eliminator]
lemma Pt.inductionOn {motive : X.Pt → Prop} (x : X.Pt)
    (point : ∀ A (y : X A) (p), motive (Space.point y p)) : motive x :=
  Quot.inductionOn x (fun a => point a.A a.x a.p)

variable {T : Type*}

/-- Define a map on points by defining it on representatives. -/
def Pt.lift (F : ∀ {A} (_ : X A), PrimeSpectrum A → T)
    (naturality : ∀ {A B} (φ : A ⟶ B) (x : X A) p,
      F (X.map φ x) p = F x (primeMap φ p)) :
    X.Pt → T :=
  Quot.lift (fun a : PointRep X => F a.x a.p) (by
    rintro a b ⟨φ, hφ, e⟩
    rw [← hφ, naturality, e])


@[simp]
lemma Pt.lift_point (F : ∀ {A} (_ : X A), PrimeSpectrum A → T)
    (naturality) (x : X A) (p) :
    Pt.lift F naturality (point x p) = F x p :=
  rfl

/-- The final topology with respect to the family of maps `point x`. -/
instance : TopologicalSpace X.Pt where
  IsOpen S := ∀ ⦃A⦄ (x : X A), IsOpen (point x ⁻¹' S)
  isOpen_univ := fun _ _ => isOpen_univ
  isOpen_inter _ _ h h' _ x := (h x).inter (h' x)
  isOpen_sUnion S h A x := by
    rw [Set.sUnion_eq_biUnion, Set.preimage_iUnion]
    exact isOpen_iUnion fun s => by
      rw [Set.preimage_iUnion]
      exact isOpen_iUnion fun hs => h s hs x

lemma pt_isOpen (S : Set X.Pt) :
    IsOpen S ↔ ∀ ⦃A⦄ (x : X A), IsOpen (point x ⁻¹' S) :=
  Iff.rfl

lemma pt_isClosed (S : Set X.Pt) :
    IsClosed S ↔ ∀ ⦃A⦄ (x : X A), IsClosed (point x ⁻¹' S) := by
  simp only [← isOpen_compl_iff, pt_isOpen, Set.preimage_compl]

@[fun_prop]
lemma continuous_point (x : X A) : Continuous (point x) :=
  continuous_def.mpr fun S h => (pt_isOpen S).mp h x

lemma pt_continuous [TopologicalSpace T] (F : X.Pt → T) :
    Continuous F ↔ ∀ ⦃A⦄ (x : X A), Continuous (F ∘ point x) :=
  ⟨fun h _ x => h.comp (continuous_point x), fun h =>
    continuous_def.mpr fun _ hS => (pt_isOpen _).mpr fun _ x => hS.preimage (h x)⟩

/-- Map on underlying points. -/
def ptMap (f : X ⟶ Y) : X.Pt → Y.Pt :=
  Pt.lift (fun x => point (f.app x)) (by simp)

@[simp]
lemma ptMap_point (f : X ⟶ Y) (x : X A) (p) :
    ptMap f (point x p) = point (f.app x) p :=
  rfl

@[fun_prop]
lemma continuous_ptMap (f : X ⟶ Y) : Continuous (ptMap f) :=
  (pt_continuous _).mpr fun _ x => continuous_point (f.app x)

@[simp]
lemma ptMap_id (x : X.Pt) : ptMap (𝟙 X) x = x := by cases x; rfl

@[simp]
lemma ptMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.Pt) :
    ptMap (f ≫ g) x = ptMap g (ptMap f x) := by cases x; rfl

@[simp]
lemma ptMap_hom_inv (e : X ≅ Y) (y : Y.Pt) : ptMap e.hom (ptMap e.inv y) = y := by
  rw [← ptMap_comp, e.inv_hom_id, ptMap_id]

@[simp]
lemma ptMap_inv_hom (e : X ≅ Y) (x : X.Pt) : ptMap e.inv (ptMap e.hom x) = x := by
  rw [← ptMap_comp, e.hom_inv_id, ptMap_id]


/-- Homeomorphism on underlying points. -/
@[simps]
def ptHomeo (e : X ≅ Y) : X.Pt ≃ₜ Y.Pt where
  toFun := ptMap e.hom
  invFun := ptMap e.inv
  left_inv := ptMap_inv_hom e
  right_inv := ptMap_hom_inv e

/-- Points of `Spec A` are primes of `A`. -/
def ptSpec (A : CommAlgCat.{0} k) : (Spec A).Pt ≃ₜ PrimeSpectrum A where
  toFun := Pt.lift (fun x => primeMap x) (fun _ _ _ => rfl)
  invFun := point (X := Spec A) (𝟙 A)
  left_inv := by
    intro x
    cases x with
    | point B x p => exact (point_map (X := Spec A) x (𝟙 A) p).symm
  right_inv _ := rfl
  continuous_toFun := (pt_continuous _).mpr fun _ x => continuous_primeMap x
  continuous_invFun := continuous_point _

@[simp]
lemma ptSpec_point (x : (Spec A) B) (p) : ptSpec A (point x p) = primeMap x p :=
  rfl

lemma ptSpec_symm_apply (p : PrimeSpectrum A) :
    (ptSpec A).symm p = point (X := Spec A) (𝟙 A) p :=
  rfl

lemma point_spec (x : (Spec A) B) (p) :
    point x p = (ptSpec A).symm (primeMap x p) :=
  ((ptSpec A).symm_apply_apply _).symm

@[simp]
lemma ptSpec_ptMap (φ : A ⟶ B) (x : (Spec B).Pt) :
    ptSpec A (ptMap (Spec.map φ) x) = primeMap φ (ptSpec B x) := by
  cases x
  rfl


lemma ptMap_ptSpec_symm (φ : A ⟶ B) (p) :
    ptMap (Spec.map φ) ((ptSpec B).symm p) = (ptSpec A).symm (primeMap φ p) :=
  (ptSpec A).injective (by simp)

@[simp]
lemma ptMap_ofPoint (x : X A) (t : (Spec A).Pt) :
    ptMap (ofPoint x) t = point x (ptSpec A t) := by
  cases t with
  | point B φ p => exact point_map φ x p

lemma range_ptMap_ofPoint (x : X A) :
    Set.range (ptMap (ofPoint x)) = Set.range (point x) := by
  rw [show ptMap (ofPoint x) = point x ∘ ptSpec A by funext; exact ptMap_ofPoint _ _,
    Set.range_comp, Set.range_eq_univ.mpr (ptSpec A).surjective, Set.image_univ]

end Space
end OAI.NumberTheory.Langlands.AG
