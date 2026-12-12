import OAI.CategoryTheory.BigradedDG.Morita.MultivariableFunctors
import OAI.CategoryTheory.DG.Denominators

/-!
Polynomial actions on endomorphism algebras determine denominator families and their localizations.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option genInjectivity false

variable {I J K : Type}

/-- Polynomial action. -/
@[ext] structure PolynomialAction (P : Type) (A : Morita.IndexedCategory I) where
  eval (i) : Morita.PolynomialRing P →ₐ[ℂ] Morita.DegreeZeroEnd A i

namespace PolynomialAction

variable {P Q : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable (T : PolynomialAction P A)

abbrev action (i : I) : Morita.PolynomialRing P →ₐ[ℂ] Morita.CohomologyEnd A i :=
  (Morita.degreeZeroSubalgebra _ _).val.comp (T.eval i)

abbrev cls (i : I) (p : Morita.PolynomialRing P) : A.cohomHom i i := (T.eval i p).cls

abbrev var (i : I) (s : P) : A.cohomHom i i := T.cls i (MvPolynomial.X s)

theorem grade (i : I) (p : Morita.PolynomialRing P) : Morita.Homogeneous 0 (T.cls i p) :=
  (T.eval i p).gr

def Central : Prop := ∀ p {i j} (x : A.cohomHom i j), T.cls j p ⋄ x = x ⋄ T.cls i p

def AlmostCentral : Prop := ∀ p i j, A.LocallyNilpotentCommutator (T.cls i p) (T.cls j p)

theorem Central.almostCentral {T : PolynomialAction P A} (h : T.Central) : T.AlmostCentral := by
  intro p i j x
  use 1
  rw [Function.iterate_one]
  exact sub_eq_zero.mpr (h p x)

abbrev central (z : P → A.bundled.Center) : PolynomialAction P A where
  eval i := (Morita.BundledCategory.Center.proj A.bundled i).comp (MvPolynomial.aeval z)

theorem central_central (z : P → A.bundled.Center) :
    (central z).Central :=
  fun p _ _ x => (MvPolynomial.aeval z p).nat x

theorem central_var (z : P → A.bundled.Center) (i) (s) :
    (central z).var i s = (z s).cls i := by
  change (MvPolynomial.aeval z (MvPolynomial.X s)).cls i = _
  rw [MvPolynomial.aeval_X]

abbrev actionFamily : Morita.PolynomialRing P →ₐ[ℂ] Morita.EndFamily A := AlgHom.pi T.action

abbrev denominatorImage (D : Set (Morita.PolynomialRing P)) : Set (Morita.EndFamily A) :=
  T.actionFamily '' D

theorem AlmostCentral.ore {T : PolynomialAction P A} (h : T.AlmostCentral)
    (D : Submonoid (Morita.PolynomialRing P)) :
    Morita.OreSystem (T.denominatorImage D) where
  one_mem := ⟨_, D.one_mem, map_one _⟩
  mul_mem := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨_, D.mul_mem hp hq, map_mul ..⟩
  comm := by
    rintro _ _ ⟨p, _, rfl⟩ ⟨q, _, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  degree := by
    rintro _ ⟨p, _, rfl⟩
    exact ⟨0, by rw [mul_zero, neg_zero]; exact fun _ => T.grade ..⟩
  locallyNilpotent := by rintro _ ⟨p,_,rfl⟩; exact h p

abbrev sub (f : J → I) : PolynomialAction P (A.restrict f) where
  eval j := T.eval (f j)

abbrev precomp (e : Morita.PolynomialRing Q →ₐ[ℂ] Morita.PolynomialRing P) :
    PolynomialAction Q A where
  eval i := (T.eval i).comp e

abbrev rename (u : Q → P) := T.precomp (MvPolynomial.rename u)

theorem var_rename (u : Q → P) (i) (s) :
    (T.rename u).var i s = T.var i (u s) := by
  change T.cls _ (MvPolynomial.rename u (MvPolynomial.X s)) = _
  rw [MvPolynomial.rename_X]

theorem denominatorImage_precomp (e : Morita.PolynomialRing Q →ₐ[ℂ] Morita.PolynomialRing P) (D) :
    (T.precomp e).denominatorImage D = T.denominatorImage (e '' D) := by
  rw [denominatorImage, denominatorImage, Set.image_image]
  rfl

variable {T}

theorem Central.sub (h : T.Central) (f : J → I) : (T.sub f).Central :=
  fun _ _ _ _ => h _ _

theorem AlmostCentral.sub (h : T.AlmostCentral) (f : J → I) : (T.sub f).AlmostCentral :=
  fun _ _ _ => h _ _ _

theorem AlmostCentral.precomp (h : T.AlmostCentral)
    (e : Morita.PolynomialRing Q →ₐ[ℂ] Morita.PolynomialRing P) :
    (T.precomp e).AlmostCentral :=
  fun _ => h _

section Pays
variable (T) (U : PolynomialAction P B) {f : I → J}

def PreservedBy (g : Morita.QuasiFunctor A B f) : Prop :=
  ∀ i p, g.mapCohomology (T.cls i p) = U.cls (f i) p

variable {T U}

theorem preservedBy_of_var {g : Morita.QuasiFunctor A B f}
    (h : ∀ i s, g.mapCohomology (T.var i s) = U.var (f i) s) : T.PreservedBy U g := by
  intro i p
  have e : (g.onEnd₀ i).comp (T.eval i) = U.eval (f i) :=
    MvPolynomial.algHom_ext (fun s => Morita.DegreeZeroEnd.unique (h i s))
  exact congrArg Morita.DegreeZeroEnd.cls (DFunLike.congr_fun e p)

open Function

theorem PreservedBy.almostCentral_iff {g : Morita.QuasiFunctor A B f}
    (h : T.PreservedBy U g) (ff : g.FullyFaithful) :
    T.AlmostCentral ↔ (U.sub f).AlmostCentral := by
  unfold AlmostCentral
  refine forall_congr' fun p => forall_congr' fun i => forall_congr' fun j => ?_
  change _ ↔ B.LocallyNilpotentCommutator (U.cls (f i) p) (U.cls (f j) p)
  have semi : Semiconj (g.mapCohomology (i := i) (i' := j))
      (fun z => T.cls j p ⋄ z - z ⋄ T.cls i p)
      (fun z => U.cls (f j) p ⋄ z - z ⋄ U.cls (f i) p) := by
    intro x; rw [map_sub, g.mapCohomology_mul, g.mapCohomology_mul, h _ _, h _ _]
  constructor
  · intro near y
    obtain ⟨x, rfl⟩ := (ff i j).surjective y
    obtain ⟨n, e⟩ := near x
    use n; rw [← semi.iterate_right n x, e, map_zero]
  · intro near x
    obtain ⟨n, e⟩ := near (g.mapCohomology x)
    use n; apply (ff i j).injective
    rw [semi.iterate_right n x, e, map_zero]

end Pays

variable (T)

abbrev denominator (i : I) (p : Morita.PolynomialRing P) : HomogeneousClass A.toCategory :=
  ⟨i, i, 0, T.cls i p, T.grade i p⟩

def denominators (D : Set (Morita.PolynomialRing P)) : Denominators A.toCategory :=
  {d | ∃ i p, p ∈ D ∧ T.denominator i p = d}

open _root_.CategoryTheory

theorem inverts_denominators {W : DGCat} (g : A.toCategory ⟶ W) (D) :
    InvertsClasses (T.denominators D) g ↔
      ∀ i (p) (_ : p ∈ D), ((T.denominator i p).map g).Invertible := by
  constructor
  · exact fun h i p hp => h _ ⟨i, p, hp, rfl⟩
  · rintro h _ ⟨i, p, hp, rfl⟩; exact h i p hp

theorem denominator_unit {g : Morita.DGFunctor A B} (i : I) (p : Morita.PolynomialRing P) :
    ((T.denominator i p).map (B := B.toCategory) g).Invertible ↔
      IsUnit ((Morita.toQuasiFunctor g).onEnd i (T.action i p)) := by
  change Morita.IsInvertible (A := B) (mapH (g.map i i) (T.cls i p)) ↔ _
  rw [← Morita.toQuasiFunctor_cohomology, Morita.invertible_iff_isUnit]
  rfl

theorem inverts_closure {W : DGCat} (g : A.toCategory ⟶ W) (D) :
    InvertsClasses (T.denominators (Submonoid.closure D)) g ↔ InvertsClasses
      (T.denominators D) g := by
  rw [inverts_denominators, inverts_denominators]
  constructor
  · exact fun h i p hp => h i p (Submonoid.subset_closure hp)
  intro h i p hp
  let g' : Morita.DGFunctor A (Morita.IndexedCategory.ofCategory W) := g
  apply (T.denominator_unit (g := g') i p).mpr
  suffices ((Submonoid.closure D) ≤
      (IsUnit.submonoid _).comap (((Morita.toQuasiFunctor g').onEnd i).comp (T.action i))) from this hp
  exact Submonoid.closure_le.mpr fun q k => (T.denominator_unit ..).mp (h i q k)

theorem inverts_denominators_iUnion {W : DGCat} (g : A.toCategory ⟶ W)
    {X : Type} (D : X → Set (Morita.PolynomialRing P)) :
    InvertsClasses (T.denominators (⋃ x, D x)) g ↔ ∀ x, InvertsClasses
      (T.denominators (D x)) g := by
  simp_rw [inverts_denominators, Set.mem_iUnion]
  constructor
  · exact fun h x i p k => h i p ⟨x, k⟩
  · rintro h i p ⟨x, k⟩; exact h x i p k

variable {T} {U : PolynomialAction P B} {g : Morita.DGFunctor A B}

theorem PreservedBy.map_denominator (h : T.PreservedBy U (Morita.toQuasiFunctor g)) (i p) :
    (T.denominator i p).map g = U.denominator (g.obj i) p := by
  refine HomogeneousClass.ext rfl rfl rfl (heq_of_eq ?_)
  change mapH _ (T.cls i p) = _
  rw [← Morita.toQuasiFunctor_cohomology, h i p]

theorem PreservedBy.image_denominators (h : T.PreservedBy U (Morita.toQuasiFunctor g))
    (hs : Function.Surjective g.obj) (D) :
    (T.denominators D).image g = U.denominators D := by
  ext d
  constructor
  · rintro ⟨_, ⟨i, p, k, rfl⟩, rfl⟩; exact ⟨_, p, k, (h.map_denominator ..).symm⟩
  · rintro ⟨j, p, k, rfl⟩
    obtain ⟨i, rfl⟩ := hs j
    exact ⟨T.denominator i p, ⟨i, p, k, rfl⟩, h.map_denominator i p⟩

theorem preservedBy_pick (T : PolynomialAction P A) (f : J → I) :
    (T.sub f).PreservedBy T (Morita.toQuasiFunctor (A.inclusionFunctor f)) := by
  intro i p
  rw [Morita.toQuasiFunctor_cohomology]
  rw [Morita.IndexedCategory.inclusionFunctor, mapH_id]
  rfl

private theorem iso_inv {i j : I} (l : Morita.CohomologyIso A i j) {a : A.cohomHom i i}
    {b : A.cohomHom j j} (h : l.Square l a b) (ha : Morita.IsInvertible a) :
      Morita.IsInvertible b := by
  rw [h.unique (l.transportHom_square l _)]
  obtain ⟨c, h₁, h₂⟩ := ha
  exact ⟨l.transportHom l c, by rw [← l.transportHom_mul, h₁, l.transportHom_one],
    by rw [← l.transportHom_mul, h₂, l.transportHom_one]⟩

theorem Central.denominator_iso (h : T.Central) {i j} (l : Morita.CohomologyIso A i j)
    (p) (g : Morita.DGFunctor A B) (u : ((T.denominator i p).map (B := B.toCategory)
          g).Invertible) :
    ((T.denominator j p).map (B := B.toCategory) g).Invertible := by
  have sq : l.Square l (T.cls i p) (T.cls j p) := (h p l.val).symm
  change Morita.IsInvertible (A := B) (mapH _ (T.cls i p)) at u
  change Morita.IsInvertible (A := B) (mapH _ (T.cls j p))
  rw [← Morita.toQuasiFunctor_cohomology] at u ⊢
  exact iso_inv _ (sq.map (Morita.toQuasiFunctor g)) u

theorem PreservedBy.inverts_image (h : T.PreservedBy U (Morita.toQuasiFunctor g))
    (hs : ∀ j, ∃ i, Nonempty (Morita.CohomologyIso B (g.obj i) j)) (e : U.Central)
    (D) {W : DGCat} (r : B.toCategory ⟶ W) :
    InvertsClasses ((T.denominators D).image g) r ↔ InvertsClasses (U.denominators D) r := by
  rw [← invertsClasses_comp (B := B.toCategory) g r, inverts_denominators, inverts_denominators]
  simp_rw [HomogeneousClass.map_comp, h.map_denominator]
  constructor
  · intro k j p hp
    obtain ⟨i, ⟨l⟩⟩ := hs j
    exact e.denominator_iso (B := Morita.IndexedCategory.ofCategory W) l p r (k i p hp)
  · exact fun k _ => k _

end PolynomialAction

end SlotAction

end

end OAI.Geometry.ExoticSphere
