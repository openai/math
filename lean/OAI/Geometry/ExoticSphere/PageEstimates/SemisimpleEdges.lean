import OAI.CategoryTheory.BigradedDG.Morita.PointedBimodule

/-!
Degree-zero morphisms and additive generation. Finiteness, diagonal positivity and regularity are
preserved under passage to retracts.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

/-! Composition and linear algebra, acting on all H. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {i j k l : I}

/-- H-arrow at (0,0). -/
abbrev ZeroHom (A : Morita.IndexedCategory I) (i j : I) : Type := ↥((A.homComplex i j).coh.G 0)

lemma ZeroHom.gr (x : ZeroHom A i j) : Morita.Homogeneous 0 x.1 := x.2

def zeroComp : ZeroHom A j k →ₗ[ℂ] ZeroHom A i j →ₗ[ℂ] ZeroHom A i k :=
  LinearMap.mk₂ ℂ
    (fun x y => ⟨x.1 ⋄ y.1, show Morita.Homogeneous 0
          _ from by simpa only [zero_add] using x.gr.mul y.gr⟩)
    (fun x y z => Subtype.ext (map_add (A.mul.flip z.1) x.1 y.1))
    (fun r x y => Subtype.ext (map_smul (A.mul.flip y.1) r x.1))
    (fun x y z => Subtype.ext (map_add (A.mul x.1) y.1 z.1))
    (fun r x y => Subtype.ext (map_smul (A.mul x.1) r y.1))

scoped infixr:70 " ⬗ " => PageEstimates.zeroComp

def zeroId (i : I) : ZeroHom A i i := ⟨_, A.one_degree _⟩

lemma val_zeroComp (x : ZeroHom A j k) (y : ZeroHom A i j) :
    (x ⬗ y).1 = x.1 ⋄ y.1 := rfl

lemma zeroHom_assoc (x : ZeroHom A k l) (y : ZeroHom A j k) (z : ZeroHom A i j) :
    (x ⬗ y) ⬗ z = x ⬗ y ⬗ z :=
  Subtype.ext (Morita.cohomComp_assoc x.1 y.1 z.1)

lemma unit_zeroHom (x : ZeroHom A i j) : zeroId j ⬗ x = x :=
  Subtype.ext (Morita.id_cohomComp x.1)

lemma zeroHom_unit (x : ZeroHom A i j) : x ⬗ zeroId i = x :=
  Subtype.ext (Morita.cohomComp_id x.1)

/-- Right whiskering an equality. -/
lemma zeroHom_assoc_of {x : ZeroHom A k l} {y : ZeroHom A j k} {u : ZeroHom A j l}
    (h : x ⬗ y = u) (z : ZeroHom A i j) :
    x ⬗ y ⬗ z = u ⬗ z := by rw [←zeroHom_assoc,h]

def onEdge {X Y : Cochain} (m : Morita.CohomologyMap X Y) : ↥(X.coh.G 0) →ₗ[ℂ] ↥(Y.coh.G 0) where
  toFun x := ⟨m x.1, m.map_degree (g := 0) x.2⟩
  map_add' x y := Subtype.ext (map_add m x.1 y.1)
  map_smul' a x := Subtype.ext (map_smul m a x.1)

lemma onEdge_bijective {X Y : Cochain} {m : Morita.CohomologyMap X Y} (h : Function.Bijective m) :
    Function.Bijective (onEdge m) := by
  refine ⟨fun _ _ e => Subtype.ext (h.injective (congrArg Subtype.val e)), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := h.surjective y.1
  refine ⟨⟨x, m.reflects_degree h.injective (g := 0) ?_⟩, Subtype.ext hx⟩
  rw [hx]
  exact y.2

variable {f : I → J}

def onZeroHom (F : Morita.QuasiFunctor A B f) : ZeroHom A i j →ₗ[ℂ] ZeroHom B (f i) (f j) :=
  onEdge F.mapCohomology

lemma map_unit (F : Morita.QuasiFunctor A B f) (i) : onZeroHom F (zeroId i) = zeroId (f i) :=
  Subtype.ext (F.mapCohomology_one _)

lemma map_zeroHom (F : Morita.QuasiFunctor A B f) (x : ZeroHom A j k) (y : ZeroHom A i j) :
    onZeroHom F (x ⬗ y) = onZeroHom F x ⬗ onZeroHom F y :=
  Subtype.ext (F.mapCohomology_mul x.1 y.1)

/-! ## Additive closure via id-decompositions -/

/-- A factorization summand along a class P. -/
structure Factorization (A : Morita.IndexedCategory I) (P : I → Prop) (i j : I) where
  atObj : I
  mem : P atObj
  first : ZeroHom A i atObj
  second : ZeroHom A atObj j

variable {P : I → Prop}

def Factorization.composite (s : Factorization A P i j) : ZeroHom A i j := s.second ⬗ s.first

def AdditiveClosure (A : Morita.IndexedCategory I) (P : I → Prop) (i : I) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (v : K → Factorization A P i i), ∑ k, (v k).composite = zeroId i

namespace AdditiveClosure

theorem of_split (pj : P j) (u : ZeroHom A i j) (v : ZeroHom A j i)
    (h : v ⬗ u = zeroId i) : AdditiveClosure A P i :=
  ⟨Unit, inferInstance, fun _ => ⟨j, pj, u, v⟩, by simpa [Factorization.composite]⟩

theorem single (pi : P i) : AdditiveClosure A P i :=
  of_split pi _ _ (unit_zeroHom (zeroId i))

theorem of_iso (pj : P j) (t : Morita.CohomologyIso A i j) : AdditiveClosure A P i :=
  of_split pj ⟨t.val, t.degree⟩ ⟨t.inv, t.inv_degree⟩ (Subtype.ext t.inverse_laws.2)

theorem trans {Q : I → Prop} (h : AdditiveClosure A P i)
    (q : ∀ j, P j → AdditiveClosure A Q j) : AdditiveClosure A Q i := by
  obtain ⟨K, t, v, h⟩ := h
  choose L u w hw using (fun k => q _ (v k).mem)
  refine ⟨Sigma L, inferInstance, fun e =>
    ⟨_,(w e.1 e.2).mem,(w e.1 e.2).first ⬗ (v e.1).first,
      (v e.1).second ⬗ (w e.1 e.2).second⟩, ?_⟩
  rw [Fintype.sum_sigma]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro k _
  simp only [Factorization.composite, zeroHom_assoc, ← map_sum]
  congr 1
  simp only [← zeroHom_assoc, ← LinearMap.sum_apply, ← map_sum]
  rw [show ∑ e, (w k e).second ⬗ (w k e).first = _ from hw k,unit_zeroHom]

theorem push (F : Morita.QuasiFunctor A B f) (h : AdditiveClosure A P i) :
    AdditiveClosure B (fun j => ∃ k, P k ∧ f k = j) (f i) := by
  obtain ⟨K, t, v, h⟩ := h
  refine ⟨K, t, fun k => ⟨_, ⟨_, (v k).mem, rfl⟩,
    onZeroHom F (v k).first,onZeroHom F (v k).second⟩, ?_⟩
  simp only [Factorization.composite, ← map_zeroHom, ← map_sum]
  exact (congrArg _ h).trans (map_unit F _)

theorem image {Q : J → Prop} (F : Morita.QuasiFunctor A B f) (h : AdditiveClosure A P i)
    (q : ∀ k, P k → AdditiveClosure B Q (f k)) :
    AdditiveClosure B Q (f i) :=
  (h.push F).trans (by rintro _ ⟨k, p, rfl⟩; exact q k p)

/-- Expand via an additive property of endomorphisms. -/
theorem on_identity (h : AdditiveClosure A P i) (p : ZeroHom A i i → Prop)
    (z : p 0) (a : ∀ x y, p x → p y → p (x+y))
    (f : ∀ j, P j → ∀ (u : ZeroHom A i j) (v : ZeroHom A j i), p (v ⬗ u)) :
    p (zeroId i) := by
  obtain ⟨K, t, v, h⟩ := h
  rw [← h]
  exact Finset.sum_induction _ _ a z (fun k _ => f _ (v k).mem _ _)

theorem equiv (h : AdditiveClosure A P i) (t : Morita.CohomologyIso A j i) :
    AdditiveClosure A P j :=
  (of_iso (P := fun k => k = i) rfl t).trans (by rintro _ rfl; exact h)

end AdditiveClosure

end PageEstimates

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {i j k : I}
  {P : I → Prop}

structure FinitePositiveEdge (X : Cochain) : Prop where
  pure {g : Degree} : totalDegree g ≤ 0 → g ≠ 0 → ∀ {x : Morita.Cohomology X}, Morita.Homogeneous g x → x = 0
  fin : FiniteDimensional ℂ ↥(X.coh.G 0)

lemma FinitePositiveEdge.depth {X : Cochain} (h : FinitePositiveEdge X) :
    Morita.VanishesBelow X 0 := by
  intro g l x gx
  exact h.pure l.le (by rintro rfl; exact (lt_irrefl (0 : ℤ)) l) gx

lemma FinitePositiveEdge.of_injective {X Y : Cochain} {f : Morita.CohomologyMap X Y}
    (h : FinitePositiveEdge Y) (hf : Function.Injective f) : FinitePositiveEdge X where
  pure l ne _ hx := hf ((h.pure l ne (f.map_degree hx)).trans (map_zero f).symm)
  fin := by
    let := h.fin
    exact FiniteDimensional.of_injective (onEdge f)
      fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e))

lemma FinitePositiveEdge.of_gap {X Y : Cochain} {f : Morita.CohomologyMap X Y}
    (h : FinitePositiveEdge X) (hf : Morita.ConeBound 1 f) : FinitePositiveEdge Y where
  pure := by
    intro g l ne y gy
    obtain ⟨x, hx, rfl⟩ := hf.surj (by omega) gy
    rw [h.pure l ne hx, map_zero]
  fin := by
    let := h.fin
    refine FiniteDimensional.of_surjective (onEdge f) ?_
    intro y
    obtain ⟨x, hx, e⟩ := hf.surj (g := 0) (by decide) y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩

lemma FinitePositiveEdge.of_family {X : Cochain} {Y : I → Cochain} [Finite I]
    (f : ∀ i, Morita.CohomologyMap X (Y i)) (h : ∀ i, FinitePositiveEdge (Y i))
    (hf : ∀ x, (∀ i, f i x = 0) → x = 0) : FinitePositiveEdge X where
  pure l ne _ hx := hf _ fun i => (h i).pure l ne ((f i).map_degree hx)
  fin := by
    let : ∀ i, FiniteDimensional ℂ ↥((Y i).coh.G 0) := fun i => (h i).fin
    refine FiniteDimensional.of_injective (LinearMap.pi (fun i => onEdge (f i))) ?_
    apply (injective_iff_map_eq_zero _).mpr
    exact fun _ e => Subtype.ext (hf _ fun i => congrArg Subtype.val (congrFun e i))

lemma FinitePositiveEdge.inAddClosure (hi : AdditiveClosure A P i)
    (h : ∀ k, P k → FinitePositiveEdge (A.homComplex k j)) :
    FinitePositiveEdge (A.homComplex i j) := by
  obtain ⟨K, t, v, e⟩ := hi
  refine of_family (fun k => Morita.CohomologyMap.atRight (A.compPair ..) (v k).second.gr)
    (fun k => h _ (v k).mem) ?_
  intro x hx
  change ∀ k, x ⋄ (v k).second.1 = 0 at hx
  have e' := congrArg Subtype.val e
  rw [Submodule.coe_sum] at e'
  rw [← Morita.cohomComp_id x]
  change x ⋄ (zeroId i).1 = 0
  rw [← e', map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [Factorization.composite,val_zeroComp,← Morita.cohomComp_assoc,hx,map_zero,
    LinearMap.zero_apply]

lemma FinitePositiveEdge.outAddClosure (hj : AdditiveClosure A P j)
    (h : ∀ k, P k → FinitePositiveEdge (A.homComplex i k)) :
    FinitePositiveEdge (A.homComplex i j) := by
  obtain ⟨K, t, v, e⟩ := hj
  refine of_family (fun k => Morita.CohomologyMap.atLeft (A.compPair ..) (v k).first.gr)
    (fun k => h _ (v k).mem) ?_
  intro x hx
  change ∀ k, (v k).first.1 ⋄ x = 0 at hx
  have e' := congrArg Subtype.val e
  rw [Submodule.coe_sum] at e'
  rw [← Morita.id_cohomComp x]
  change (zeroId j).1 ⋄ x = 0
  rw [← e', map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [Factorization.composite,val_zeroComp,Morita.cohomComp_assoc,hx,map_zero]

def RegularHom (A : Morita.IndexedCategory I) (i j : I) : Prop :=
  ∀ f : ZeroHom A i j, ∃ g : ZeroHom A j i, f ⬗ g ⬗ f = f

namespace RegularHom

private def remainder (f : ZeroHom A i j) (g : ZeroHom A j i) : ZeroHom A i j :=
  f - f ⬗ g ⬗ f

private lemma annihilate (f : ZeroHom A i j) (g : ZeroHom A j i)
    (h : remainder f g = 0) : ∃ k : ZeroHom A j i, f ⬗ k ⬗ f = f :=
  ⟨g, (sub_eq_zero.mp h).symm⟩

private lemma extendRegular (f : ZeroHom A i j) (g g' : ZeroHom A j i) :
    ∃ k, remainder f k = remainder (remainder f g) g' := by
  refine ⟨g + (zeroId i - g ⬗ f) ⬗ g' ⬗ (zeroId j - f ⬗ g), ?_⟩
  rw [remainder, map_add, LinearMap.add_apply, map_add, sub_add_eq_sub_sub]
  have l : f ⬗ (zeroId i - g ⬗ f) = remainder f g := by rw [map_sub,zeroHom_unit]; rfl
  have r : (zeroId j - f ⬗ g) ⬗ f = remainder f g := by
    rw [map_sub, LinearMap.sub_apply, unit_zeroHom, zeroHom_assoc]
    rfl
  rw [zeroHom_assoc, zeroHom_assoc, r, zeroHom_assoc_of l]
  rfl

lemma inAddClosure (hi : AdditiveClosure A P i) (h : ∀ k, P k → RegularHom A k j) :
    RegularHom A i j := by
  suffices aux : ∀ f : ZeroHom A i j, ∃ g, remainder f g ⬗ zeroId i = 0 by
    intro f
    obtain ⟨g, e⟩ := aux f
    rw [zeroHom_unit] at e
    exact annihilate f g e
  refine hi.on_identity (fun u => ∀ f : ZeroHom A i j, ∃ g, remainder f g ⬗ u = 0)
    (fun _ => ⟨0, map_zero _⟩) ?_ ?_
  · intro u v a b f
    obtain ⟨g, e⟩ := a f
    obtain ⟨g', d⟩ := b (remainder f g)
    obtain ⟨k, hk⟩ := extendRegular f g g'
    refine ⟨k, ?_⟩
    rw [hk, map_add, d, add_zero, remainder, map_sub, LinearMap.sub_apply, zeroHom_assoc,
        zeroHom_assoc, e,
      map_zero, map_zero, sub_self]
  · intro k p u v f
    obtain ⟨g, e⟩ := h _ p (f ⬗ v)
    rw [zeroHom_assoc] at e
    refine ⟨v ⬗ g, ?_⟩
    have z : remainder f (v ⬗ g) ⬗ v = 0 := by
      rw [remainder, map_sub, LinearMap.sub_apply, zeroHom_assoc, zeroHom_assoc, zeroHom_assoc, e,
          sub_self]
    rw [zeroHom_assoc_of z, map_zero, LinearMap.zero_apply]

lemma outAddClosure (hj : AdditiveClosure A P j) (h : ∀ k, P k → RegularHom A i k) :
    RegularHom A i j := by
  suffices aux : ∀ f : ZeroHom A i j, ∃ g, zeroId j ⬗ remainder f g = 0 by
    intro f
    obtain ⟨g, e⟩ := aux f
    rw [unit_zeroHom] at e
    exact annihilate f g e
  refine hj.on_identity (fun u => ∀ f : ZeroHom A i j, ∃ g, u ⬗ remainder f g = 0)
    (fun _ => ⟨0, by rw [map_zero, LinearMap.zero_apply]⟩) ?_ ?_
  · intro u v a b f
    obtain ⟨g, e⟩ := a f
    obtain ⟨g', d⟩ := b (remainder f g)
    obtain ⟨k, hk⟩ := extendRegular f g g'
    refine ⟨k, ?_⟩
    rw [hk, map_add, LinearMap.add_apply, d, add_zero, remainder, map_sub, e, zeroHom_assoc_of e,
      map_zero, LinearMap.zero_apply, sub_self]
  · intro k p u v f
    obtain ⟨g, e⟩ := h _ p (u ⬗ f)
    rw [zeroHom_assoc] at e
    refine ⟨g ⬗ u, ?_⟩
    have z : u ⬗ remainder f (g ⬗ u) = 0 := by
      rw [remainder, map_sub, zeroHom_assoc, e, sub_self]
    rw [zeroHom_assoc, z, map_zero]

lemma of_zero (h : ∀ f : ZeroHom A i j, f = 0) : RegularHom A i j :=
  fun _ => ⟨0, (h _).trans (h _).symm⟩

end RegularHom

def ScalarEnd (A : Morita.IndexedCategory I) (i : I) : Prop :=
  ∀ f : ZeroHom A i i, ∃ c : ℂ, f = c • zeroId i

lemma ScalarEnd.mk (h : ∀ f : A.cohomHom i i, Morita.Homogeneous 0 f → ∃ c : ℂ, f = c • A.one i) :
    ScalarEnd A i := by
  intro f
  obtain ⟨c, e⟩ := h f.1 f.2
  exact ⟨c, Subtype.ext e⟩

lemma ScalarEnd.fin (h : ScalarEnd A i) : FiniteDimensional ℂ (ZeroHom A i i) := by
  apply FiniteDimensional.of_surjective
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (zeroId i))
  intro f
  obtain ⟨c, e⟩ := h f
  exact ⟨c, e.symm⟩

lemma ScalarEnd.regularHom (h : ScalarEnd A i) : RegularHom A i i := by
  intro f
  obtain ⟨c, rfl⟩ := h f
  refine ⟨c⁻¹ • zeroId i, ?_⟩
  by_cases hc : c = 0
  · rw [hc, zero_smul, map_zero, map_zero, LinearMap.zero_apply]
  have p : (c⁻¹ • zeroId i) ⬗ (c • zeroId i) = zeroId (A := A) i := by
    rw [map_smul, map_smul, LinearMap.smul_apply, unit_zeroHom, smul_smul]
    simp [hc]
  rw [p, zeroHom_unit]

lemma ScalarEnd.retract (h : ScalarEnd A j)
    (u : ZeroHom A i j) (v : ZeroHom A j i) (e : v ⬗ u = zeroId i) : ScalarEnd A i := by
  intro f
  obtain ⟨c, d⟩ := h (u ⬗ f ⬗ v)
  refine ⟨c, ?_⟩
  have w := congrArg (fun z => v ⬗ z ⬗ u) d
  rwa [zeroHom_assoc, zeroHom_assoc, e, zeroHom_unit, zeroHom_assoc_of e, unit_zeroHom, map_smul,
    LinearMap.smul_apply, unit_zeroHom, map_smul, e] at w

lemma ScalarEnd.of_iso (h : ScalarEnd A j) (t : Morita.CohomologyIso A i j) : ScalarEnd A i :=
  h.retract ⟨t.val, t.degree⟩ ⟨t.inv, t.inv_degree⟩ (Subtype.ext t.inverse_laws.2)

variable {f : I → J}

lemma ScalarEnd.pull (F : Morita.QuasiFunctor A B f)
    (hi : Function.Injective (F.mapCohomology (i := i) (i' := i)))
    (h : ScalarEnd B (f i)) : ScalarEnd A i := by
  intro x
  obtain ⟨c, e⟩ := h (onZeroHom F x)
  rw [← map_unit F i, ← map_smul] at e
  exact ⟨c, Subtype.ext (hi (congrArg Subtype.val e))⟩

lemma ScalarEnd.push (F : Morita.QuasiFunctor A B f) (hs : Function.Surjective
      (onZeroHom F (i := i) (j := i)))
    (h : ScalarEnd A i) : ScalarEnd B (f i) := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨c, rfl⟩ := h x
  exact ⟨c, by rw [map_smul, map_unit]⟩

/-- Pairwise edge estimate. -/
structure SemisimpleEdge (A : Morita.IndexedCategory I) (i j : I) : Prop where
  pre : FinitePositiveEdge (A.homComplex i j)
  regularHom : RegularHom A i j

namespace SemisimpleEdge

lemma inAddClosure (hi : AdditiveClosure A P i) (h : ∀ k, P k → SemisimpleEdge A k j) :
    SemisimpleEdge A i j :=
  ⟨.inAddClosure hi (fun k p => (h k p).pre), .inAddClosure hi (fun k p => (h k p).regularHom)⟩

lemma outAddClosure (hj : AdditiveClosure A P j) (h : ∀ k, P k → SemisimpleEdge A i k) :
    SemisimpleEdge A i j :=
  ⟨.outAddClosure hj (fun k p => (h k p).pre), .outAddClosure hj (fun k p => (h k p).regularHom)⟩

lemma additiveClosure {Q : I → Prop} (hi : AdditiveClosure A P i) (hj : AdditiveClosure A Q j)
    (h : ∀ k l, P k → Q l → SemisimpleEdge A k l) : SemisimpleEdge A i j :=
  inAddClosure hi fun k p => outAddClosure hj fun l q => h k l p q

lemma equiv {i' j' : I} (t : Morita.CohomologyIso A i' i) (s : Morita.CohomologyIso A j' j)
    (h : SemisimpleEdge A i j) : SemisimpleEdge A i' j' :=
  additiveClosure (.of_iso (P := fun k => k = i) rfl t)
    (.of_iso (P := fun k => k = j) rfl s) (by rintro _ _ rfl rfl; exact h)

lemma separated (h : ∀ {g : Degree}, totalDegree g ≤ 0 → ∀ {x : A.cohomHom i j},
      Morita.Homogeneous g x → x = 0) :
    SemisimpleEdge A i j := by
  have s (x : ZeroHom A i j) : x = 0 := Subtype.ext (h (by decide) x.gr)
  refine ⟨⟨fun l _ => h l, ?_⟩, .of_zero s⟩
  exact FiniteDimensional.of_surjective (0 : ℂ →ₗ[ℂ] ZeroHom A i j)
    fun x => ⟨0, (s x).symm⟩

lemma pull (F : Morita.QuasiFunctor A B f)
    (hi : Function.Injective (F.mapCohomology (i := i) (i' := j)))
    (hs : Function.Surjective (onZeroHom F (i := j) (j := i)))
    (h : SemisimpleEdge B (f i) (f j)) : SemisimpleEdge A i j := by
  refine ⟨.of_injective h.pre hi, ?_⟩
  intro x
  obtain ⟨y, e⟩ := h.regularHom (onZeroHom F x)
  obtain ⟨z, rfl⟩ := hs y
  rw [← map_zeroHom, ← map_zeroHom] at e
  exact ⟨z, Subtype.ext (hi (congrArg Subtype.val e))⟩

lemma pullFullyFaithful (F : Morita.QuasiFunctor A B f) (ff : F.FullyFaithful)
    (h : SemisimpleEdge B (f i) (f j)) : SemisimpleEdge A i j :=
  pull F (ff _ _).1 (onEdge_bijective (ff j i)).2 h

lemma push (F : Morita.QuasiFunctor A B f)
    (hb : Function.Bijective (F.mapCohomology (i := i) (i' := j)))
    (h : SemisimpleEdge A i j) : SemisimpleEdge B (f i) (f j) := by
  refine ⟨.of_gap h.pre (.of_bij hb), ?_⟩
  intro y
  obtain ⟨x, d⟩ := (onEdge_bijective hb).2 y
  obtain ⟨z, e⟩ := h.regularHom x
  change onZeroHom F x = y at d
  exact ⟨onZeroHom F z, by rw [← d, ← map_zeroHom, ← map_zeroHom, e]⟩

end SemisimpleEdge

def HasSemisimpleEdges (A : Morita.IndexedCategory I) : Prop := ∀ i j, SemisimpleEdge A i j

lemma SemisimpleEdge.projection (h : SemisimpleEdge A i i)
    (p : Submodule ℂ (ZeroHom A i i)) (right : ∀ x ∈ p, ∀ y, x ⬗ y ∈ p) :
    ∃ e ∈ p, ∀ x ∈ p, e ⬗ x = x := by
  classical
  -- First do this for finitely many targets.
  have many (s : Finset (ZeroHom A i i)) (hs : ∀ x ∈ s, x ∈ p) :
      ∃ e ∈ p, ∀ x ∈ s, e ⬗ x = x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,p.zero_mem,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨e, he, fixes⟩ := ih fun x hx => hs _ (Finset.mem_insert_of_mem hx)
      let c := zeroId i - e
      let r := c ⬗ a
      have rp : r ∈ p := by
        unfold r c
        rw [map_sub, LinearMap.sub_apply, unit_zeroHom]
        exact p.sub_mem (hs _ (Finset.mem_insert_self ..)) (right e he a)
      obtain ⟨k, hk⟩ := h.regularHom r
      refine ⟨e + r ⬗ k ⬗ c, p.add_mem he (right _ rp _), ?_⟩
      intro x hx
      rw [map_add, LinearMap.add_apply, zeroHom_assoc r, zeroHom_assoc k]
      rcases Finset.mem_insert.mp hx with rfl|hx
      · change e ⬗ x + r ⬗ k ⬗ r = _
        rw [hk]
        unfold r c
        rw [map_sub, LinearMap.sub_apply, unit_zeroHom, add_sub_cancel]
      · have z : c ⬗ x = 0 := by
          unfold c
          rw [map_sub, LinearMap.sub_apply, unit_zeroHom, fixes x hx, sub_self]
        rw [z, map_zero, map_zero, add_zero, fixes x hx]
  let : FiniteDimensional ℂ (ZeroHom A i i) := h.pre.fin
  obtain ⟨s, hs⟩ := p.fg_iff_finiteDimensional.mpr inferInstance
  obtain ⟨e, he, fixes⟩ := many s (by
    intro x hx
    rw [← hs]
    exact Submodule.subset_span hx)
  refine ⟨e, he, ?_⟩
  intro x hx
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy => exact fixes _ hy
  | zero => exact map_zero _
  | add _ _ _ _ h₁ h₂ => rw [map_add,h₁,h₂]
  | smul _ _ _ h => rw [map_smul,h]

end PageEstimates

end

end OAI.Geometry.ExoticSphere
