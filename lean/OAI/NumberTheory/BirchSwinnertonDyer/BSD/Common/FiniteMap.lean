module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Weil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Maps of curves and the projective line

* `PLine` with affine coordinates, standard parameters, order of sections.
* Over AC, a rational map from a smooth curve to a proper scheme extends.
* Over AC, a map of curves is finite and onto, or constant.
* Every curve over AC admits a finite map to P¹; regular functions are constant.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common


/-- The projective line, with coordinates indexed by Bool.
We use [X:Y] in the order false, true. -/
abbrev PLine (R : Type) [CommRing R] := PS R Bool

namespace PLine

open PS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (i : Bool)

def tuple (z : S) (j : Bool) : S := if j = i then 1 else z

@[simp] theorem tuple_same (z : S) : tuple i z i = 1 := by simp [tuple]
@[simp] theorem tuple_other (z : S) : tuple i z (!i) = z := by cases i <;> simp [tuple]
@[simp] theorem tuple_map (z : S) (f : S →+* T) (j) :
    f (tuple i z j) = tuple i (f z) j := by
  by_cases h : j = i <;> simp [tuple,h]

/-- Standard affine point, normalized on the chart indexed i. -/
def std (z : S) : Point Bool S :=
  (ChartPt.of (tuple i z) (tuple_same i z)).val

theorem inChart (z : S) : (std i z).InChart i :=
  (ChartPt.of _ _).property

theorem coords (z : S) : (std i z).Coords (tuple i z) := by
  simpa [std] using (ChartPt.of (tuple i z) (tuple_same i z)).coords

theorem inChart_other (z : S) : (std i z).InChart (!i) ↔ IsUnit z := by
  rw [(coords i z).inChart_iff, tuple_other]

@[simp] theorem map_std (z : S) (f : S →+* T) :
    (std i z).map f = std i (f z) := by
  apply ((coords i z).map f).unique
  simp_rw [tuple_map]
  exact coords ..

theorem std_injective : Function.Injective (std i (S := S)) := by
  intro x y e
  have h := coords i x
  rw [e] at h
  simpa using h.cross (coords i y) (!i) i

theorem std_normed {x : Point Bool S} (h : x.InChart i) :
    std i (h.normed (!i)) = x := by
  have e : tuple i (h.normed (!i)) = h.normed := by
    funext j
    rcases show j = i ∨ j = !i from by cases i <;> cases j <;> simp with rfl|rfl <;> simp
  exact (coords _ _).unique (e.symm ▸ h.coords)

theorem range_std (x : Point Bool S) :
    x ∈ Set.range (std i) ↔ x.InChart i := by
  refine ⟨?_,fun h => ⟨_,std_normed i h⟩⟩
  rintro ⟨z,rfl⟩;exact inChart i z

theorem std_eq_flip (x y : S) :
    std i x = std (!i) y ↔ x * y = 1 := by
  constructor
  · intro e
    have h := coords i x
    rw [e] at h
    have c := h.cross (coords (!i) y) (!i) i
    cases i <;> simpa [tuple] using c
  · intro e
    have u : IsUnit x := IsUnit.of_mul_eq_one _ e
    obtain ⟨z,hz⟩ := (range_std _ _).mpr ((inChart_other i x).mpr u)
    have h := coords i x
    rw [← hz] at h
    have c := h.cross (coords (!i) z) (!i) i
    have : x * z = 1 := by cases i <;> simpa [tuple] using c
    exact (u.mul_left_cancel (this.trans e.symm)) ▸ hz.symm

def stdHom (R : Type) [CommRing R] (i : Bool) :
    (GS.Ga R).space ⟶ PLine R where
  app _ := std i
  naturality _ _ _ := (map_std ..).symm

def chartHom (R : Type) [CommRing R] (i : Bool) :
    (GS.Ga R).space ⟶ chart R i where
  app _ z := ⟨std i z, inChart i z⟩
  naturality _ _ _ := Subtype.ext (map_std ..).symm

instance : IsIso (chartHom R i) :=
  (Sch.isIso_iff_app _).mpr fun _ =>
    ⟨fun _ _ h => std_injective i (congrArg Subtype.val h),
     fun x => ⟨_, Subtype.ext (std_normed i x.property)⟩⟩

instance : IsOpenImmersion (stdHom R i).scheme.left := by
  have : IsIso (chartHom R i).scheme.left :=
    inferInstanceAs (IsIso (((Sch.toOver R) ⋙ Over.forget _).map (chartHom R i)))
  rw [show stdHom R i = chartHom R i ≫ incl R i by rfl, Sch.scheme_comp,Over.comp_left]
  infer_instance

instance : (PS R Bool).IsCurve where
  exists_model :=
    ⟨(PS R Bool).model, by
      simpa [Nat.card_eq_fintype_card] using PS.smoothOfRelativeDimension R Bool,
     inferInstanceAs (IsProper (PS R Bool).scheme.hom),
     inferInstanceAs (GeometricallyIntegral (PS R Bool).scheme.hom)⟩

variable {K : Type} [Field K]

theorem not_inChart_iff (x : Point Bool K) :
    ¬ x.InChart (!i) ↔ x = std i 0 := by
  constructor
  · intro h
    obtain ⟨j,k⟩ := x.exists_inChart
    have : j = i := by cases i <;> cases j <;> simp_all
    subst j
    obtain ⟨z,rfl⟩ := (range_std i x).mpr k
    simp [inChart_other] at h
    rw [h]
  · rintro rfl
    simp [inChart_other]


theorem coord_eq_zero {f : R →+* K} (x : (PLine R).pt f) :
    (PS.coord R i).app x = 0 ↔ x = std (!i) 0 := by
  rw [← not_ne_iff, ← LineBundle.Section.spansAt_field, PS.spansAt]
  simpa using not_inChart_iff (!i) x

def optionMap : Option K → (PLine K).pts K
  | none => std false 0
  | some z => std true z

theorem option_bijective : Function.Bijective (optionMap (K := K)) := by
  constructor
  · rintro (_|x) (_|y)
    · simp
    · intro h
      simpa using (std_eq_flip false _ _).mp h
    · intro h
      simpa using (std_eq_flip true _ _).mp h
    · exact fun e => congrArg some (std_injective true e)
  · intro x
    by_cases h : Point.InChart x true
    · obtain ⟨z,rfl⟩ := (range_std true x).mpr h
      exact ⟨some z,rfl⟩
    · exact ⟨none, ((not_inChart_iff false x).mp h).symm⟩

def optionEquiv : Option K ≃ (PLine K).pts K :=
  Equiv.ofBijective optionMap option_bijective

open PowerSeries Sch


theorem arcOrder_std (z : K⟦X⟧) :
    (PLine K).arcOrder (std i z) = (z - C (constantCoeff z)).order :=
  ((stdHom K i).arcOrder_app z).trans (arcOrder_ga z)

attribute [local instance] smooth_dim_curve

theorem regular_std (a : K) :
    (PLine K).RegularArc (std i (C a + X)) := by
  rw [← arcOrder_eq_one, arcOrder_std]
  simp

def param (a : K) : (PLine K).Param (std i a) :=
  (regular_std i a).param (by
    change (std i (C a + X)).map (constantCoeff (R := K)) = _
    rw [map_std]; simp)

def frame (a : K) :
    ((hyperplane K Bool).fiber (param i a).arc).Frame :=
  (coords i (C a + X)).frame

theorem taylor (a : K) (j : Bool) :
    (hyperplane K Bool).taylor (param i a).arc (frame i a) (PS.coord K j) =
      tuple i (C a + X) j :=
  (coords i _).frame_coord j

theorem order_center :
    (PS.coord K i).order (std (!i) 0) = 1 := by
  rw [LineBundle.Section.order_param_smooth _ (param (!i) 0) (frame (!i) 0), taylor]
  cases i <;> simp [tuple]

theorem order_else {x : (PLine K).pts K} (h : x ≠ std (!i) 0) :
    (PS.coord K i).order x = 0 :=
  LineBundle.Section.order_eq_zero.mpr (mt (coord_eq_zero i x).mp h)

end PLine

namespace Sch

variable {K : Type} [Field K] [IsAlgClosed K]
variable {X Y : Sch K}

section

variable [AlgebraicGeometry.IsIntegral X.scheme.left] [SmoothOfRelativeDimension 1 X.scheme.hom]


theorem extend_proper_curve [IsProper Y.scheme.hom] (y : Y.pts X.ff) :
    ∃ f : X ⟶ Y, f.onPts _ X.eta = y := by
  apply Rat.exists_hom
  have a (x : X.pts K) : Rat.RegularAt y (X.support x) :=
    Y.map_surjective_valuation (X.stalkFF _).comp_algebraMap y
  intro p
  by_cases e : p = genericPoint _
  · subst p
    have := infinite_points_smooth (X := X)
    let x : X.pts K := Classical.ofNonempty
    exact (genericPoint_specializes _).mem_open Rat.isOpen_regularAt (a x)
  · obtain ⟨x,rfl⟩ := exists_support_nongeneric e
    exact a x

theorem exists_nonconstant_curve :
    ∃ z : X.ff, z ∉ Set.range (algebraMap K X.ff) := by
  by_contra! h
  have := infinite_points_smooth (X := X)
  let x : X.pts K := Classical.ofNonempty
  have b : Function.Bijective (X.stalkFF (X.support x)) := by
    refine ⟨X.stalkFF_injective _, fun z => ?_⟩
    obtain ⟨c,rfl⟩ := h z
    exact ⟨_,(X.stalkFF _).commutes c⟩
  exact IsDiscreteValuationRing.not_isField (X.stalk (X.support x))
    ((RingEquiv.ofBijective _ b).isField (Field.toIsField _))

end

attribute [local instance] integral_curve proper_curve smooth_dim_curve

def pointConstant (X : Sch K) (y : Y.pts K) : X ⟶ Y where
  app i _ := Y.map i rfl y
  naturality _ h _ := (Y.map_map_eq h y).symm

omit [IsAlgClosed K] in
@[simp] theorem pointConstant_eval (y : Y.pts K) (x : X.pts K) :
    (pointConstant X y).onPts K x = y := Y.map_id y

variable [X.IsCurve] [Y.IsCurve]

namespace NatHom

variable (f : X ⟶ Y)

omit [IsAlgClosed K] in
theorem proper_of_curve : IsProper f.scheme.left := by
  have : IsProper (f.scheme.left ≫ Y.scheme.hom) := by rw [Over.w];infer_instance
  exact .of_comp _ Y.scheme.hom

theorem pointConstant_of_nongeneric
    (h : f.scheme.left (genericPoint _) ≠ genericPoint _) :
    ∃ y, f = pointConstant X y := by
  obtain ⟨y,e⟩ := exists_support_nongeneric h
  refine ⟨y,hom_ext_eta (map_rational_support ?_).symm⟩
  rw [support_app,support_eta,e]

private theorem generic_fiber {p : X.scheme.left}
    (e : f.scheme.left p = genericPoint _) : p = genericPoint _ := by
  by_contra h
  obtain ⟨x,rfl⟩ := exists_support_nongeneric h
  rw [← support_app] at e
  exact support_ne_generic_curve _ e

theorem finite_curve_iff_generic :
    IsFinite f.scheme.left ↔ f.scheme.left (genericPoint _) = genericPoint _ := by
  constructor
  · intro k
    by_contra h
    obtain ⟨y,rfl⟩ := f.pointConstant_of_nongeneric h
    have b := (pointConstant X y).scheme.left.finite_preimage_singleton (Y.support y)
    have a : (Set.univ : Set (X.pts K)).Finite :=
      (b.preimage support_inj_rational.injOn).subset fun x _ =>
        (support_app _ _).symm.trans (congrArg Y.support (pointConstant_eval y x))
    have := infinite_points_smooth (X := X)
    exact Set.infinite_univ a
  · intro h
    have := f.proper_of_curve
    rw [IsFinite.iff_isProper_and_locallyQuasiFinite]
    refine ⟨this,.of_finite_preimage_singleton _ (fun q => ?_)⟩
    by_cases e : q = genericPoint _
    · subst q
      exact (Set.finite_singleton (genericPoint _)).subset (fun _ => f.generic_fiber)
    exact finite_of_closed ((closed_of_ne_generic e).preimage f.scheme.left.continuous)
      (fun u => e ((show f.scheme.left (genericPoint _) = q from
        u.ge (Set.mem_univ (genericPoint _))).symm.trans h))

theorem pointConstant_of_not_finite (h : ¬ IsFinite f.scheme.left) :
    ∃ y, f = pointConstant X y :=
  f.pointConstant_of_nongeneric (mt f.finite_curve_iff_generic.mpr h)

theorem surjective_of_finite_curve [h : IsFinite f.scheme.left] :
    Surjective f.scheme.left := by
  constructor
  intro p
  exact (genericPoint_specializes p).mem_closed f.scheme.left.isClosedMap.isClosed_range
    ⟨_, f.finite_curve_iff_generic.mp h⟩

theorem finite_curve_iff_onto :
    IsFinite f.scheme.left ↔ Function.Surjective (f.onPts K) := by
  constructor
  · intro h y
    have := f.surjective_of_finite_curve
    obtain ⟨p,e⟩ := f.scheme.left.surjective (Y.support y)
    have k : p ≠ genericPoint _ := fun he => support_ne_generic_curve y
      (e.symm.trans (he ▸ f.finite_curve_iff_generic.mp h))
    obtain ⟨x,rfl⟩ := exists_support_nongeneric k
    exact ⟨x, support_inj_rational ((support_app ..).trans e)⟩
  · intro h
    by_contra hn
    obtain ⟨y,rfl⟩ := f.pointConstant_of_not_finite hn
    have := infinite_points_smooth (X := Y)
    obtain ⟨z,hz⟩ := exists_ne y
    obtain ⟨x,rfl⟩ := h z
    exact hz (pointConstant_eval y x)

theorem finite_curve_of_ne {x z : X.pts K} (h : f.onPts K x ≠ f.onPts K z) :
    IsFinite f.scheme.left := by
  by_contra hn
  obtain ⟨y,rfl⟩ := f.pointConstant_of_not_finite hn
  simp at h

end NatHom

open PLine

omit [IsAlgClosed K] in
private theorem range_of_std {F : Type} [Field F] (i : K →+* F)
    (y : (PLine K).pts K) (z : F) (e : PS.Point.map y i = std true z) :
    z ∈ Set.range i := by
  obtain ⟨_|a,rfl⟩ := option_bijective.2 y
  · rw [optionMap,map_std,map_zero] at e
    simpa using (std_eq_flip false _ _).mp e
  · rw [optionMap,map_std] at e
    exact ⟨a,std_injective true e⟩

theorem exists_finite_line :
    ∃ f : X ⟶ PLine K, IsFinite f.scheme.left := by
  obtain ⟨z,hz⟩ := exists_nonconstant_curve (X := X)
  obtain ⟨f,e⟩ := extend_proper_curve (Y := PLine K) (std true z)
  refine ⟨f, ?_⟩
  by_contra hn
  obtain ⟨y,rfl⟩ := f.pointConstant_of_not_finite hn
  exact hz (range_of_std _ y z e)

theorem ga_constant_curve (f : X ⟶ (GS.Ga K).space) :
    (f.onPts _ X.eta : X.ff) ∈ Set.range (algebraMap K X.ff) := by
  have h : ¬ IsFinite (f ≫ stdHom K true).scheme.left := by
    intro h
    obtain ⟨x,e⟩ := ((f ≫ stdHom K true).finite_curve_iff_onto.mp h) (std false 0)
    simpa using (std_eq_flip true _ _).mp e
  obtain ⟨y,e⟩ := (f ≫ stdHom K true).pointConstant_of_not_finite h
  exact range_of_std (algebraMap K X.ff) y _ (congrArg (fun g => NatHom.onPts g X.ff X.eta) e.symm)

theorem regular_constant_curve (z : X.ff) (h : ∀ p, RegularFnAt z p) :
    z ∈ Set.range (algebraMap K X.ff) := by
  obtain ⟨f,e⟩ := Rat.exists_hom (Y := (GS.Ga K).space) (y := z) h
  exact e ▸ ga_constant_curve f

theorem Cartier.constants_curve :
    Nonempty (K ≃ₗ[K] (0 : X.Cartier).sections) := by
  have k := (Cartier.one_mem_sections (0 : X.Cartier)).mpr le_rfl
  let f := (Algebra.linearMap K X.ff).codRestrict (0 : X.Cartier).sections
    (fun c => by simpa [Algebra.smul_def] using (Submodule.smul_mem _ c k))
  refine ⟨LinearEquiv.ofBijective f ⟨fun _ _ e =>
    (algebraMap K X.ff).injective (congrArg Subtype.val e), ?_⟩⟩
  rintro ⟨z,h⟩
  obtain ⟨c,e⟩ := regular_constant_curve z (fun p => by simpa using h p 1 rfl)
  exact ⟨c,Subtype.ext e⟩

end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
