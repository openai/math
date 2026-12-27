module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Geometric integrality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]

open Plane Order
variable (W : WeierstrassCurve K)

def infinity : (space W).scheme.left :=
  (space W).support (f := .id K) (.origin _)

theorem xy_compl :
    ((xy.chart W).opens : Set (space W).scheme.left)ᶜ = {infinity W} := by
  ext z
  change z ∉ (xy.chart W).opens ↔ z = infinity W
  constructor
  · obtain ⟨L,_,f,p,rfl⟩ := Sch.exists_support_field z
    rw [← Sch.AffChart.contains_iff, xy_contains]
    intro h
    have e := (Point.cases_field p).resolve_right h
    rw [e]
    rw [← show (space W).map (f := .id K) (g := f) f rfl (.origin _) = .origin _
      from Point.map_origin f rfl, Sch.support_map]
    rfl
  · rintro rfl
    rw [infinity, ← Sch.AffChart.contains_iff, xy_contains]
    rintro ⟨x,y,h,e⟩
    exact Point.affine_ne_origin x y h e.symm


theorem infinity_coheight : coheight (infinity W) = 1 := by
  let x : (regOpen W).obj.pt (.id K) := ⟨_,Point.regular_origin _⟩
  let y := (regOpen W).obj.support x
  let j := (regOpen W).ι.scheme.left
  have e : infinity W = j y := Sch.support_app (regOpen W).ι x
  have c : IsClosed ({y} : Set _) := preimage_closedPoints_subset
    j.isOpenEmbedding.injective j.continuous (show IsClosed ({j y} : Set _) from by
      rw [← e, ← xy_compl]
      exact (xy.chart W).opens.isOpen.isClosed_compl)
  have := smooth_regOpen W
  have := SmoothOfRelativeDimension.smooth 1 (regOpen W).obj.scheme.hom
  rw [e, ← Krull.coheight_eq j, Sch.coheight_support x c, Sch.finrank_tangent _ 1, Nat.cast_one]

theorem xy_dense : Dense ((xy.chart W).opens : Set (space W).scheme.left) := by
  intro z
  by_cases h : z ∈ ((xy.chart W).opens : Set (space W).scheme.left)ᶜ
  · rw [xy_compl, Set.mem_singleton_iff] at h
    subst z
    have : ¬ IsMax (infinity W) := by rw [← coheight_eq_zero, infinity_coheight]; exact one_ne_zero
    obtain ⟨x,hx⟩ := not_isMax_iff.mp this
    have hx' : x ∈ ((xy.chart W).opens : Set (space W).scheme.left) := by
      rw [← Set.notMem_compl_iff, xy_compl, Set.mem_singleton_iff]
      exact ne_of_gt hx
    exact closure_mono (Set.singleton_subset_iff.mpr hx')
      (specializes_iff_mem_closure.mp hx.le)
  · exact subset_closure (Set.notMem_compl_iff.mp h)

theorem space_irreducible : IrreducibleSpace (space W).scheme.left := by
  have h := xy_domain W
  have : AlgebraicGeometry.IsIntegral (Spec (.of (xy.chart W).S)) :=
    (affine_isIntegral_iff _).mpr h
  apply (irreducibleSpace_def _).mpr
  rw [Set.top_eq_univ, ← (xy_dense W).closure_eq]
  exact (show IsIrreducible (Set.range ((space W).probe (xy.chart W).pt)) from by
    rw [← Set.image_univ]
    exact ((irreducibleSpace_def _).mp inferInstance).image _ ((space W).probe (xy.chart W).pt).continuous.continuousOn).closure

private theorem reduced_of_hit {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    (f : X ⟶ Y) [IsOpenImmersion f] (z : Y) (h : z ∈ Set.range f) :
    _root_.IsReduced (Y.presheaf.stalk z) := by
  obtain ⟨x,rfl⟩ := h
  exact isReduced_of_injective _ (ConcreteCategory.bijective_of_isIso (f.stalkMap x)).injective

theorem space_integral : AlgebraicGeometry.IsIntegral (space W).scheme.left := by
  have := space_irreducible W
  have : AlgebraicGeometry.IsReduced (space W).scheme.left := by
    refine @isReduced_of_isReduced_stalk _ ?_
    intro z
    by_cases h : z ∈ (xy.chart W).opens
    · have : AlgebraicGeometry.IsIntegral (Spec (.of (xy.chart W).S)) :=
        (affine_isIntegral_iff _).mpr (xy_domain W)
      exact reduced_of_hit _ z h
    · have := smooth_regOpen W
      have := SmoothOfRelativeDimension.smooth 1 (regOpen W).obj.scheme.hom
      have := SmoothIntegral.reduced (regOpen W).obj.scheme.hom
      apply reduced_of_hit (regOpen W).ι.scheme.left
      have h' : z ∈ ((xy.chart W).opens : Set (space W).scheme.left)ᶜ := h
      rw [xy_compl, Set.mem_singleton_iff] at h'
      rw [h', (regOpen W).range_ι]
      exact ((regOpen W).contains_local _).mp (Point.regular_origin _)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem geomInt (X : Sch R)
    (h : ∀ {K : Type} [Field K] (f : R →+* K),
      AlgebraicGeometry.IsIntegral (X.bc f).scheme.left) :
    GeometricallyIntegral X.scheme.hom := by
  constructor
  have : ObjectProperty.IsClosedUnderIsomorphisms AlgebraicGeometry.IsIntegral.{0} :=
    ⟨fun e _ => AlgebraicGeometry.IsIntegral.of_isIso e.hom⟩
  refine geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_
  intro L _ x
  obtain ⟨f,rfl⟩ : ∃ f, spMap f = x := ⟨_, spMap_spPreimage _⟩
  have := h f
  change AlgebraicGeometry.IsIntegral (X.model.bc f).obj.left
  exact AlgebraicGeometry.IsIntegral.of_isIso
    (Sch.compareModel (X.bc f).model (X.model.bc f)).hom.left

instance (V : WeierstrassCurve R) : GeometricallyIntegral (space V).scheme.hom :=
  geomInt (space V) (fun f => space_integral (V.map f))

theorem regOpen_integral : AlgebraicGeometry.IsIntegral (regOpen W).obj.scheme.left := by
  have := space_integral W
  have : Nonempty (regOpen W).obj.scheme.left :=
    ⟨(regOpen W).obj.support (f := .id K) ⟨_,Point.regular_origin _⟩⟩
  exact isIntegral_of_isOpenImmersion (regOpen W).ι.scheme.left

/-! ## Space of regular points -/

section

/-- A regular (smooth) point. -/
@[instance_reducible] def SmPoint (V : WeierstrassCurve R) :=
  {p : Point V // p.Regular}

namespace SmPoint

variable {V : WeierstrassCurve R}

@[ext] theorem ext {p q : SmPoint V} (h : p.val = q.val) : p = q :=
  Subtype.ext h

def map (p : SmPoint V) (i : R →+* S) {U : WeierstrassCurve S}
    (e : V.map i = U) : SmPoint U :=
  ⟨p.val.map i e, Point.Regular.map p.property i e⟩

theorem val_map (p : SmPoint V) (i : R →+* S) {U : WeierstrassCurve S}
    (e : V.map i = U) : (p.map i e).val = p.val.map i e := rfl

theorem map_id (p : SmPoint V) : p.map (.id R) rfl = p :=
  ext p.val.map_id

theorem map_map (p : SmPoint V) (i : R →+* S) {U : WeierstrassCurve S} (e : V.map i = U)
    (j : S →+* T) {Z : WeierstrassCurve T} (h : U.map j = Z) :
    (p.map i e).map j h = p.map (j.comp i) (show V.map _ = Z from by subst U; exact h) :=
  ext (Point.map_map _ i e j h)

def origin (V : WeierstrassCurve R) : SmPoint V := ⟨_,Point.regular_origin _⟩

theorem map_origin (i : R →+* S) {U : WeierstrassCurve S} (e : V.map i = U) :
    (origin V).map i e = origin U := ext (Point.map_origin i e)

variable {W}

def interpFn (p : W.toAffine.Point) : SmPoint W :=
  ⟨Point.interp p, by
    cases p with
    | zero => exact Point.regular_origin _
    | some _ _ h => exact (Point.regular_affine h.1).mpr h⟩

theorem interpBij : Function.Bijective (interpFn (W := W)) := by
  constructor
  · intro p q h
    have e : Point.interp p = Point.interp q := congrArg Subtype.val h
    cases p <;> cases q
    · rfl
    · rw [Point.interp_some] at e
      exact (Point.affine_ne_origin _ _ _ e.symm).elim
    · rw [Point.interp_some] at e
      exact (Point.affine_ne_origin _ _ _ e).elim
    · rw [Point.interp_some, Point.interp_some] at e
      obtain ⟨rfl,rfl⟩ := Point.affine_eq_affine.mp e
      rfl
  · rintro ⟨p,h⟩
    rcases p.cases_field with rfl | ⟨x,y,k,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨.some x y ((Point.regular_affine k).mp h),rfl⟩

/-- Mathlib points on a cubic over a field. -/
def interp (W : WeierstrassCurve K) : W.toAffine.Point ≃ SmPoint W :=
  Equiv.ofBijective interpFn interpBij

theorem val_interp (p : W.toAffine.Point) :
    (interp W p).val = Point.interp p := rfl

theorem interp_zero : interp W 0 = origin W := rfl

theorem val_interp_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    (interp W (.some x y h)).val = .affine x y h.1 := rfl

end SmPoint

variable (V : WeierstrassCurve R)

/-- Smooth locus of the cubic. -/
@[instance_reducible] def smSpace : Sch R where
  pt f := SmPoint (V.map f)
  map i h x := x.map i (map_triangle V h)
  representable := (regOpen V).obj.representable

theorem smSpace_bc (f : R →+* S) : (smSpace V).bc f = smSpace (V.map f) := rfl

def incl : smSpace V ⟶ space V := (regOpen V).ι

instance : IsOpenImmersion (incl V).scheme.left :=
  inferInstanceAs (IsOpenImmersion (regOpen V).ι.scheme.left)

instance [V.IsElliptic] : IsIso (incl V) := isIso_regOpen V

instance : SmoothOfRelativeDimension 1 (smSpace V).scheme.hom := smooth_regOpen V

instance : Smooth (smSpace V).scheme.hom := SmoothOfRelativeDimension.smooth 1 _

instance : QuasiCompact (smSpace V).scheme.hom := quasi_compact_regOpen V

instance : IsSeparated (smSpace V).scheme.hom := by
  rw [← Over.w (incl V).scheme]
  infer_instance

instance : GeometricallyIntegral (smSpace V).scheme.hom :=
  geomInt (smSpace V) (fun f => regOpen_integral (V.map f))

instance [IsDomain R] [IsNoetherianRing R] :
    AlgebraicGeometry.IsIntegral (smSpace V).scheme.left :=
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (smSpace V).scheme.hom

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
