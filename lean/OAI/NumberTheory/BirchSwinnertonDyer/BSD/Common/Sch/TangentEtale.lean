module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

/-!
# Étale tangent criterion
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common.Sch

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {X Y : Sch R} {f : R →+* A} {g : R →+* B}
  {x : X.pt f} {p : A →+* B}

section Lifting

variable [Smooth X.scheme.hom] [Smooth Y.scheme.hom]
  {c : X.AffChart} {d : Y.AffChart}


namespace NatHom

variable (u : X ⟶ Y)

lemma ext_of_tangent (hx : Function.Bijective (u.tangent x))
    (h : SqZero p) (hp : p.comp f = g) {z : X.pt f}
    (e : X.map p hp z = X.map p hp x) (e' : u.app f z = u.app f x) :
    z = x := by
  obtain ⟨v,rfl⟩ := (Split.range_realize h.ker_sq h rfl hp z).mpr e
  have hv : v = 0 := by
    apply (u.bijective_splitTo_of_tangent _ rfl hx).1
    apply Split.realize_injective h.ker_sq
    rw [← Split.app_realize, e', map_zero, Split.realize_zero]
  rw [hv, Split.realize_zero]

lemma lift_of_tangent (hu : ∀ z : X.pt f, c.contains z → Function.Bijective (u.tangent z))
    (h : SqZero p) (hp : p.comp f = g)
    (x' : X.pt g) (y : Y.pt f) (hx : c.contains x') (e : u.app g x' = Y.map p hp y) :
    ∃ z, X.map p hp z = x' ∧ u.app f z = y := by
  obtain ⟨x,rfl⟩ := c.exists_lift_sq c.smooth h hp x' hx
  have hux := hu _ (c.contains_of_nilSurj h.nilSurj hp _ hx)
  rw [u.naturality] at e
  obtain ⟨v,rfl⟩ := (Split.range_realize h.ker_sq h rfl hp y).mpr e.symm
  obtain ⟨w,rfl⟩ := (u.bijective_splitTo_of_tangent _ rfl hux).2 v
  exact ⟨_,Split.reduce_realize _ h rfl hp w,Split.app_realize h.ker_sq u rfl w⟩

end NatHom

namespace AffChart.MapsTo

variable {u : X ⟶ Y} (hc : c.MapsTo u d)
  (hu : ∀ {A} [CommRing A] {f : R →+* A} (z : X.pt f),
    c.contains z → Function.Bijective (u.tangent z))

include hu

private lemma unique_lift (h : SqZero p)
    (j : d.S →+* A) (i : c.S →+* B) (e : i.comp hc.map = p.comp j) :
    ∃! l : c.S →+* A, p.comp l = i ∧ l.comp hc.map = j := by
  let f := j.comp d.a
  have base {l : c.S →+* A} (hl : l.comp hc.map = j) : l.comp c.a = f := by
    rw [← hc.triangle, ← RingHom.comp_assoc, hl]
  have bi : i.comp c.a = p.comp f := by
    rw [← hc.triangle, ← RingHom.comp_assoc, e]; rfl
  obtain ⟨z,hz,hz'⟩ := u.lift_of_tangent hu h (f := f) rfl
    (X.map i bi c.pt) (Y.map j rfl d.pt) (c.contains_map_pt _ _) (by
      rw [u.naturality, ← hc.app_pt, Y.map_map j]
      exact Y.map_map_eq e _)
  have hz₀ := c.contains_of_nilSurj h.nilSurj rfl z (hz.symm ▸ c.contains_map_pt i bi)
  refine ⟨c.lift hz₀, ⟨?_,?_⟩, ?_⟩
  · rw [← c.map_lift hz₀, X.map_map] at hz
    exact c.map_inj hz
  · rw [← c.map_lift hz₀, u.naturality, ← hc.app_pt, Y.map_map] at hz'
    exact d.map_inj hz'
  rintro l ⟨hl,hl'⟩
  apply c.map_inj (hi := base hl') (hj := c.lift_a _)
  rw [c.map_lift hz₀]
  apply u.ext_of_tangent (hu z hz₀) h rfl
  · rw [hz]; exact X.map_map_eq hl _
  · rw [hz', u.naturality, ← hc.app_pt]
    exact Y.map_map_eq hl' _

lemma etale_of_tangent : hc.map.Etale := by
  let := hc.map.toAlgebra
  apply RingHom.etale_algebraMap.mpr
  rw [Algebra.etale_iff]
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, ?_⟩
  · intro A _ _ I hI
    rw [Function.bijective_iff_existsUnique]
    intro i
    obtain ⟨l,⟨hl,hl'⟩,un⟩ := unique_lift hc hu (.quotient I hI) (algebraMap d.S A)
      i.toRingHom (RingHom.ext i.commutes)
    exact ⟨{ l with commutes' := RingHom.congr_fun hl' },
      AlgHom.coe_ringHom_injective hl, fun m e => AlgHom.coe_ringHom_injective
        (un m.toRingHom ⟨congrArg AlgHom.toRingHom e,RingHom.ext m.commutes⟩)⟩
  · apply RingHom.finitePresentation_algebraMap.mp
    change hc.map.FinitePresentation
    exact RingHom.FinitePresentation.of_comp_finiteType d.a (by
      rw [hc.triangle]; exact c.finitePresentation) d.finiteType

include hc

lemma etale_hom_comp_of_tangent : Etale (c.hom ≫ u).scheme.left := by
  rw [c.prop_hom_iff u (@Etale), ← hc.square]
  have : Etale (spMap hc.map) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (hc.etale_of_tangent hu)
  infer_instance

end AffChart.MapsTo
end Lifting

namespace AffChart

variable {c : X.AffChart} {d : Y.AffChart} {u : X ⟶ Y}
  {n : ℕ} {s : Fin n → c.S} {t : Fin n → d.S}
  (h : c.MapsTo u d) (hs : Etale (c.toAffine s).scheme.left)
  (ht : Etale (d.toAffine t).scheme.left)

include hs ht

def MapsTo.deriv (hx : c.contains x) : (Fin n → A) →ₗ[A] (Fin n → A) :=
  (d.etaleEquiv (h.contains hx) t ht A).toLinearMap ∘ₗ
  u.tangent x ∘ₗ (c.etaleEquiv hx s hs A).symm.toLinearMap

lemma MapsTo.isUnit_det_deriv_iff (hx : c.contains x) :
    IsUnit (h.deriv hs ht hx).det ↔ Function.Bijective (u.tangent x) := by
  rw [← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  exact (Function.Bijective.of_comp_iff' (d.etaleEquiv (h.contains hx) t ht A).bijective _).trans
    (Function.Bijective.of_comp_iff (u.tangent x) (c.etaleEquiv hx s hs A).symm.bijective)


lemma MapsTo.deriv_apply (hx : c.contains x) (v : Fin n → A) (j : Fin n) :
    h.deriv hs ht hx v j =
      c.dcoord hx (h.map (t j)) ((c.etaleEquiv hx s hs A).symm v) :=
  h.dsplit_splitTo rfl hx (h.contains hx) _ _

lemma MapsTo.det_deriv_map
    {z : X.pt g} (hx : c.contains x) (hz : c.contains z)
    (i : A →+* B) (hi : i.comp f = g) (e : X.map i hi x = z) :
    i (h.deriv hs ht hx).det = (h.deriv hs ht hz).det := by
  rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix', i.map_det]
  congr 1
  ext j k
  change i (LinearMap.toMatrix' _ j k) = _
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, h.deriv_apply, h.deriv_apply,
    ← c.dcoord_map hx hz _ i hi e]
  congr 1
  apply (c.etaleEquiv hz s hs B).injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  rw [etaleEquiv_apply, ← dcoord, c.dcoord_map hx, dcoord, ← c.etaleEquiv_apply hx s hs,
    LinearEquiv.apply_symm_apply]
  rcases eq_or_ne j k with rfl|ne <;> simp [*]

lemma MapsTo.contains_away_det_iff (hx : c.contains x) :
    (c.away (h.deriv hs ht c.contains_pt).det).contains x ↔
      Function.Bijective (u.tangent x) := by
  rw [c.contains_away_iff _ hx, h.det_deriv_map hs ht _ hx _ _ (c.map_lift hx),
    h.isUnit_det_deriv_iff]

end AffChart

namespace NatHom

variable (u : X ⟶ Y)

lemma bijective_tangent_of_factor
    {Z : Sch R} (j : Z ⟶ X) [Etale j.scheme.left] [Etale (j ≫ u).scheme.left]
    (hx : x ∈ Set.range (j.app f)) : Function.Bijective (u.tangent x) := by
  obtain ⟨x,rfl⟩ := hx
  exact (Function.Bijective.of_comp_iff _ (j.bijective_tangent x)).mp
    ((j ≫ u).bijective_tangent x)

lemma bijective_tangent_of_chart (c : X.AffChart) (hc : c.contains x)
    (het : Etale (c.hom ≫ u).scheme.left) : Function.Bijective (u.tangent x) :=
  u.bijective_tangent_of_factor c.hom ((c.contains_iff_range _).mp hc)

lemma bijective_tangent_of_open (V : X.OpenSub) (hV : V.contains x)
    (het : Etale (V.ι ≫ u).scheme.left) : Function.Bijective (u.tangent x) :=
  u.bijective_tangent_of_factor V.ι ⟨⟨x,hV⟩,rfl⟩


section

variable [Smooth X.scheme.hom] [Smooth Y.scheme.hom]

lemma bijective_tangent_iff_chart [IsLocalRing A] (x : X.pt f) :
    Function.Bijective (u.tangent x) ↔
      ∃ c : X.AffChart, c.contains x ∧ Etale (c.hom ≫ u).scheme.left := by
  refine ⟨fun hx => ?_, fun ⟨c,hc,het⟩ => u.bijective_tangent_of_chart c hc het⟩
  obtain ⟨d,m,t,hd,ht⟩ := Y.exists_etale_chart (u.app f x)
  obtain ⟨b,hb,hbd⟩ := AffChart.exists_mapsTo hd
  obtain ⟨c,n,hc,le,st⟩ := AffChart.exists_standard hb
  obtain ⟨s,hs⟩ := exists_eval_etale st
  rw [← c.etale_toAffine_iff] at hs
  have : n = m := by
    have e := (LinearEquiv.ofBijective _ hx).finrank_eq
    rw [c.finrank_tangent hc s hs, d.finrank_tangent hd t ht] at e
    simpa using e
  subst m
  have h := hbd.shrink le
  refine ⟨_,(h.contains_away_det_iff hs ht hc).mpr hx, (h.away _).etale_hom_comp_of_tangent ?_⟩
  intro _ _ _ z hz
  exact (h.contains_away_det_iff hs ht (AffChart.contains_mono (c.away_le _) hz)).mp hz

lemma etale_iff_tangent :
    Etale u.scheme.left ↔
      ∀ {K} [Field K] {g : R →+* K} (x : X.pt g), Function.Bijective (u.tangent x) := by
  refine ⟨fun _ _ _ _ y => u.bijective_tangent y, fun h => ?_⟩
  exact u.prop_of_charts (@Etale) (fun x => (u.bijective_tangent_iff_chart x).mp (h x))

lemma bijective_tangent_map (h : Function.Bijective (u.tangent x))
    (i : A →+* B) (hi : i.comp f = g) :
    Function.Bijective (u.tangent (X.map i hi x)) := by
  let := i.toAlgebra
  obtain ⟨_,_⟩ := Split.exists_right A B
  let L := Split.towerId A B B
  have hi₁ := Split.bijective_map i hi (x := x) rfl L Function.bijective_id
  have hi₂ := Split.bijective_map i hi (u.naturality i hi x).symm L Function.bijective_id
  apply (Function.Bijective.of_comp_iff _ hi₁).mp
  convert hi₂.comp (u.bijective_splitTo_of_tangent B rfl h) using 1
  exact funext (u.splitTo_map rfl rfl i hi rfl _ L)

/-- The étale locus as a union of charts. -/
def tangentLocus : X.OpenSub :=
  .ofOpens (⨆ c : X.AffChart, ⨆ (_ : Etale (c.hom ≫ u).scheme.left), c.opens)


lemma tangentLocus_contains_local [IsLocalRing A] (x : X.pt f) :
    u.tangentLocus.contains x ↔ Function.Bijective (u.tangent x) := by
  rw [OpenSub.contains_local, tangentLocus, OpenSub.opens_ofOpens,
    bijective_tangent_iff_chart]
  simp [AffChart.contains_iff, and_comm]

lemma etale_tangentLocus : Etale (u.tangentLocus.ι ≫ u).scheme.left := by
  have : Smooth u.tangentLocus.obj.scheme.hom := by
    rw [← Over.w u.tangentLocus.ι.scheme]
    infer_instance
  rw [etale_iff_tangent]
  intro K _ f x
  exact ((u.tangentLocus_contains_local _).mp x.property).comp (u.tangentLocus.ι.bijective_tangent x)


lemma tangentLocus_contains (x : X.pt f) :
    u.tangentLocus.contains x ↔ Function.Bijective (u.tangent x) :=
  ⟨fun h => u.bijective_tangent_of_open _ h u.etale_tangentLocus, fun h =>
    (u.tangentLocus.testedByFields x).mpr fun i =>
      (u.tangentLocus_contains_local _).mpr (u.bijective_tangent_map h i rfl)⟩

lemma bijective_tangent_iff (x : X.pt f) :
    Function.Bijective (u.tangent x) ↔
      ∃ V : X.OpenSub, V.contains x ∧ Etale (V.ι ≫ u).scheme.left :=
  ⟨fun h => ⟨_,(u.tangentLocus_contains _).mpr h,u.etale_tangentLocus⟩,
    fun ⟨_,hv,he⟩ => u.bijective_tangent_of_open _ hv he⟩


lemma exists_etale_map [IsLocalRing A] (ht : Function.Bijective (u.tangent x))
    (d : Y.AffChart) (hd : d.contains (u.app _ x)) :
    ∃ (c : X.AffChart) (h : c.MapsTo u d), c.contains x ∧ h.map.Etale := by
  obtain ⟨c,hc,het⟩ := (u.bijective_tangent_iff_chart _).mp ht
  obtain ⟨s,hs,h⟩ := AffChart.exists_mapsTo_away hc hd
  exact ⟨_,h,(c.contains_away_iff _ hc).mpr hs, h.etale_of_tangent fun z hz =>
    u.bijective_tangent_of_chart c (AffChart.contains_mono (c.away_le s) hz) het⟩

end

variable (n : ℕ)
  [SmoothOfRelativeDimension n X.scheme.hom]
  [SmoothOfRelativeDimension n Y.scheme.hom]
  {K : Type} [Field K] {e : R →+* K}

include n

lemma injective_tangent_iff_bijective (x : X.pt e) :
    Function.Injective (u.tangent x) ↔ Function.Bijective (u.tangent x) := by
  have := SmoothOfRelativeDimension.smooth n X.scheme.hom
  have := SmoothOfRelativeDimension.smooth n Y.scheme.hom
  have := X.tangent_finite_local x
  have := Y.tangent_finite_local (u.app e x)
  exact ⟨fun h => ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [X.finrank_tangent n, Y.finrank_tangent n])).mp h⟩, And.left⟩


lemma injective_tangent_iff (x : X.pt e) :
    Function.Injective (u.tangent x) ↔
      ∃ V : X.OpenSub, V.contains x ∧ Etale (V.ι ≫ u).scheme.left := by
  have := SmoothOfRelativeDimension.smooth n X.scheme.hom
  have := SmoothOfRelativeDimension.smooth n Y.scheme.hom
  rw [u.injective_tangent_iff_bijective n, bijective_tangent_iff]

end NatHom

variable {K : Type} [Field K] [IsAlgClosed K] {X Y : Sch K} (u : X ⟶ Y)

lemma specializes_support_ac [LocallyOfFiniteType X.scheme.hom] (p : X.scheme.left) :
    ∃ x : X.pt (.id K), p ⤳ X.support x := by
  have := LocallyOfFiniteType.jacobsonSpace X.scheme.hom
  obtain ⟨q,hq,k⟩ := nonempty_inter_closedPoints
    ((Set.singleton_nonempty p).imp (fun _ h => subset_closure h))
    isClosed_closure.isLocallyClosed
  rw [← range_support] at k
  obtain ⟨x,rfl⟩ := k
  exact ⟨x,specializes_iff_mem_closure.mpr hq⟩

lemma NatHom.etale_iff_tangent_ac [Smooth X.scheme.hom] [Smooth Y.scheme.hom] :
    Etale u.scheme.left ↔ ∀ x : X.pt (.id K), Function.Bijective (u.tangent x) := by
  rw [u.etale_iff_tangent]
  refine ⟨fun h x => h x, ?_⟩
  intro h L _ e z
  obtain ⟨x,hx⟩ := specializes_support_ac (X.support z)
  rw [← tangentLocus_contains, OpenSub.contains_local]
  apply hx.mem_open u.tangentLocus.opens.isOpen
  exact (u.tangentLocus.contains_local x).mp ((u.tangentLocus_contains x).mpr (h x))


variable (n : ℕ)

include n in
lemma NatHom.etale_iff_injective_tangent_ac
    [SmoothOfRelativeDimension n X.scheme.hom]
    [SmoothOfRelativeDimension n Y.scheme.hom] :
    Etale u.scheme.left ↔ ∀ x : X.pt (.id K), Function.Injective (u.tangent x) := by
  have := SmoothOfRelativeDimension.smooth n X.scheme.hom
  have := SmoothOfRelativeDimension.smooth n Y.scheme.hom
  simp_rw [u.injective_tangent_iff_bijective n]
  exact u.etale_iff_tangent_ac

lemma smooth_dim_iff_ac [Smooth X.scheme.hom] :
    SmoothOfRelativeDimension n X.scheme.hom ↔
      ∀ x : X.pt (.id K), Module.finrank K (X.Tangent x) = n := by
  refine ⟨fun _ => X.finrank_tangent n, fun h => smooth_dim_of_finrank_tangent ?_⟩
  intro L _ e z
  obtain ⟨x,hx⟩ := specializes_support_ac (X.support z)
  obtain ⟨c,m,t,hc,het⟩ := X.exists_etale_chart x
  have hz := (c.contains_iff z).mpr (hx.mem_open c.opens.isOpen ((c.contains_iff x).mp hc))
  rw [c.finrank_tangent hz t het, ← c.finrank_tangent hc t het, h]

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
