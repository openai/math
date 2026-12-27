module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts

/-!
# Function fields and generic points
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

set_option backward.isDefEq.respectTransparency false

lemma dominant_iff_generic {X Y : Scheme} [IrreducibleSpace X] [IrreducibleSpace Y]
    (u : X ⟶ Y) : IsDominant u ↔ u (genericPoint X) = genericPoint Y := by
  constructor
  · intro h
    have e := (genericPoint_spec X).image u.continuous
    rw [Set.image_univ, u.denseRange.closure_eq] at e
    exact e.eq (genericPoint_spec Y)
  · intro h
    constructor
    have : Dense {genericPoint Y} := dense_iff_closure_eq.mpr (genericPoint_closure Y)
    exact this.mono (Set.singleton_subset_iff.mpr ⟨_, h⟩)

namespace Sch

variable {X Y Z : Sch R} {f : R →+* S} {g : R →+* T}

lemma AffChart.nontrivial (c : X.AffChart) {p : X.scheme.left} (h : p ∈ c.opens) :
    Nontrivial c.S := by
  obtain ⟨q, -⟩ := (c.mem_opens _).mp h
  cases subsingleton_or_nontrivial c.S
  · change PrimeSpectrum c.S at q
    exact isEmptyElim q
  · assumption

lemma exists_affChart_nontrivial (X : Sch R) [Nonempty X.scheme.left] :
    ∃ c : X.AffChart, Nontrivial c.S := by
  obtain ⟨c,h⟩ := X.exists_affChart (Classical.ofNonempty)
  exact ⟨c, c.nontrivial h⟩

variable [AlgebraicGeometry.IsIntegral X.scheme.left]

instance AffChart.instIsDomain (c : X.AffChart) [Nontrivial c.S] : IsDomain c.S :=
  (affine_isIntegral_iff (.of c.S)).mp (isIntegral_of_isOpenImmersion (X.probe c.pt))

/-- A test point landing over the generic point. -/
def Generic (X : Sch R) [AlgebraicGeometry.IsIntegral X.scheme.left] (x : X.pt f) : Prop :=
  ∀ p, X.probe x p = genericPoint X.scheme.left

lemma Generic.map {x : X.pt f} (hx : X.Generic x) (i : S →+* T) (h : i.comp f = g) :
    X.Generic (X.map i h x) := by
  intro p
  rw [probe_map]
  exact hx _

namespace AffChart

variable (c : X.AffChart) [Nontrivial c.S]

lemma probe_bot :
    X.probe c.pt (⊥ : PrimeSpectrum c.S) = genericPoint X.scheme.left := by
  have := genericPoint_eq_of_isOpenImmersion (X.probe c.pt)
  rw [genericPoint_eq_bot_of_affine] at this
  exact this

lemma genericPoint_mem : genericPoint X.scheme.left ∈ c.opens :=
  ⟨_, c.probe_bot⟩

lemma contains_generic {x : X.pt f} (hx : X.Generic x) : c.contains x := by
  rintro _ ⟨p,rfl⟩
  rw [hx]
  exact c.genericPoint_mem

lemma generic_map_pt_iff (i : c.S →+* S) (h : i.comp c.a = f) :
    X.Generic (X.map i h c.pt) ↔ ∀ t : nonZeroDivisors c.S, IsUnit (i t) := by
  rw [Generic, probe_map]
  constructor
  · intro hx t
    rw [← Ideal.span_singleton_eq_top]
    by_contra e
    obtain ⟨P, hP, le⟩ := Ideal.exists_le_maximal _ e
    let p : PrimeSpectrum S := ⟨P, hP.isPrime⟩
    have eq : PrimeSpectrum.comap i p = ⊥ :=
      (X.probe c.pt).isOpenEmbedding.injective ((hx p).trans c.probe_bot.symm)
    have : (t : c.S) ∈ (PrimeSpectrum.comap i p).asIdeal :=
      le (Ideal.subset_span (Set.mem_singleton _))
    rw [eq] at this
    exact mem_nonZeroDivisors_iff_ne_zero.mp t.prop this
  · intro hx p
    change PrimeSpectrum S at p
    have eq : PrimeSpectrum.comap i p = ⊥ := by
      apply PrimeSpectrum.ext
      apply bot_unique
      intro t ht
      change t = 0
      by_contra e
      exact p.asIdeal.notMem_of_isUnit (hx ⟨t,mem_nonZeroDivisors_iff_ne_zero.mpr e⟩) ht
    exact (congrArg (X.probe c.pt) eq).trans c.probe_bot

end AffChart

/-- A generic point, universal for tests landing at the topological generic point. -/
structure GenericField (X : Sch R) [AlgebraicGeometry.IsIntegral X.scheme.left] where
  F : Type
  [field : Field F]
  [alg : Algebra R F]
  pt : X.pts F
  generic : X.Generic pt
  lift : ∀ {S : Type} [CommRing S] {f : R →+* S} {x : X.pt f}, X.Generic x →
    ∃ (i : F →+* S) (h : i.comp (algebraMap R F) = f), X.map i h pt = x
  uniq : ∀ {S : Type} [CommRing S] {f : R →+* S} {i j : F →+* S}
    {hi : i.comp (algebraMap R F) = f} {hj : j.comp (algebraMap R F) = f},
    X.map i hi pt = X.map j hj pt → i = j

attribute [instance] GenericField.field GenericField.alg

lemma nonempty_genericField (X : Sch R) [AlgebraicGeometry.IsIntegral X.scheme.left] :
    Nonempty X.GenericField := by
  obtain ⟨c,_⟩ := X.exists_affChart_nontrivial
  let F := FractionRing c.S
  let : Algebra R F := ((algebraMap c.S F).comp c.a).toAlgebra
  have w : (algebraMap c.S F).comp c.a = algebraMap R F := rfl
  refine ⟨⟨F, X.map _ w c.pt,
    (c.generic_map_pt_iff _ w).mpr (IsLocalization.map_units F), ?_, ?_⟩⟩
  · intro S _ f x hx
    obtain ⟨i,h,rfl⟩ := c.exists_lift (c.contains_generic hx)
    have u := (c.generic_map_pt_iff i h).mp hx
    let j : F →+* S := IsLocalization.lift u
    have e : j.comp (algebraMap c.S F) = i := IsLocalization.lift_comp u
    have k : j.comp (algebraMap R F) = f := by
      rw [← w, ← RingHom.comp_assoc, e, h]
    exact ⟨j,k,X.map_map_eq e _⟩
  · intro S _ f i j hi hj h
    rw [map_map, map_map] at h
    exact IsLocalization.ringHom_ext (nonZeroDivisors c.S) (c.map_inj h)

variable (X)

opaque genericField : X.GenericField := Classical.choice X.nonempty_genericField

/-- Function field of an integral scheme. See `AffChart.isFractionRing`. -/
def ff : Type := X.genericField.F

instance : Field X.ff := X.genericField.field
instance : Algebra R X.ff := X.genericField.alg

/-- The universal generic point. -/
def eta : X.pts X.ff := X.genericField.pt

lemma generic_eta : X.Generic X.eta := X.genericField.generic

lemma support_eta : X.support X.eta = genericPoint X.scheme.left := X.generic_eta _

lemma eta_inj {i j : X.ff →+* S} {hi : i.comp (algebraMap R X.ff) = f}
    {hj : j.comp (algebraMap R X.ff) = f}
    (h : X.map i hi X.eta = X.map j hj X.eta) : i = j :=
  X.genericField.uniq h

lemma eta_inj' [Algebra R S] {i j : X.ff →ₐ[R] S}
    (h : X.mapPts i X.eta = X.mapPts j X.eta) : i = j :=
  AlgHom.coe_ringHom_injective (X.eta_inj h)

variable {X}

lemma Generic.exists_map_eta {x : X.pt f} (hx : X.Generic x) :
    ∃ (i : X.ff →+* S) (h : i.comp (algebraMap R X.ff) = f), X.map i h X.eta = x :=
  X.genericField.lift hx

lemma Generic.exists_mapPts_eta [Algebra R S] {x : X.pts S} (hx : X.Generic x) :
    ∃ i : X.ff →ₐ[R] S, X.mapPts i X.eta = x := by
  obtain ⟨i,h,e⟩ := hx.exists_map_eta
  exact ⟨⟨i, DFunLike.congr_fun h⟩,e⟩

namespace AffChart

variable (c : X.AffChart) [Nontrivial c.S]

lemma contains_eta : c.contains X.eta := c.contains_generic X.generic_eta

def toFF : c.S →+* X.ff := c.lift c.contains_eta

lemma toFF_a : c.toFF.comp c.a = algebraMap R X.ff := c.lift_a c.contains_eta

lemma map_toFF : X.map _ c.toFF_a c.pt = X.eta := c.map_lift _

lemma toFF_res {d : X.AffChart} [Nontrivial d.S] (h : d ≤ c) :
    d.toFF.comp (res h) = c.toFF :=
  (lift_mono h d.contains_eta).symm

lemma isFractionRing :
    letI := c.toFF.toAlgebra
    IsFractionRing c.S X.ff := by
  let := c.toFF.toAlgebra
  let F := FractionRing c.S
  have h := (c.generic_map_pt_iff (algebraMap c.S F) rfl).mpr (IsLocalization.map_units F)
  obtain ⟨i,k,e⟩ := h.exists_map_eta
  rw [← c.map_toFF, map_map] at e
  have w : i.comp (algebraMap c.S X.ff) = algebraMap c.S F := c.map_inj e
  let j : X.ff →ₐ[c.S] F := ⟨i, DFunLike.congr_fun w⟩
  have hj : Function.Bijective j := by
    refine ⟨j.injective, fun z => ?_⟩
    obtain ⟨x,y,-,rfl⟩ := IsFractionRing.div_surjective c.S z
    exact ⟨algebraMap _ _ x / algebraMap _ _ y, by rw [map_div₀, j.commutes, j.commutes]⟩
  exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective j hj).symm

lemma toFF_injective : Function.Injective c.toFF := by
  let := c.toFF.toAlgebra
  have := c.isFractionRing
  exact IsFractionRing.injective c.S X.ff

end AffChart

instance : IsDominant (X.probe X.eta) :=
  (dominant_iff_generic _).mpr (X.generic_eta _)

lemma hom_ext_eta {u v : X ⟶ Y} [IsSeparated Y.scheme.hom]
    (h : u.onPts X.ff X.eta = v.onPts X.ff X.eta) : u = v := by
  apply (toOver R).map_injective
  ext1
  change u.scheme.left = v.scheme.left
  refine ext_of_isDominant_of_isSeparated Y.scheme.hom (by simp) (X.probe X.eta) ?_
  rw [← probe_app, ← probe_app]
  exact congrArg _ h

variable [AlgebraicGeometry.IsIntegral Y.scheme.left]
  [AlgebraicGeometry.IsIntegral Z.scheme.left]

lemma Generic.app {x : X.pt f} (hx : X.Generic x) (u : X ⟶ Y) [h : IsDominant u.scheme.left] :
    Y.Generic (u.app f x) := by
  intro p
  rw [probe_app, Scheme.Hom.comp_apply, hx]
  exact (dominant_iff_generic _).mp h

lemma dominant_iff_generic_eta (u : X ⟶ Y) :
    IsDominant u.scheme.left ↔ Y.Generic (u.onPts X.ff X.eta) := by
  constructor
  · intro h; exact X.generic_eta.app u
  · intro h
    rw [dominant_iff_generic, ← support_eta, ← support_app]
    exact h _

omit [AlgebraicGeometry.IsIntegral X.scheme.left] [AlgebraicGeometry.IsIntegral Y.scheme.left]
  [AlgebraicGeometry.IsIntegral Z.scheme.left] in
instance dominant_comp (u : X ⟶ Y) (v : Y ⟶ Z)
    [IsDominant u.scheme.left] [IsDominant v.scheme.left] :
    IsDominant (u ≫ v).scheme.left := by
  rw [scheme_comp, Over.comp_left]
  infer_instance

variable (u : X ⟶ Y) (v : Y ⟶ Z) [IsDominant u.scheme.left] [IsDominant v.scheme.left]

namespace NatHom

/-- Pullback of rational functions. -/
def ffMap : Y.ff →ₐ[R] X.ff :=
  (X.generic_eta.app u).exists_mapPts_eta.choose

lemma map_ffMap : Y.mapPts u.ffMap Y.eta = u.onPts X.ff X.eta :=
  (X.generic_eta.app u).exists_mapPts_eta.choose_spec

/-- Degree of the extension of function fields (0 if infinite). -/
def genericDegree : ℕ :=
  letI := u.ffMap.toRingHom.toAlgebra
  Module.finrank Y.ff X.ff

end NatHom

lemma ffMap_comp : (u ≫ v).ffMap = u.ffMap.comp v.ffMap := by
  apply Z.eta_inj'
  rw [NatHom.map_ffMap, ← mapPts_mapPts, NatHom.map_ffMap, ← v.onPts_mapPts, NatHom.map_ffMap]
  rfl

lemma genericDegree_comp :
    (u ≫ v).genericDegree = u.genericDegree * v.genericDegree := by
  let := u.ffMap.toRingHom.toAlgebra
  let := v.ffMap.toRingHom.toAlgebra
  let := (u ≫ v).ffMap.toRingHom.toAlgebra
  have : IsScalarTower Z.ff Y.ff X.ff :=
    .of_algebraMap_eq (DFunLike.congr_fun (ffMap_comp u v))
  rw [mul_comm]
  exact (Module.finrank_mul_finrank Z.ff Y.ff X.ff).symm

lemma genericDegree_one_iff :
    u.genericDegree = 1 ↔ Function.Bijective u.ffMap := by
  let := u.ffMap.toRingHom.toAlgebra
  change Module.finrank Y.ff X.ff = _ ↔ _
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap

instance dominant_id (X : Sch R) : IsDominant (𝟙 X : X ⟶ X).scheme.left := by
  rw [scheme_id, Over.id_left]
  infer_instance

lemma ffMap_id (X : Sch R) [AlgebraicGeometry.IsIntegral X.scheme.left] :
    (𝟙 X : X ⟶ X).ffMap = .id _ _ := by
  apply X.eta_inj'
  rw [NatHom.map_ffMap, mapPts_id]
  rfl

lemma genericDegree_id (X : Sch R) [AlgebraicGeometry.IsIntegral X.scheme.left] :
    (𝟙 X : X ⟶ X).genericDegree = 1 :=
  (genericDegree_one_iff _).mpr (by rw [ffMap_id]; exact Function.bijective_id)

lemma genericDegree_congr {u' : X ⟶ Y} [IsDominant u'.scheme.left] (e : u = u') :
    u.genericDegree = u'.genericDegree := by subst u'; rfl

end Sch

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
