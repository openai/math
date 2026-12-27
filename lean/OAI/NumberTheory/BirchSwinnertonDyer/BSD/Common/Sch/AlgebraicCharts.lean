module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineCharts

/-!
# More affine charts

* `bc`: base change of an affine chart, with ring the tensor product.
* `Above`: relation of being exactly the preimage of a chart.
* Kernel calculation for closed subschemes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CommRingCat (ofHom)
open CategoryTheory AlgebraicGeometry Filter Topology

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R}

variable {U : Type} [CommRing U]

lemma probe_bc_pullback {a : R →+* S} {b : R →+* T} {i : T →+* U} {j : S →+* U}
    (h : IsPushout (ofHom a) (ofHom b) (ofHom j) (ofHom i))
    (e : i.comp b = j.comp a) (x : X.pt b) :
    IsPullback (spMap i) ((X.bc a).probe (f := j) (X.map i e x)) (X.probe x) (X.bcProj a) := by
  have w : spMap i ≫ X.probe x =
      (X.bc a).probe (f := j) (X.map i e x) ≫ X.bcProj a := by rw [probe_bc, probe_map]
  refine .of_bot ?_ w (X.isPullback_bc a)
  rw [probe_over, probe_over]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ h.flip

namespace AffChart

variable (c : X.AffChart) (a : R →+* S)

open scoped TensorProduct

/-- Base change of an affine chart. Ring definitionally tensor product, with the new
base on the left, and structural map the left inclusion. -/
@[instance_reducible]
def bc : (X.bc a).AffChart :=
  letI := a.toAlgebra
  letI := c.a.toAlgebra
  let j : S →+* S ⊗[R] c.S := Algebra.TensorProduct.includeLeftRingHom
  let i : c.S →+* S ⊗[R] c.S := Algebra.TensorProduct.includeRight.toRingHom
  have h := CommRingCat.isPushout_tensorProduct R S c.S
  have e : i.comp c.a = j.comp a := congrArg CommRingCat.Hom.hom h.w.symm
  ⟨_, j, X.map i e c.pt,
    MorphismProperty.of_isPullback (probe_bc_pullback h e c.pt) c.openImmersion⟩

def bcMap : c.S →+* (c.bc a).S :=
  letI := a.toAlgebra
  letI := c.a.toAlgebra
  (Algebra.TensorProduct.includeRight : c.S →ₐ[R] S ⊗[R] c.S).toRingHom

lemma bc_pushout :
    IsPushout (ofHom a) (ofHom c.a) (ofHom (c.bc a).a) (ofHom (c.bcMap a)) :=
  letI := a.toAlgebra
  letI := c.a.toAlgebra
  CommRingCat.isPushout_tensorProduct R S c.S

lemma bc_comm : (c.bcMap a).comp c.a = (c.bc a).a.comp a :=
  congrArg CommRingCat.Hom.hom (c.bc_pushout a).w.symm

lemma bc_pt : (c.bc a).pt = X.map (c.bcMap a) (c.bc_comm a) c.pt := rfl

lemma bc_pullback :
    IsPullback (spMap (c.bcMap a)) ((X.bc a).probe (c.bc a).pt)
      (X.probe c.pt) (X.bcProj a) :=
  probe_bc_pullback (c.bc_pushout a) (c.bc_comm a) c.pt

lemma bc_opens : (c.bc a).opens = X.bcProj a ⁻¹ᵁ c.opens := by
  apply SetLike.ext'
  change Set.range _ = _ ⁻¹' Set.range _
  rw [← Scheme.Pullback.range_snd, ← (c.bc_pullback a).isoPullback_hom_snd]
  exact (c.bc_pullback a).isoPullback.hom.surjective.range_comp _

lemma bc_contains {f : S →+* T} (x : (X.bc a).pt f) :
    (c.bc a).contains x ↔ c.contains (f := f.comp a) x := by
  rw [contains, contains, bc_opens, ← probe_bc a f x]
  constructor <;> rintro h _ ⟨p, rfl⟩ <;> exact h ⟨p, rfl⟩

lemma bc_lift {f : S →+* T} {x : (X.bc a).pt f} (hx : (c.bc a).contains x) :
    ((c.bc a).lift hx).comp (c.bcMap a) = c.lift ((c.bc_contains _ _).mp hx) := by
  let g := (c.bc a).lift hx
  have h : g.comp ((c.bc a).a.comp a) = f.comp a :=
    congrArg (fun i => i.comp a) ((c.bc a).lift_a hx)
  apply c.map_inj (hi := ringHom_triangle (c.bc_comm a) h) (hj := c.lift_a _)
  rw [map_lift, ← X.map_map _ _ _ h]
  exact (c.bc a).map_lift hx

lemma bc_coord {f : S →+* T} (s : c.S) (x : (X.bc a).pt f) :
    (c.bc a).coord (c.bcMap a s) x = c.coord s (f := f.comp a) x := by
  by_cases hx : (c.bc a).contains x
  · rw [coord_of_contains _ hx, coord_of_contains _ ((c.bc_contains _ _).mp hx)]
    exact DFunLike.congr_fun (c.bc_lift a hx) s
  · unfold coord
    rw [_root_.dite_eq_right hx, _root_.dite_eq_right (mt ((c.bc_contains _ _).mpr) hx)]

lemma bc_mono {c d : X.AffChart} (h : c ≤ d) : c.bc a ≤ d.bc a := by
  change (c.bc a).opens ≤ (d.bc a).opens
  rw [bc_opens, bc_opens]
  exact fun _ he => h he

variable {c} {d : Y.AffChart} {u : X ⟶ Y}

lemma MapsTo.bc (h : c.MapsTo u d) : (c.bc a).MapsTo (u.bc a) (d.bc a) :=
  (d.bc_contains a _).mpr (h.contains ((c.bc_contains a _).mp (c.bc a).contains_pt))

lemma MapsTo.bc_map (h : c.MapsTo u d) :
    (h.bc a).map.comp (d.bcMap a) = (c.bcMap a).comp h.map := by
  have hc := (c.bc_contains a _).mp (c.bc a).contains_pt
  calc
    _ = d.lift (h.contains hc) := d.bc_lift a (h.bc a)
    _ = (c.lift hc).comp h.map := h.lift hc
    _ = _ := by rw [show c.lift hc = _ from c.lift_map_pt (c.bcMap a) (c.bc_comm a)]

/-- Source chart is exactly the pullback of target chart. -/
def Above (c : X.AffChart) (u : X ⟶ Y) (d : Y.AffChart) : Prop :=
  c.opens = u.scheme.left ⁻¹ᵁ d.opens

lemma exists_above (u : X ⟶ Y) [IsAffineHom u.scheme.left] (d : Y.AffChart) :
    ∃ c, Above c u d := exists_affChart_opens _ (d.isAffineOpen.preimage _)

lemma exists_above_open (u : X ⟶ Y) [IsOpenImmersion u.scheme.left] (d : Y.AffChart)
    (h : d.opens ≤ u.scheme.left.opensRange) :
    ∃ c, Above c u d :=
  exists_affChart_opens _ (d.isAffineOpen.preimage_of_isOpenImmersion _ h)

namespace Above

variable (h : Above c u d)
include h

lemma opens : c.opens = u.scheme.left ⁻¹ᵁ d.opens := h

lemma contains_iff {f : R →+* S} (x : X.pt f) :
    c.contains x ↔ d.contains (u.app _ x) := by
  rw [contains, contains, h.opens, probe_app]
  constructor <;> rintro k _ ⟨p, rfl⟩ <;> exact k ⟨p, rfl⟩

lemma mapsTo : c.MapsTo u d := (mapsTo_iff ..).mpr h.opens.le

lemma isPullback :
    IsPullback (spMap h.mapsTo.map) (X.probe c.pt) (Y.probe d.pt) u.scheme.left :=
  IsOpenImmersion.isPullback _ _ _ _ h.mapsTo.square.symm h.opens.symm

lemma surjective_map [IsClosedImmersion u.scheme.left] :
    Function.Surjective h.mapsTo.map := by
  have k : IsClosedImmersion (spMap h.mapsTo.map) :=
    MorphismProperty.of_isPullback h.isPullback.flip inferInstance
  suffices ∀ {A B : CommRingCat.{0}} (f : A ⟶ B),
      IsClosedImmersion (Spec.map f) → Function.Surjective f from
    this (ofHom _) k
  intro A B f _ x
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).2 x
  obtain ⟨z, rfl⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2 y
  exact ⟨_, ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f).symm z⟩

/-- A point in the chart image gives factorization of its coordinates. -/
lemma exists_factor {f : R →+* S} (i : d.S →+* S) (e : i.comp d.a = f)
    (hx : Y.map i e d.pt ∈ Set.range (u.app f)) :
    ∃ j, RingHom.comp j h.mapsTo.map = i := by
  obtain ⟨x, he⟩ := hx
  have hc := (h.contains_iff x).mpr (by rw [he]; exact d.contains_map_pt i e)
  refine ⟨c.lift hc, (h.mapsTo.lift hc).symm.trans ?_⟩
  simp only [he]
  exact d.lift_map_pt i e

/-- Kernel containment by testing at the universal quotient point. -/
lemma ker_le (I : Ideal d.S)
    (hI : Y.map (Ideal.Quotient.mk I) rfl d.pt ∈ Set.range (u.app _)) :
    RingHom.ker h.mapsTo.map ≤ I := by
  obtain ⟨j, hj⟩ := h.exists_factor _ rfl hI
  intro s hs
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hj, RingHom.comp_apply, RingHom.mem_ker.mp hs, map_zero]

/-- Kernel from affine equations describing the image. -/
lemma ker_eq_span (s : Set d.S)
    (eqns : ∀ {A} [CommRing A] {g : R →+* A} (i : d.S →+* A) (e : i.comp d.a = g),
      Y.map i e d.pt ∈ Set.range (u.app _) ↔ ∀ z ∈ s, i z = 0) :
    RingHom.ker h.mapsTo.map = Ideal.span s := by
  refine le_antisymm (h.ker_le _ ((eqns _ _).mpr fun _ hz =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hz))) ?_
  apply Ideal.span_le.mpr
  have k := (eqns _ h.mapsTo.triangle).mp ⟨c.pt, h.mapsTo.app_pt.symm⟩
  exact fun _ hz => k _ hz

lemma comp {e : Z.AffChart} {v : Y ⟶ Z} (k : d.Above v e) :
    c.Above (u ≫ v) e := by
  rw [Above, h.opens, k.opens, Sch.scheme_comp]
  rfl

lemma mono {c' : X.AffChart} {d' : Y.AffChart}
    (h' : c'.Above u d') (k : d ≤ d') : c ≤ c' := by
  show c.opens ≤ c'.opens
  rw [h.opens, h'.opens]
  exact fun _ e => k e

lemma bc : (c.bc a).Above (u.bc a) (d.bc a) := by
  rw [Above, bc_opens, bc_opens, h.opens,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, bcProj_naturality]

end Above

lemma above_of_contains {c : X.AffChart}
    (k : ∀ {K} [Field K] {g : R →+* K} (x : X.pt g),
      c.contains x ↔ d.contains (u.app _ x)) :
    c.Above u d := by
  unfold Above
  ext p
  obtain ⟨K, _, g, x, rfl⟩ := exists_support_field p
  have e := k x
  rw [contains_iff, contains_iff, support_app] at e
  exact e

lemma Above.away (h : c.Above u d) (s : d.S) :
    (c.away (h.mapsTo.map s)).Above u (d.away s) := by
  apply above_of_contains
  intro K _ g x
  by_cases hx : c.contains x
  · rw [contains_away_iff _ _ hx, contains_away_iff _ _ (h.mapsTo.contains hx),
      h.mapsTo.lift hx]
    rfl
  · exact iff_of_false (mt (contains_mono (c.away_le _)) hx)
      (mt (contains_mono (d.away_le _)) (mt (h.contains_iff x).mpr hx))

section
variable (c) (u) [IsOpenImmersion u.scheme.left]

/-- The same chart viewed in the target of an open immersion. -/
@[instance_reducible]
def openImage : Y.AffChart where
  S := c.S
  a := c.a
  pt := u.app _ c.pt
  openImmersion := by rw [probe_app]; infer_instance

lemma openImage_opens : (c.openImage u).opens = u.scheme.left ''ᵁ c.opens := by
  apply SetLike.ext'
  change Set.range (Y.probe (u.app _ c.pt)) = _ '' Set.range (X.probe c.pt)
  rw [probe_app]
  exact Set.range_comp u.scheme.left (X.probe c.pt)

lemma above_openImage : c.Above u (c.openImage u) := by
  rw [Above, openImage_opens, Scheme.Hom.preimage_image_eq]

lemma map_openImage : (c.above_openImage u).mapsTo.map = RingHom.id c.S :=
  (c.openImage u).lift_pt

end

lemma Above.bijective_of_mono (h : c.Above u d) [Mono u.scheme.left]
    (k : d.pt ∈ Set.range (u.app _)) : Function.Bijective h.mapsTo.map := by
  obtain ⟨j, hj⟩ := h.exists_factor (.id _) (f := d.a) rfl (by rwa [Y.map_id])
  have ja : j.comp c.a = d.a := by
    rw [← h.mapsTo.triangle, ← RingHom.comp_assoc, hj]; rfl
  have jp : u.app _ (X.map _ ja c.pt) = d.pt := by
    rw [u.naturality, ← h.mapsTo.app_pt]
    exact (Y.map_map_eq hj _).trans (Y.map_id _)
  have e : X.map _ h.mapsTo.triangle (X.map _ ja c.pt) = c.pt := by
    apply u.app_injective_of_mono
    rw [u.naturality, jp, h.mapsTo.app_pt]
  rw [map_map] at e
  have hj' : h.mapsTo.map.comp j = .id _ := c.map_inj (e.trans (X.map_id _).symm)
  have l : Function.LeftInverse j h.mapsTo.map := DFunLike.congr_fun hj
  exact ⟨l.injective, fun x => ⟨j x, DFunLike.congr_fun hj' x⟩⟩

lemma Above.bijective_of_open (h : c.Above u d) [IsOpenImmersion u.scheme.left]
    (k : d.opens ≤ u.scheme.left.opensRange) : Function.Bijective h.mapsTo.map :=
  h.bijective_of_mono ((u.range_app_of_open d.pt).mpr k)

end AffChart

/-- Equations cutting out a subscheme on a chart. -/
def AffChart.CutEquations (d : Y.AffChart) (u : X ⟶ Y) {ι : Type*} (z : ι → d.S) : Prop :=
  ∀ ⦃A⦄ [CommRing A] {f : R →+* A} (i : d.S →+* A) (e : i.comp d.a = f),
    Y.map i e d.pt ∈ Set.range (u.app _) ↔ ∀ j, i (z j) = 0

namespace AffChart.CutEquations

variable {d : Y.AffChart} {u : X ⟶ Y}

variable {ι : Type*} {z : ι → d.S} (h : d.CutEquations u z)
include h

lemma shrink {b : Y.AffChart} (k : b ≤ d) :
    b.CutEquations u (fun j => res k (z j)) := by
  intro A _ f i e
  rw [← map_res k, map_map]
  exact h _ _

lemma ker_eq {c : X.AffChart} (k : c.Above u d) :
    RingHom.ker k.mapsTo.map = Ideal.span (Set.range z) :=
  k.ker_eq_span _ (by intros; rw [h, Set.forall_mem_range])

lemma contains_range {f : R →+* S} {y : Y.pt f} (hy : d.contains y) :
    y ∈ Set.range (u.app _) ↔ ∀ j, d.coord (z j) y = 0 := by
  simp only [d.coord_of_contains hy]
  simpa only [map_lift] using h _ (d.lift_a hy)

/-- Reindex equations without changing their range. -/
lemma reindex {ι' : Type*} (p : ι' → ι) (hp : Function.Surjective p) :
    d.CutEquations u (z ∘ p) := by
  intro A _ f i e
  rw [h, hp.forall (p := fun j => i (z j) = 0)]
  rfl

end AffChart.CutEquations

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
