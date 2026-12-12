import OAI.Geometry.Manifold.Cutting.BoundaryOrientation

/-!
A manifold orientation induces opposite orientations on the two copies of the interface in a closed
or proper cut.
-/

namespace OAI.Geometry.Manifold.Cutting

noncomputable section

open Gluing TangentOrientation
open Filter Set Function TopologicalSpace _root_.Topology _root_.Manifold Module LinearMap
open scoped ContDiff
namespace Orientation
section Side
variable {n : ℕ}
local instance : ChartedSpace ℝ Band := bandAtlas.charts
local instance : ChartedSpace ℝ OpenUnit := unitIntervalAtlas.charts

lemma band_mem (s t : Band) : t ∈ chartDomain bandAtlas.I s := by
 rw [chartDomain, extChartAt_source]
 change t ∈ (chartAt ℝ s).source
 convert (And.intro True.intro True.intro)
 rfl

lemma band_invariant (s t : Band) : toChart (band_mem s t) = ContinuousLinearEquiv.refl ℝ ℝ := by
 ext x
 have g : toChart (band_mem s t) = toChart (band_mem t t) := by
   apply DFunLike.ext
   intro x
   have h :
       (toChart (band_mem s t)).toContinuousLinearMap =
         (toChart (band_mem t t)).toContinuousLinearMap := by
     rw [toChart_eq_mfderiv, toChart_eq_mfderiv]
     rfl
   exact DFunLike.congr_fun h x
 rw [g]
 change transition (mem_extChartAt_source _) _ _ = _
 rw [transition_self]
 rfl

lemma mem_chart_band {S : OpenManifold n} (s : S.X) (y : Band) ⦃p : S.X × Band⦄
    (hp : p.1 ∈ chartDomain S.atlas.I s) :
    p ∈ chartDomain (S.atlas.prod bandAtlas).I (s, y) := by
  rw [chartDomain, extChartAt_source] at *
  exact ⟨hp, by trivial⟩

lemma transition_band {S : OpenManifold n} (s : S.X) (y : Band) ⦃p : S.X × Band⦄
    (hp : p.1 ∈ chartDomain S.atlas.I s) :
 toChart (mem_chart_band s y hp) = (toChart hp).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) := by
   rw [← band_invariant y p.2]
   apply DFunLike.ext
   intro v
   suffices (toChart (mem_chart_band s y hp)).toContinuousLinearMap =
       (toChart hp).toContinuousLinearMap.prodMap (toChart (band_mem y p.2)).toContinuousLinearMap from DFunLike.congr_fun this v
   rw [toChart_eq_mfderiv, toChart_eq_mfderiv, toChart_eq_mfderiv]
   have this :=
     mfderiv_prodMap (I := S.atlas.I) (I' := bandAtlas.I) (J := S.atlas.I) (J' := bandAtlas.I)
       (p := p)
     ((mdifferentiable_chart s).mdifferentiableAt (show p.1 ∈ (chartAt S.atlas.H s).source by rwa [chartDomain, extChartAt_source] at hp))
     ((mdifferentiable_chart y).mdifferentiableAt (show p.2 ∈ (chartAt bandAtlas.H y).source from by trivial))
   rw [chartedSpaceSelf_prod] at this
   exact this

lemma transition_vertical_band {S : OpenManifold n} (x : S.X) (y z : Band) :
    toChart (mem_chart_band x y (mem_extChartAt_source (I := S.atlas.I) x) (p := (x, z))) =
 ContinuousLinearEquiv.refl ℝ (S.atlas.E × ℝ) := by
 rw [transition_band x y (mem_extChartAt_source (I := S.atlas.I) x) (p := (x, z))]; conv => lhs; rw [toChart, transition_self]
 rfl
local instance : PreconnectedSpace Band := (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo)

theorem vertical_band (S : OpenManifold n) (w : Field (S.prod openBand)) (x : S.X) (y z : Band) :
    w.field (x, y) = w.field (x, z) := by
  have h : IsLocallyConstant (fun r : Band => w.field (x, r)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr; intro t
    let k : ContinuousAt (fun r : Band => (x, r)) t :=
      (continuous_const.prodMk continuous_id).continuousAt
    have j := k.tendsto.eventually (w.eventually_eq_in_chart (x, t))
    filter_upwards [j] with r hr
    have ep := hr (mem_chart_band x t (mem_extChartAt_source (I := S.atlas.I) x) (p := (x, r)))
    erw [transition_vertical_band x t r] at ep
    exact (map_id _).symm.trans ep
  exact h.apply_eq_of_preconnectedSpace y z

lemma mfderiv_band (x : Band) :
    mfderiv bandAtlas.I realLine.I ((↑) : Band→ℝ) x = ContinuousLinearMap.id ℝ ℝ := by
 let t := mem_extChartAt_source (I := bandAtlas.I) x
 calc
   _ = (toChart (t : x ∈ chartDomain bandAtlas.I x)).toContinuousLinearMap := by exact (toChart_eq_mfderiv t).symm
   _ = _ := by rw [band_invariant]; rfl

lemma mfderiv_pos (x : OpenUnit) :
    mfderiv unitIntervalAtlas.I realLine.I ((↑) : OpenUnit→ℝ) x = ContinuousLinearMap.id ℝ ℝ := by
 let t := mem_extChartAt_source (I := unitIntervalAtlas.I) x
 calc
   _ = (toChart (t : x ∈ chartDomain unitIntervalAtlas.I x)).toContinuousLinearMap := by exact (toChart_eq_mfderiv t).symm
   _ = _ := by rw [pos_invariant]; rfl

lemma mfderiv_posBand (x : OpenUnit) :
    mfderiv unitIntervalAtlas.I bandAtlas.I posBand x = ContinuousLinearMap.id ℝ ℝ := by
 have eq :=
   mfderiv_comp x ((localDiffeo_val (-1) 1 (posBand x)).mdifferentiableAt (by simp))
     ((localDiffeo_posBand x).mdifferentiableAt (by simp))
 change mfderiv unitIntervalAtlas.I realLine.I ((Subtype.val : Band→ℝ) ∘ posBand) x = _ at eq
 rw [mfderiv_band] at eq
 apply DFunLike.ext
 intro z
 exact (DFunLike.congr_fun eq.symm z).trans (DFunLike.congr_fun (mfderiv_pos x) z)

lemma mfderiv_negBand (x : OpenUnit) :
    mfderiv unitIntervalAtlas.I bandAtlas.I negBand x = -(ContinuousLinearMap.id ℝ ℝ) := by
 have eq :=
   mfderiv_comp x ((localDiffeo_val (-1) 1 (negBand x)).mdifferentiableAt (by simp))
     ((localDiffeo_negBand x).mdifferentiableAt (by simp))
 change mfderiv unitIntervalAtlas.I realLine.I ((Subtype.val : Band→ℝ) ∘ negBand) x = _ at eq
 rw [mfderiv_band] at eq
 have h := mfderiv_neg (I := unitIntervalAtlas.I) (x := x) (f := (Subtype.val : OpenUnit → ℝ))
 change mfderiv _ _ _ _ = -_ at h
 apply DFunLike.ext; intro z
 exact ((DFunLike.congr_fun eq.symm z).trans (DFunLike.congr_fun h z)).trans
   (congrArg (fun w : ℝ => -w) (DFunLike.congr_fun (mfderiv_pos x) z))

lemma tangentMap_positiveSide (K : OpenManifold n) (x : K.X × OpenUnit) :
    AtlasOrientation.derivativeEquiv (localDiffeo_positiveSide K.atlas x) =
    ContinuousLinearEquiv.refl ℝ (K.atlas.E × ℝ) := by
   have eq :=
     mfderiv_prodMap (f := _root_.id) (J := K.atlas.I) (p := x) (mdifferentiableAt_id
         (I := K.atlas.I)) ((localDiffeo_posBand x.2).mdifferentiableAt (by simp))
   rw [mfderiv_posBand, mfderiv_id] at eq
   apply DFunLike.ext
   intro v
   exact DFunLike.congr_fun eq v

abbrev reflectHeight (K : OpenManifold n) :=
  (ContinuousLinearEquiv.refl ℝ K.atlas.E).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ))

lemma tangentMap_negativeSide (K : OpenManifold n) (x : K.X × OpenUnit) :
    AtlasOrientation.derivativeEquiv (localDiffeo_negativeSide K.atlas x) = reflectHeight K := by
   have eq :=
     mfderiv_prodMap (f := _root_.id) (J := K.atlas.I) (p := x) (mdifferentiableAt_id
         (I := K.atlas.I)) ((localDiffeo_negBand x.2).mdifferentiableAt (by simp))
   rw [mfderiv_negBand, mfderiv_id] at eq
   apply DFunLike.ext
   intro v
   exact DFunLike.congr_fun eq v

lemma reflectHeight_det (K : OpenManifold n) :
    (reflectHeight K).toLinearEquiv.toLinearMap.det < 0 := by
 change ((LinearMap.id : K.atlas.E →ₗ[ℝ] K.atlas.E).prodMap (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ))).det < 0
 rw [LinearMap.det_prodMap]
 simp

lemma reflectHeight_reverses (K : OpenManifold n) (a : ModelOrientation (K.atlas.E × ℝ) (n+1)) :
 TangentOrientation.map (reflectHeight K) _ a = -a := by
 rw [TangentOrientation.map, Orientation.map_eq_neg_iff_det_neg]
 · exact reflectHeight_det K
 simp [← K.atlas.dim]

end Side

variable {n : ℕ}
variable {K : OpenManifold n} {A B : RegionOver K} {X : OpenManifold (n+1)} (P : ClosedCut A B X)

variable {m : ℕ} {U V L : OpenManifold m}

theorem pullback_comp {f : U.X→V.X} {g : V.X→ L.X} (p : U.atlas.LocalDiffeo V.atlas f)
 (q : V.atlas.LocalDiffeo L.atlas g) (w : Field L) :
 AtlasOrientation.pullback p U.atlas.dim (AtlasOrientation.pullback q V.atlas.dim w) =
 AtlasOrientation.pullback (SmoothStructure.LocalDiffeo.comp p q) U.atlas.dim w := by
 apply ((AtlasOrientation.preserves_iff_eq_pullback _ _ _).mp ?_)
 exact (AtlasOrientation.preserves_pullback p U.atlas.dim _).comp
   (AtlasOrientation.preserves_pullback q V.atlas.dim _) _

theorem pullback_congr {f g : U.X →V.X} (j : f = g) (p : U.atlas.LocalDiffeo V.atlas f)
    (q : U.atlas.LocalDiffeo V.atlas g)
 (w : Field V) : AtlasOrientation.pullback p U.atlas.dim w = AtlasOrientation.pullback q U.atlas.dim w := by subst g; rfl

def fromLeft (w : Field X) : Field A.manifold.inner.domain :=
 AtlasOrientation.pullback P.smooth.red A.manifold.inner.domain.atlas.dim w

def fromRight (w : Field X) : Field B.manifold.inner.domain :=
 AtlasOrientation.pullback P.smooth.blue B.manifold.inner.domain.atlas.dim w

def onTube (w : Field X) : Field (K.prod openBand) :=
 AtlasOrientation.pullback P.smooth.tube_local (K.prod openBand).atlas.dim w

lemma right_square (x : K.X × OpenUnit) :
    P.gluing.j (B.manifold.inner.f (B.manifold.innerCollar x)) =
    P.gluing.tube (positiveSide x) := by
 rw [B.manifold.map_innerCollar]
 exact (P.gluing.tube_pos x.1 _).symm

lemma left_square (x : K.X × OpenUnit) :
    P.gluing.i (A.manifold.inner.f (A.manifold.innerCollar x)) =
    P.gluing.tube (negativeSide x) := by
 rw [A.manifold.map_innerCollar]
 exact (P.gluing.tube_neg x.1 _).symm

theorem squareRight (w : Field X) :
 AtlasOrientation.pullback B.manifold.innerCollar_local (K.prod openUnitInterval).atlas.dim
   (fromRight P w) =
 AtlasOrientation.pullback (localDiffeo_positiveSide K.atlas) (K.prod openUnitInterval).atlas.dim
   (onTube P w) := by
 let l := B.manifold.innerCollar_local
 let r := P.smooth.blue
 let m := localDiffeo_positiveSide K.atlas
 let n := P.smooth.tube_local
 have h :=
   pullback_comp (U := K.prod openUnitInterval) (V := B.manifold.inner.domain) (L := X) l r w
 have g := pullback_comp (U := K.prod openUnitInterval) (V := K.prod openBand) (L := X) m n w
 exact (h.trans (pullback_congr (U := K.prod openUnitInterval) (V := X)
   (funext (right_square P)) (SmoothStructure.LocalDiffeo.comp l r) (SmoothStructure.LocalDiffeo.comp m n) w)).trans g.symm

theorem squareLeft (w : Field X) :
 AtlasOrientation.pullback A.manifold.innerCollar_local (K.prod openUnitInterval).atlas.dim
   (fromLeft P w) =
 AtlasOrientation.pullback (localDiffeo_negativeSide K.atlas) (K.prod openUnitInterval).atlas.dim
   (onTube P w) := by
 let l := A.manifold.innerCollar_local
 let r := P.smooth.red
 let m := localDiffeo_negativeSide K.atlas
 let n := P.smooth.tube_local
 have h :=
   pullback_comp (U := K.prod openUnitInterval) (V := A.manifold.inner.domain) (L := X) l r w
 have g := pullback_comp (U := K.prod openUnitInterval) (V := K.prod openBand) (L := X) m n w
 exact (h.trans (pullback_congr (U := K.prod openUnitInterval) (V := X)
   (funext (left_square P)) (SmoothStructure.LocalDiffeo.comp l r) (SmoothStructure.LocalDiffeo.comp m n) w)).trans g.symm

@[simp] lemma right_basis (w : Field X) (x : K.X) (t : OpenUnit) :
 extend K.atlas.dim ((boundary B (fromRight P w)).field x) = (onTube P w).field (x, posBand t) := by
 have m :=
   AtlasOrientation.preserves_pullback (localDiffeo_positiveSide K.atlas)
     (K.prod openUnitInterval).atlas.dim (onTube P w) (x, t)
 unfold AtlasOrientation.PreservesAt at m
 rw [tangentMap_positiveSide K] at m
 erw [boundary_eq B _ x t, squareRight P w]
 exact (map_id _).symm.trans m

@[simp] lemma left_basis (w : Field X) (x : K.X) (t : OpenUnit) :
 -(extend K.atlas.dim ((boundary A (fromLeft P w)).field x)) = (onTube P w).field
   (x, negBand t) := by
 have m :=
   AtlasOrientation.preserves_pullback (localDiffeo_negativeSide K.atlas)
     (K.prod openUnitInterval).atlas.dim (onTube P w) (x, t)
 unfold AtlasOrientation.PreservesAt at m
 rw [tangentMap_negativeSide K] at m
 erw [boundary_eq A _ x t, squareLeft P w]
 exact ((reflectHeight_reverses K _).symm).trans m

theorem opposite (w : Field X) : boundary B (fromRight P w) = (boundary A (fromLeft P w)).neg := by
 apply AtlasOrientation.ext
 funext x
 apply (extend K.atlas.dim).injective
 let t : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
 change _ = extend _ (- _)
 rw [right_basis P w x t, extend_neg, left_basis P w x t]
 exact vertical_band K (onTube P w) x (posBand t) (negBand t)

end Orientation

end

end OAI.Geometry.Manifold.Cutting

namespace OAI.Geometry.Manifold.Cutting

noncomputable section

open Gluing TangentOrientation
open Filter Set Function TopologicalSpace _root_.Topology _root_.Manifold Module LinearMap
open scoped ContDiff
namespace Orientation
variable {n : ℕ} {K L : OpenManifold n} {A : RegionOver K} {B : RegionOver L}
local instance : ChartedSpace ℝ OpenUnit := unitIntervalAtlas.charts

lemma boundary_tangentMap (f : K.atlas.Diffeo L.atlas) (p : K.X × OpenUnit) :
 AtlasOrientation.derivativeEquiv (SmoothStructure.LocalDiffeo.prod f.isLocalDiffeomorph
     unitIntervalAtlas.id_local p) =
   (AtlasOrientation.derivativeEquiv (f.isLocalDiffeomorph p.1)).prodCongr
     (ContinuousLinearEquiv.refl ℝ ℝ) := by
 let eq := mfderiv_prodMap (f := f) (g := _root_.id) (J' := unitIntervalAtlas.I) (p := p)
      ((f.isLocalDiffeomorph p.1).mdifferentiableAt (by simp)) (mdifferentiableAt_id (I := unitIntervalAtlas.I))
 rw [mfderiv_id] at eq
 apply DFunLike.ext
 intro v
 exact DFunLike.congr_fun eq v

private theorem exists_positiveHeight (U : Set Half) (W : U ∈ 𝓝 (0 : Half)) :
    ∃ t : OpenUnit, toHalf t ∈ U := by
 obtain ⟨r, h, i⟩ := Metric.mem_nhds_iff.mp W
 have k : 0 < min r (1 : ℝ) := lt_min h zero_lt_one
 obtain ⟨z, hz, hz'⟩ := exists_between k
 let t : OpenUnit := ⟨z, hz, hz'.trans_le (min_le_right ..)⟩
 refine ⟨t, i ?_⟩
 change dist (toHalf t) 0 < r
 change dist z (0 : ℝ) < r
 rw [Real.dist_eq, sub_zero, abs_of_pos hz]
 exact hz'.trans_le (min_le_left ..)

private theorem innerCollar_germ (f : CollaredEquiv A B) : ∃ t : OpenUnit, ∀ x : K.X,
 (B.manifold.innerCollar ∘ Prod.map (f.boundaryMap) (_root_.id (α := OpenUnit))) =ᶠ[𝓝 (x, t)]
   f.preservesGerm.innerDiffeo ∘ A.manifold.innerCollar := by
 obtain ⟨U, w, i, j⟩ := mem_nhds_iff.mp f.preservesGerm.map_collar_germ
 obtain ⟨t, ht⟩ := exists_positiveHeight U (i.mem_nhds j)
 refine ⟨t, fun x => ?_⟩
 let c := toHalf ∘ @Prod.snd K.X OpenUnit
 have h : Continuous c := isOpenEmbedding_toHalf.continuous.comp continuous_snd
 filter_upwards [h.continuousAt (x := (x, t)) (i.mem_nhds ht)] with y hy
 dsimp only [Function.comp_apply, id_eq]
 apply B.manifold.inner.open_emb.injective
 rw [f.preservesGerm.map_innerDiffeo, A.manifold.map_innerCollar, B.manifold.map_innerCollar]
 exact (w hy y.1).symm

private theorem pullback_germ {m : ℕ} {X Y : OpenManifold m} {f g : X.X → Y.X}
    (p : X.atlas.LocalDiffeo Y.atlas f) (q : X.atlas.LocalDiffeo Y.atlas g) (t : Field Y) (x : X.X)
    (h : f =ᶠ[𝓝 x] g) :
 (AtlasOrientation.pullback p X.atlas.dim t).field x =
   (AtlasOrientation.pullback q X.atlas.dim t).field x := by
 have j : AtlasOrientation.derivativeEquiv (p x) = AtlasOrientation.derivativeEquiv (q x) :=
   DFunLike.ext _ _ fun v =>
   DFunLike.congr_fun (h.mfderiv_eq (I := X.atlas.I) (I' := Y.atlas.I)) v
 rw [AtlasOrientation.pullback_apply, AtlasOrientation.pullback_apply, j, h.eq_of_nhds]

theorem boundary_pullback (f : CollaredEquiv A B) (b : Field B.manifold.inner.domain) :
 boundary A (AtlasOrientation.pullback f.preservesGerm.innerDiffeo.isLocalDiffeomorph
     A.manifold.inner.domain.atlas.dim b) =
 AtlasOrientation.pullback f.boundaryMap.isLocalDiffeomorph K.atlas.dim (boundary B b) := by
 let p := f.boundaryMap
 let r := f.preservesGerm.innerDiffeo
 let D := SmoothStructure.LocalDiffeo.prod p.isLocalDiffeomorph unitIntervalAtlas.id_local
 obtain ⟨t, e⟩ := innerCollar_germ f
 apply AtlasOrientation.ext
 funext x
 let y := (x, t)
 let a :=
   AtlasOrientation.pullback f.preservesGerm.innerDiffeo.isLocalDiffeomorph
     A.manifold.inner.domain.atlas.dim b
 let c := AtlasOrientation.pullback f.boundaryMap.isLocalDiffeomorph K.atlas.dim (boundary B b)
 apply (extend K.atlas.dim).injective
 let w :=
   AtlasOrientation.pullback D (K.prod openUnitInterval).atlas.dim
     (AtlasOrientation.pullback B.manifold.innerCollar_local (L.prod openUnitInterval).atlas.dim b)
 have h :
     (AtlasOrientation.pullback A.manifold.innerCollar_local (K.prod openUnitInterval).atlas.dim
         a).field y = w.field y := by
   let l := A.manifold.innerCollar_local
   let u := r.isLocalDiffeomorph
   let q := B.manifold.innerCollar_local
   have eq :=
     pullback_germ (X := K.prod openUnitInterval) (Y := B.manifold.inner.domain)
       (SmoothStructure.LocalDiffeo.comp D q)
     (SmoothStructure.LocalDiffeo.comp l u) b y (e x)
   have h1 :=
     congrArg (fun d : Field (K.prod openUnitInterval) => d.field y)
       (pullback_comp (U := K.prod openUnitInterval) (V := A.manifold.inner.domain)
         (L := B.manifold.inner.domain) l u b)
   have h2 :=
     congrArg (fun d : Field (K.prod openUnitInterval) => d.field y)
       (pullback_comp (U := K.prod openUnitInterval) (V := L.prod openUnitInterval)
         (L := B.manifold.inner.domain) D q b)
   exact (h1.trans eq.symm).trans h2.symm
 change extend K.atlas.dim ((boundary A a).field x) = extend K.atlas.dim (c.field x)
 rw [boundary_eq _ _ _ t]

 apply Eq.trans h
 apply (TangentOrientation.map (AtlasOrientation.derivativeEquiv (D y)) _).injective
 have k :=
   AtlasOrientation.preserves_pullback D (K.prod openUnitInterval).atlas.dim
     (AtlasOrientation.pullback B.manifold.innerCollar_local (L.prod openUnitInterval).atlas.dim b)
     y
 apply Eq.trans k
 symm
 have j :=
   AtlasOrientation.preserves_pullback f.boundaryMap.isLocalDiffeomorph K.atlas.dim (boundary B b) x

 change TangentOrientation.map (AtlasOrientation.derivativeEquiv (SmoothStructure.LocalDiffeo.prod
       f.boundaryMap.isLocalDiffeomorph unitIntervalAtlas.id_local y)) (n+1)
   (extend _ (c.field x)) = _
 rw [boundary_tangentMap f.boundaryMap y]
 apply Eq.trans ((extend_natural K.atlas.dim _ L.atlas.dim _).symm)
 apply Eq.trans (congrArg (extend L.atlas.dim) (show _ from j))
 exact boundary_eq B b (f.boundaryMap x) t

end Orientation

end

end OAI.Geometry.Manifold.Cutting

namespace OAI.Geometry.Manifold.Cutting

noncomputable section

open Gluing TangentOrientation
open Filter Set Function TopologicalSpace _root_.Topology _root_.Manifold Module LinearMap
open scoped ContDiff
namespace Orientation
section Crunch
variable {n : ℕ} {K : OpenManifold n} {R B : RegionOver K}
 {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace K.X] (L : Corner M R.manifold B.manifold) (S : OpenManifold (n+1))
   (P : CollarGluing R.manifold.collar B.manifold.collar S.X)
 (st : P.Smooth S.atlas) (b : Rounding.CornerMap)

local instance : ChartedSpace ℝ OpenUnit := unitIntervalAtlas.charts
local notation "A" => R.manifold.inner.domain
local notation "ρ" => L.innerCollar
local notation "ℓ" => P.i ∘ R.manifold.inner.f
local notation "π" => CollarGluing.innerTile P b
local notation "ℭ" => CollarGluing.roundCorner P b L S.atlas st

def roundedRegion : RegionOver S where X := M; manifold := ℭ

variable {L S P}

omit st [T2Space M] [SecondCountableTopology M] in
private lemma inner_not_boundary (t : OpenUnit) : ∃ a : Half, ∀ x : R.manifold.inner.domain.X,
    R.manifold.inner.f x ∉ R.manifold.collar.truncation a →
 π =ᶠ[𝓝 (x, t)] Prod.map ℓ (_root_.id (α := OpenUnit)) := by
 obtain ⟨a, h⟩ := b.flatRed (toHalf t)
 refine ⟨a, fun x hx => ?_⟩
 let r : (A).X × OpenUnit → R.X := R.manifold.inner.f ∘ Prod.fst
 let k : (A).X × OpenUnit → Half := toHalf ∘ Prod.snd
 have i : {y : (A).X × OpenUnit | r y ∈ (R.manifold.collar.truncation a)ᶜ} ∈ 𝓝 (x,t) :=
   Tendsto.eventually ((R.manifold.inner.open_emb.continuous.comp continuous_fst).continuousAt (x := (x, t)))
      ((R.manifold.collar.isCompact_truncation a).isClosed.isOpen_compl.mem_nhds hx)
 have j : Tendsto k (𝓝 (x, t)) (𝓝 (toHalf t)) :=
   (isOpenEmbedding_toHalf.continuous.comp continuous_snd).continuousAt
 filter_upwards [i, j.eventually h] with p ip jp
 apply CollarGluing.isOpenEmbedding_includePositive.injective
 rw [CollarGluing.map_innerTile]
 dsimp only [CollarGluing.includePositive]
 by_cases e : r p ∈ range R.manifold.collar.map
 · obtain ⟨⟨v, u⟩, k⟩ := e
   have Y : a < u := lt_of_not_ge fun w => ip (k ▸ (R.manifold.collar.mem_truncation_iff ..).2 w)
   change P.tile _ (r p, toHalf _) = Prod.map _ _ _
   change ∀ x : Half, a ≤ x → b.map (x, toHalf p.2) = (Band.neg x, toHalf p.2) at jp
   rw [← k, P.tile_collar, jp u Y.le]
   change (P.tube (v, Band.neg u), toHalf p.2) = (P.i (r p), toHalf p.2)
   rw [← k, P.tube_neg]
 change P.tile _ (r p, toHalf _) = Prod.map _ _ _
 rw [P.tile_off _ _ _ e]
 rfl

omit [CompactSpace K.X] in
private theorem field_ext (w u : AtlasOrientation R.manifold.inner.domain.atlas.I (A).X (n+1))
    (a : Half)
    (h : ∀ x : (A).X, R.manifold.inner.f x ∉ R.manifold.collar.truncation a → w.field x =
        u.field x) :
 w = u := by
 apply AtlasOrientation.ext; funext x
 by_cases i : R.manifold.inner.f x ∈ R.manifold.collar.truncation a
 · rcases i with ⟨⟨z, y⟩, -, e⟩
   obtain ⟨t, rfl⟩ := Band.exists_toHalf (show y ≠ 0 from fun k => R.manifold.inner_not_boundary x ⟨z, (by rw [k] at e; exact e)⟩)
   obtain rfl : R.manifold.innerCollar (z, t) = x :=
     R.manifold.inner.open_emb.injective ((R.manifold.map_innerCollar _).trans e)
   let c (u : OpenUnit) := R.manifold.innerCollar (z, u)
   have I : Continuous c :=
     R.manifold.innerCollar_local.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
   let T := {t : OpenUnit | w.field (c t)=u.field (c t)}
   have C : IsClopen T :=
     ⟨isOpen_compl_iff.mp ((AtlasOrientation.isOpen_ne w u).preimage I),
         (AtlasOrientation.isOpen_eq w u).preimage I⟩
   have N : T.Nonempty := by
     obtain ⟨s, hs, hs'⟩ := exists_between a.prop.2
     let p : OpenUnit := ⟨s, lt_of_le_of_lt a.prop.1 hs, hs'⟩
     refine ⟨p, ?_⟩
     change w.field _ = u.field _
     apply h
     have j := (R.manifold.collar.mem_truncation_iff a z (toHalf p))
     rw [show c p = R.manifold.innerCollar (z, p) from rfl, R.manifold.map_innerCollar]
     exact mt j.mp (not_le.mpr hs)
   let : PreconnectedSpace OpenUnit := (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo)
   exact (show t ∈ T from C.eq_univ N ▸ mem_univ _)
 exact h x i

private theorem pullback_congr_at {m : ℕ} {X Y : OpenManifold m} {f g : X.X → Y.X}
 (a : X.atlas.LocalDiffeo Y.atlas f) (c : X.atlas.LocalDiffeo Y.atlas g)
 (x : X.X) (t : Field Y) (h : f =ᶠ[𝓝 x] g) :
 (AtlasOrientation.pullback a X.atlas.dim t).field x =
   (AtlasOrientation.pullback c X.atlas.dim t).field x := by
 have j : AtlasOrientation.derivativeEquiv (a x) = AtlasOrientation.derivativeEquiv (c x) :=
   DFunLike.ext _ _ fun v =>
   DFunLike.congr_fun (h.mfderiv_eq (I := X.atlas.I) (I' := Y.atlas.I)) v
 rw [AtlasOrientation.pullback_apply, AtlasOrientation.pullback_apply, j, h.eq_of_nhds]

omit [T2Space M] [SecondCountableTopology M] in
theorem collars_agree (x : (A).X × OpenUnit) : (ℭ).innerCollar (π x) = ρ x := by
 apply L.inner.open_emb.injective
 change (ℭ).inner.f _ = _
 rw [CollaredManifold.map_innerCollar]
 exact (congrArg (P.rounding b L) (P.map_innerTile b x)).trans ((P.rounding_red ..).trans
     (L.map_innerCollar x).symm)

variable (L S P)

def face (w : Field L.inner.domain) : Field (A) :=
 let t : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
 atHeight _ (AtlasOrientation.pullback L.local_innerCollar ((A).atlas.prod unitIntervalAtlas).dim w) t

omit [T2Space M] [SecondCountableTopology M] [CompactSpace K.X] in
lemma face_eq (w : Field L.inner.domain) (x : (A).X) (t : OpenUnit) :
 extend (A).atlas.dim ((face L w).field x) =
 (AtlasOrientation.pullback L.local_innerCollar ((A).atlas.prod unitIntervalAtlas).dim w).field
   (x, t) := by
 erw [face, atHeight_const _ _ _ t]
 exact Equiv.apply_symm_apply ..

lemma boundary_tangentMap_local {m : ℕ} {U V : OpenManifold m} {f : U.X → V.X}
    (h : U.atlas.LocalDiffeo V.atlas f) (p : U.X × OpenUnit) :
 AtlasOrientation.derivativeEquiv (SmoothStructure.LocalDiffeo.prod h unitIntervalAtlas.id_local
     p) =
   (AtlasOrientation.derivativeEquiv (h p.1)).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) := by
 let eq := mfderiv_prodMap (f := f) (g := _root_.id) (J' := unitIntervalAtlas.I) (p := p)
      ((h p.1).mdifferentiableAt (by simp)) (mdifferentiableAt_id (I := unitIntervalAtlas.I))
 rw [mfderiv_id] at eq
 apply DFunLike.ext
 intro v
 exact DFunLike.congr_fun eq v

theorem face_eq_pullback (w : Field L.inner.domain) : face L w =
    AtlasOrientation.pullback st.red (A).atlas.dim (boundary (roundedRegion L S P st b) w) := by
 let t : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
 let w' := AtlasOrientation.pullback (ℭ).innerCollar_local (S.prod openUnitInterval).atlas.dim w
 let v := boundary (roundedRegion L S P st b) w -- On boundary S.
 let adj := AtlasOrientation.pullback st.red (A).atlas.dim v
 obtain ⟨a, hi⟩ := inner_not_boundary (P := P) b t
 apply field_ext (a := a)
 intro x hx
 apply (extend (A).atlas.dim).injective
 rw [face_eq L w x t]
 let l := L.local_innerCollar
 let d := (ℭ).innerCollar_local
 let k := CollarGluing.innerTile_local P b S.atlas st
 let p := SmoothStructure.LocalDiffeo.prod st.red unitIntervalAtlas.id_local
 have hh :
     (AtlasOrientation.pullback l ((A).prod openUnitInterval).atlas.dim w).field (x, t) =
       (AtlasOrientation.pullback p ((A).prod openUnitInterval).atlas.dim w').field (x, t) := by
   have hs : L.innerCollar = (ℭ).innerCollar ∘ π := Eq.symm (funext (collars_agree st b))
   let a :=
     pullback_congr (U := (A).prod openUnitInterval) (V := L.inner.domain) hs l
       (SmoothStructure.LocalDiffeo.comp k d) w
   let f :=
     a.trans (pullback_comp (U := (A).prod openUnitInterval) (V := S.prod openUnitInterval)
         (L := L.inner.domain) k d w).symm
   refine (congrArg (fun v : Field ((A).prod openUnitInterval) => v.field (x, t)) f).trans ?_
   exact pullback_congr_at (X := (A).prod openUnitInterval) (Y := S.prod openUnitInterval) k p
     (x, t) w' (hi x hx)
 apply hh.trans
 let e := AtlasOrientation.preserves_pullback p ((A).prod openUnitInterval).atlas.dim w' (x, t)
 apply (TangentOrientation.map (AtlasOrientation.derivativeEquiv (p (x, t))) _).injective
 apply Eq.trans e
 symm
 rw [boundary_tangentMap_local (U := A) st.red]
 let eq := AtlasOrientation.preserves_pullback st.red (A).atlas.dim v x
 let r :=
   extend_natural (A).atlas.dim (AtlasOrientation.derivativeEquiv (st.red x)) S.atlas.dim
     (adj.field x)
 exact (r.symm.trans (congrArg (extend S.atlas.dim) (show _ from eq))).trans
   (boundary_eq (roundedRegion L S P st b) w _ t)
end Crunch

section Transport

variable {n : ℕ} {X : Region (n+1)} {K : OpenManifold n} [CompactSpace K.X] {R L : RegionOver K}
 (C : RoundedCorner X R L)
/-- Restrict out X to the part of ∂X that is the shared red face of interior. -/
def redFace (w : Field X.overBoundary.manifold.inner.domain) : Field R.manifold.inner.domain :=
 AtlasOrientation.pullback (SmoothStructure.LocalDiffeo.comp C.smooth.red
     C.roundedEquiv.boundaryMap.isLocalDiffeomorph) R.manifold.inner.domain.atlas.dim
   (boundary X.overBoundary w)

set_option backward.isDefEq.respectTransparency false in

theorem restrict (w : Field X.overBoundary.manifold.inner.domain) :
 redFace C w = face C.corner (AtlasOrientation.pullback
     C.roundedEquiv.preservesGerm.innerDiffeo.isLocalDiffeomorph C.corner.inner.domain.atlas.dim
     w) := by
 dsimp only [redFace]
 rw [face_eq_pullback C.corner C.boundary C.gluing C.smooth C.rounding]
 erw [boundary_pullback C.roundedEquiv w]
 exact Eq.symm (pullback_comp (U := R.manifold.inner.domain) (V := C.boundary)
     (L := X.boundary) C.smooth.red C.roundedEquiv.boundaryMap.isLocalDiffeomorph _)

end Transport

local instance : ChartedSpace ℝ OpenUnit := unitIntervalAtlas.charts
variable {n : ℕ} {A B X : Region (n+1)} {K : OpenManifold n} [CompactSpace K.X]
 {R L P : RegionOver K} (c : ProperCut A B X R L P)

abbrev onLeft (w : Field X.manifold.inner.domain) : Field A.manifold.inner.domain :=
  AtlasOrientation.pullback c.local_innerLeft A.manifold.inner.domain.atlas.dim w

abbrev onRight (w : Field X.manifold.inner.domain) : Field B.manifold.inner.domain :=
  AtlasOrientation.pullback c.local_innerRight B.manifold.inner.domain.atlas.dim w

abbrev onSeamTube (w : Field X.manifold.inner.domain) :
    Field (R.manifold.inner.domain.prod openBand) :=
 AtlasOrientation.pullback c.collarInterior_local (R.manifold.inner.domain.prod openBand).atlas.dim
   w

set_option backward.isDefEq.respectTransparency false in

def leftPath :=
  c.innerLeft ∘ (c.left.roundedEquiv.preservesGerm.innerDiffeo) ∘ c.left.corner.innerCollar

lemma leftPath_eq (x : R.manifold.inner.domain.X × OpenUnit) :
    leftPath c x = c.collarInterior (negativeSide x) := by
  apply X.manifold.inner.open_emb.injective
  dsimp only [leftPath, Function.comp_apply]
  rw [ProperCut.map_innerLeft]
  change c.i _ = _
  erw [c.left.roundedEquiv.preservesGerm.map_innerDiffeo]

  rw [Homeomorph.symm_apply_apply]
  change c.i (c.left.corner.inner.f _) = _
  rw [c.left.corner.map_innerCollar, c.map_collarInterior]
  exact (c.sides.tube_neg ..).symm

set_option backward.isDefEq.respectTransparency false in
def rightPath :=
  c.innerRight ∘ (c.right.roundedEquiv.preservesGerm.innerDiffeo) ∘ c.right.corner.innerCollar

lemma rightPath_eq (x : R.manifold.inner.domain.X × OpenUnit) :
    rightPath c x = c.collarInterior (positiveSide x) := by
  apply X.manifold.inner.open_emb.injective
  dsimp only [rightPath, Function.comp_apply]
  rw [ProperCut.map_innerRight]
  change c.j _ = _
  erw [c.right.roundedEquiv.preservesGerm.map_innerDiffeo, Homeomorph.symm_apply_apply]
  change c.j (c.right.corner.inner.f _) = _
  rw [c.right.corner.map_innerCollar, c.map_collarInterior]
  exact (c.sides.tube_pos ..).symm

-- Corners pull equality exactly as root.
set_option backward.isDefEq.respectTransparency false in
theorem pullback_left_neck (w : Field X.manifold.inner.domain) :
 AtlasOrientation.pullback c.left.corner.local_innerCollar
   (R.manifold.inner.domain.prod openUnitInterval).atlas.dim
    (AtlasOrientation.pullback c.left.roundedEquiv.preservesGerm.innerDiffeo.isLocalDiffeomorph
        c.left.corner.inner.domain.atlas.dim (onLeft c w)) =
 AtlasOrientation.pullback (localDiffeo_negativeSide R.manifold.inner.domain.atlas)
   (R.manifold.inner.domain.prod openUnitInterval).atlas.dim (onSeamTube c w) := by
 let h := c.left.corner.local_innerCollar
 let j := c.left.roundedEquiv.preservesGerm.innerDiffeo.isLocalDiffeomorph
 let g := c.local_innerLeft
 have eq :=
   pullback_comp (U := c.left.corner.inner.domain) (V := A.manifold.inner.domain)
     (L := X.manifold.inner.domain) j g w
 let u := R.manifold.inner.domain.prod openUnitInterval
 have e :=
   congrArg (fun q : Field c.left.corner.inner.domain => AtlasOrientation.pullback h u.atlas.dim q)
     eq
 apply e.trans
 have ee :=
   pullback_comp (U := u) (V := c.left.corner.inner.domain) h (SmoothStructure.LocalDiffeo.comp j g)
     w
 let f := c.collarInterior_local
 let p := localDiffeo_negativeSide R.manifold.inner.domain.atlas
 have ei (x : u.X) := leftPath_eq c x
 apply ee.trans
 have en := pullback_comp (U := u) (V := R.manifold.inner.domain.prod openBand) p f w
 exact (pullback_congr (U := u) (V := X.manifold.inner.domain) (funext ei)
     (SmoothStructure.LocalDiffeo.comp h (SmoothStructure.LocalDiffeo.comp j g))
     (SmoothStructure.LocalDiffeo.comp p f) w).trans en.symm

set_option backward.isDefEq.respectTransparency false in
theorem pullback_right_neck (w : Field X.manifold.inner.domain) :
 AtlasOrientation.pullback c.right.corner.local_innerCollar
   (R.manifold.inner.domain.prod openUnitInterval).atlas.dim
    (AtlasOrientation.pullback c.right.roundedEquiv.preservesGerm.innerDiffeo.isLocalDiffeomorph
        c.right.corner.inner.domain.atlas.dim (onRight c w)) =
 AtlasOrientation.pullback (localDiffeo_positiveSide R.manifold.inner.domain.atlas)
   (R.manifold.inner.domain.prod openUnitInterval).atlas.dim (onSeamTube c w) := by
 let h := c.right.corner.local_innerCollar
 let j := c.right.roundedEquiv.preservesGerm.innerDiffeo.isLocalDiffeomorph
 let g := c.local_innerRight
 have eq :=
   pullback_comp (U := c.right.corner.inner.domain) (V := B.manifold.inner.domain)
     (L := X.manifold.inner.domain) j g w
 let u := R.manifold.inner.domain.prod openUnitInterval
 have e :=
   congrArg (fun q : Field c.right.corner.inner.domain => AtlasOrientation.pullback h u.atlas.dim q)
     eq
 apply e.trans
 have ee :=
   pullback_comp (U := u) (V := c.right.corner.inner.domain) h
     (SmoothStructure.LocalDiffeo.comp j g) w
 let f := c.collarInterior_local
 let p := localDiffeo_positiveSide R.manifold.inner.domain.atlas
 have ei (x : u.X) := rightPath_eq c x
 apply ee.trans
 have en := pullback_comp (U := u) (V := R.manifold.inner.domain.prod openBand) p f w
 exact (pullback_congr (U := u) (V := X.manifold.inner.domain) (funext ei)
     (SmoothStructure.LocalDiffeo.comp h (SmoothStructure.LocalDiffeo.comp j g))
     (SmoothStructure.LocalDiffeo.comp p f) w).trans en.symm

def leftFace (w : Field X.manifold.inner.domain) : Field R.manifold.inner.domain :=
 redFace c.left (onLeft c w)

def rightFace (w : Field X.manifold.inner.domain) : Field R.manifold.inner.domain :=
 redFace c.right (onRight c w)

theorem leftFace_eq (w : Field X.manifold.inner.domain) (x : R.manifold.inner.domain.X)
    (t : OpenUnit) :
 -(extend R.manifold.inner.domain.atlas.dim ((leftFace c w).field x)) = (onSeamTube c w).field
   (x, negBand t) := by
 rw [leftFace, restrict, face_eq c.left.corner _ x t]
 let m :=
   AtlasOrientation.preserves_pullback (localDiffeo_negativeSide R.manifold.inner.domain.atlas)
     (R.manifold.inner.domain.prod openUnitInterval).atlas.dim (onSeamTube c w) (x, t)
 erw [pullback_left_neck c w]
 unfold AtlasOrientation.PreservesAt at m; rw [tangentMap_negativeSide R.manifold.inner.domain (x, t)] at m
 exact ((reflectHeight_reverses _ _).symm).trans m

theorem rightFace_eq (w : Field X.manifold.inner.domain) (x : R.manifold.inner.domain.X)
    (t : OpenUnit) :
 extend R.manifold.inner.domain.atlas.dim ((rightFace c w).field x) = (onSeamTube c w).field
   (x, posBand t) := by
 rw [rightFace, restrict, face_eq c.right.corner _ x t]
 let m :=
   AtlasOrientation.preserves_pullback (localDiffeo_positiveSide R.manifold.inner.domain.atlas)
     (R.manifold.inner.domain.prod openUnitInterval).atlas.dim (onSeamTube c w) (x, t)
 erw [pullback_right_neck c w]
 unfold AtlasOrientation.PreservesAt at m; rw [tangentMap_positiveSide R.manifold.inner.domain (x, t)] at m
 exact (map_id _).symm.trans m

theorem opposite_properCut (w : Field X.manifold.inner.domain) :
    rightFace c w = (leftFace c w).neg := by
 apply AtlasOrientation.ext
 funext x
 apply (extend R.manifold.inner.domain.atlas.dim).injective
 let t : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
 change _ = extend _ (- _)
 rw [rightFace_eq c w x t, extend_neg, leftFace_eq c w x t]
 exact vertical_band _ _ x (posBand t) (negBand t)

end Orientation

end

end OAI.Geometry.Manifold.Cutting
