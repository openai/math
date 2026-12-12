import OAI.Geometry.Manifold.Cutting.OppositeOrientations

/-!
Orientations on the two sides of a closed cut extend to the glued manifold when they induce opposite
boundary orientations.
-/

/-! ## The codimension-two orientation law -/

namespace OAI.Geometry.Manifold.Cutting

noncomputable section

open Gluing TangentOrientation
open Filter Set Function TopologicalSpace _root_.Topology _root_.Manifold Module LinearMap
open scoped ContDiff
namespace Orientation
variable {n : ℕ}
section Calculus

local instance : ChartedSpace bandAtlas.H Band := bandAtlas.charts
local instance : ChartedSpace unitIntervalAtlas.H OpenUnit := unitIntervalAtlas.charts

end Calculus

variable {K : OpenManifold n} {A B X : Region (n+1)} {R L P : RegionOver K} [CompactSpace K.X]
  (c : ProperCut A B X R L P)
local instance : ChartedSpace bandAtlas.H Band := bandAtlas.charts
local instance : ChartedSpace unitIntervalAtlas.H OpenUnit := unitIntervalAtlas.charts

variable {m : ℕ} {Y : OpenManifold m}

theorem boundary_neg (C : RegionOver Y) (w : Field C.manifold.inner.domain) :
    boundary C w.neg = (boundary C w).neg := by
 apply AtlasOrientation.ext
 funext x
 let t : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
 apply (extend Y.atlas.dim).injective
 change _ = extend _ (- _)
 rw [boundary_eq C w.neg x t, extend_neg, boundary_eq C w x t]
 erw [AtlasOrientation.pullback_neg]
 rfl

end Orientation

end

end OAI.Geometry.Manifold.Cutting

/-! Conversely from a positive orientation on A, obtain a positive orientation on suitable
double or arbitrary `ClosedCut` X where B orientation is supplied with opposite boundary
orientations. -/

namespace OAI.Geometry.Manifold.Cutting

noncomputable section

open Gluing TangentOrientation TangentOrientation.AtlasOrientation
open Filter Set Function TopologicalSpace _root_.Topology _root_.Manifold Module LinearMap
open scoped ContDiff
namespace Orientation
variable {n : ℕ}
section Pasting
variable {U V Y : OpenManifold n} {f : U.X → Y.X}

private lemma transition_naturality (x z : U.X) (v : V.X) (g : U.X → V.X)
    (L : U.atlas.LocalDiffeoAt V.atlas g z) (p : z ∈ chartDomain U.atlas.I x)
    (q : g z ∈ chartDomain V.atlas.I v) (a : ModelOrientation U.atlas.E n) :
 map (((toChart p).symm.trans (derivativeEquiv L)).trans (toChart q)) n (map (toChart p) n a) =
   map (toChart q) n (map (derivativeEquiv L) n a) := by
 rw [← map_trans, ← map_trans, map_symm, Equiv.symm_apply_apply]

private lemma push_stable (x : U.X) (w : Field U) (v : OrientationField Y.atlas.I Y.X n)
    (h : U.atlas.LocalDiffeo Y.atlas f)
 (m : IsOpenEmbedding f)
 (p : ∀ x : U.X, map (derivativeEquiv (h x)) n (w.field x) = v (f x)) :
 ∀ᶠ z in 𝓝 (f x), ∀ k : z ∈ chartDomain Y.atlas.I (f x), map (toChart k) n (v z) = v (f x) := by
 rw [← m.map_nhds_eq]
 apply eventually_map.mpr
 have g := (h x).contMDiffAt.mfderiv_const (m := 0) (by decide)
 let E' := (h x).contMDiffAt.continuousAt
 let eq :=
   Eq.trans (derivativeInCharts_eq (mem_extChartAt_source (I := U.atlas.I) x)
       (mem_extChartAt_source (I := Y.atlas.I) (f x)) (h x))
     (congrArg ContinuousLinearEquiv.toContinuousLinearMap (equivInCharts_self (h x)).symm)
 filter_upwards [extChartAt_source_mem_nhds (I := U.atlas.I) x, w.eventually_eq_in_chart x,
       eventually_map_eq U.atlas.dim x (fun z => derivativeInCharts U.atlas.I Y.atlas.I f x z) (derivativeEquiv (h x)) eq g.continuousAt] with z j k H K
 rw [← p z, ← p x]
 have Q := H (equivInCharts j K (h z)) (derivativeInCharts_eq j K _).symm
 exact ((transition_naturality x z (f x) f (h z) j K _).symm.trans
     (Q (map (toChart j) n (w.field z))).symm).trans
   (congrArg (map (derivativeEquiv (h x)) n) (k j))

variable {ι : Type} (S : ι→ OpenManifold n) (u : (i : ι)→(S i).X→Y.X)
 (loc : ∀ i, (S i).atlas.LocalDiffeo Y.atlas (u i))
 (open_ : ∀ i, IsOpenEmbedding (u i))
 (cover : ∀ y, ∃ i x, u i x = y)
 (w : ∀ i, Field (S i))
 (compatible : ∀ i j x y, u i x = u j y →
    map (derivativeEquiv (loc i x)) n ((w i).field x) = map (derivativeEquiv (loc j y)) n ((w j).field y))
include cover
private def pushAt (y : Y.X) : ModelOrientation Y.atlas.E n :=
 map (derivativeEquiv (loc (cover y).choose (cover y).choose_spec.choose)) n
     ((w (cover y).choose).field (cover y).choose_spec.choose)

include compatible
private lemma patch_eq (i : ι) (x : (S i).X) :
    map (derivativeEquiv (loc i x)) n ((w i).field x) = pushAt S u loc cover w (u i x) :=
 compatible i _ x _ (cover (u i x)).choose_spec.choose_spec.symm

include open_
theorem exists_glued : ∃! F : Field Y, ∀ i, Preserves (w i) F (loc i) := by
 let G := AtlasOrientation.ofLocal Y.atlas.dim (pushAt S u loc cover w) (fun i => by
   obtain ⟨i, x, rfl⟩ := cover i
   use u i x, mem_extChartAt_source (I := Y.atlas.I) (u i x)
   filter_upwards [push_stable x (w i) _ (loc i) (open_ i)
       (patch_eq S u loc cover w compatible i)] with z k r
   exact (k r).trans (AtlasOrientation.map_toChart_self _).symm)
 refine ⟨G, fun i x => patch_eq S u loc cover w compatible i x, ?_⟩
 intro K hK
 apply AtlasOrientation.ext
 funext x
 obtain ⟨i, z, rfl⟩ := cover x
 exact (hK i z).symm.trans (show _ from patch_eq S u loc cover w compatible i z)

end Pasting

variable {K : OpenManifold n} {A B : RegionOver K} {X : OpenManifold (n+1)} (P : ClosedCut A B X)

lemma mem_chart_fst (x : K.X) (z : Band) ⦃y : (K.prod openBand).X⦄
    (h : y ∈ chartDomain (K.atlas.prod bandAtlas).I (x, z)) :
    y.1 ∈ chartDomain K.atlas.I x := by
  rw [chartDomain, extChartAt_source] at h ⊢; exact h.1

/-- Product collar orientation. -/
def tubeField (Wc : Field K) : Field (K.prod openBand) where
 field x := extend K.atlas.dim (Wc.field x.1)
 finrank_eq := by exact (K.prod openBand).atlas.dim
 locally_constant i x hx := by
   let j := mem_chart_fst i.1 i.2 hx
   filter_upwards [continuous_fst.continuousAt (x := x) |>.eventually
       (Wc.locally_constant i.1 x.1 j)] with p hp h
   let k := mem_chart_fst i.1 i.2 h
   erw [transition_band i.1 i.2 (p := p) k, transition_band i.1 i.2 (p := x) j,
       ← extend_natural K.atlas.dim, ← extend_natural K.atlas.dim,
     hp k]
   exact K.atlas.dim

variable (u : Field A.manifold.inner.domain) (v : Field B.manifold.inner.domain)
 (h : boundary B v = (boundary A u).neg)
include h
lemma along_negative :
    AtlasOrientation.pullback (localDiffeo_negativeSide K.atlas) (K.prod openUnitInterval).atlas.dim
      (tubeField (boundary B v)) =
 AtlasOrientation.pullback A.manifold.innerCollar_local (K.prod openUnitInterval).atlas.dim u := by
 apply AtlasOrientation.ext
 funext ⟨x, t⟩
 erw [← boundary_eq A u x t]
 apply (TangentOrientation.map (derivativeEquiv (localDiffeo_negativeSide K.atlas (x, t))) (n+1)).injective
 let m :=
   AtlasOrientation.preserves_pullback (localDiffeo_negativeSide K.atlas)
     (K.prod openUnitInterval).atlas.dim (tubeField (boundary B v)) (x, t)
 apply Eq.trans m
 symm
 erw [tangentMap_negativeSide K, reflectHeight_reverses, ← extend_neg K.atlas.dim]
 change _ = extend K.atlas.dim ((boundary B v).field x)
 rw [h]; rfl

omit h in
lemma along_positive :
    AtlasOrientation.pullback (localDiffeo_positiveSide K.atlas) (K.prod openUnitInterval).atlas.dim
      (tubeField (boundary B v)) =
 AtlasOrientation.pullback B.manifold.innerCollar_local (K.prod openUnitInterval).atlas.dim v := by
 apply AtlasOrientation.ext
 funext ⟨x, t⟩
 erw [← boundary_eq B v x t]
 let m :=
   AtlasOrientation.preserves_pullback (localDiffeo_positiveSide K.atlas)
     (K.prod openUnitInterval).atlas.dim (tubeField (boundary B v)) (x, t)
 apply (TangentOrientation.map (derivativeEquiv (localDiffeo_positiveSide K.atlas (x, t))) (n+1)).injective
 apply Eq.trans m
 symm
 rw [tangentMap_positiveSide K]
 exact map_id _

omit h in
private lemma ray_overlap {m : ℕ} {S U V X : OpenManifold m} (a : Field U) (b : Field V)
    {f : U.X → X.X} {g : V.X → X.X} {p : S.X → U.X} {q : S.X → V.X}
    (F : U.atlas.LocalDiffeo X.atlas f) (G : V.atlas.LocalDiffeo X.atlas g)
    (P : S.atlas.LocalDiffeo U.atlas p) (Q : S.atlas.LocalDiffeo V.atlas q)
    (H : f ∘ p = g ∘ q)
    (w : AtlasOrientation.pullback P S.atlas.dim a = AtlasOrientation.pullback Q S.atlas.dim b)
      (x : S.X) :
    map (derivativeEquiv (F (p x))) m (a.field (p x)) = map (derivativeEquiv (G (q x))) m
      (b.field (q x)) := by
  let j := SmoothStructure.LocalDiffeo.comp P F
  let k := SmoothStructure.LocalDiffeo.comp Q G
  have a₀ := AtlasOrientation.preserves_pullback P S.atlas.dim a x
  have b₀ := AtlasOrientation.preserves_pullback Q S.atlas.dim b x
  unfold PreservesAt at a₀ b₀
  have eq : (derivativeEquiv (j x)) = (derivativeEquiv (k x)) := DFunLike.ext _ _
    fun z => by
      let q : (f ∘ p) =ᶠ[𝓝 x] g ∘ q := Eventually.of_forall (congrFun H)
      exact DFunLike.congr_fun (q.mfderiv_eq (I := S.atlas.I) (I' := X.atlas.I)) z
  rw [← a₀, ← b₀, w, map_trans _ _ _, map_trans _ _ _]
  congr 1
  rw [← derivativeEquiv_comp (P x) _ (j x), ← derivativeEquiv_comp (Q x) _ (k x), eq]

set_option backward.isDefEq.respectTransparency false in
private lemma red_agree (x : A.manifold.inner.domain.X) (k : (K.prod openBand).X)
    (e : P.gluing.i (A.manifold.inner.f x) = P.gluing.tube k) :
 map (derivativeEquiv (P.smooth.red x)) (n+1) (u.field x) =
   map (derivativeEquiv (P.smooth.tube_local k)) (n+1) ((tubeField (boundary B v)).field k) := by
  rcases k with ⟨k, t⟩
  have hx : (k, t) ∈ range (@negativeSide K.X) := by
    rcases band_cases (k,t) with h| ⟨y,hu⟩ | hx
    · exact h
    · rw [← hu, ← right_square P y] at e
      exact False.elim ((CollaredManifold.seamAtlas A.manifold B.manifold P.gluing.pushout).separate
          x _ e)
    rw [show t = 0 from hx, P.gluing.tube_zero] at e
    exact (A.manifold.inner_not_boundary x ⟨k, P.gluing.pushout.closed_left.injective e.symm⟩).elim
  obtain ⟨y, f⟩ := hx
  rw [← f, ← left_square P y] at e
  obtain rfl : x = A.manifold.innerCollar y :=
    A.manifold.inner.open_emb.injective (P.gluing.pushout.closed_left.injective e)
  rw [← f]
  exact ray_overlap (S := K.prod openUnitInterval) (U := A.manifold.inner.domain)
    (V := K.prod openBand) (X := X)
    u (tubeField (boundary B v)) P.smooth.red P.smooth.tube_local A.manifold.innerCollar_local (localDiffeo_negativeSide K.atlas) (funext (left_square P))
    (along_negative u v h).symm y

set_option backward.isDefEq.respectTransparency false in
omit h in
private lemma blue_agree (x : B.manifold.inner.domain.X) (k : (K.prod openBand).X)
    (e : P.gluing.j (B.manifold.inner.f x) = P.gluing.tube k) :
 map (derivativeEquiv (P.smooth.blue x)) (n+1) (v.field x) =
   map (derivativeEquiv (P.smooth.tube_local k)) (n+1) ((tubeField (boundary B v)).field k) := by
 rcases k with ⟨k, t⟩
 have hx : (k, t) ∈ range (@positiveSide K.X) := by
    rcases band_cases (k,t) with ⟨y,hy⟩|h|hx
    · rw [← hy, ← left_square P y] at e
      exact False.elim ((CollaredManifold.seamAtlas A.manifold B.manifold P.gluing.pushout).separate
          _ _ e.symm)
    · exact h
    rw [show t = 0 from hx, P.gluing.tube_zero, show P.gluing.i (A.manifold.collar.boundary k) =
        _ from P.gluing.pushout.commutes k] at e
    exact (B.manifold.inner_not_boundary x ⟨k, P.gluing.pushout.closed_right.injective e.symm⟩).elim
 obtain ⟨y, f⟩ := hx
 rw [← f, ← right_square P y] at e
 obtain rfl : x = B.manifold.innerCollar y :=
   B.manifold.inner.open_emb.injective (P.gluing.pushout.closed_right.injective e)
 rw [← f]
 exact ray_overlap (S := K.prod openUnitInterval) (U := B.manifold.inner.domain)
   (V := K.prod openBand) (X := X)
   v (tubeField (boundary B v)) P.smooth.blue P.smooth.tube_local B.manifold.innerCollar_local (localDiffeo_positiveSide K.atlas) (funext (right_square P))
   (along_positive v).symm y

omit h in
def patchDomain : Option Bool → OpenManifold (n+1)
| none => K.prod openBand
| some true => A.manifold.inner.domain
| some false => B.manifold.inner.domain
omit h in
private def patchMap : (i : Option Bool) → (patchDomain (K := K) (A := A) (B := B) i).X → X.X
| none => P.gluing.tube
| some true => P.gluing.i ∘ A.manifold.inner.f
| some false => P.gluing.j ∘ B.manifold.inner.f
omit h in
private def patchField : (i : Option Bool) → Field (patchDomain (K := K) (A := A) (B := B) i)
| none => tubeField (boundary B v)
| some true => u
| some false => v
omit h in
private theorem open_emb (i : Option Bool) : IsOpenEmbedding (patchMap P i) := by
 rcases i with _|(_|_)
 all_goals first | exact P.gluing.isOpenEmbedding_tube | exact (CollaredManifold.leftPatch A.manifold B.manifold P.gluing.pushout).open_emb | exact (CollaredManifold.rightPatch A.manifold B.manifold P.gluing.pushout).open_emb

omit h in
private theorem local_emb (i : Option Bool) :
    (patchDomain i).atlas.LocalDiffeo X.atlas (patchMap P i) := by
 rcases i with _|(_|_)
 all_goals first | exact P.smooth.tube_local | exact P.smooth.red | exact P.smooth.blue

omit h in
private theorem patches_cover (x : X.X) : ∃i y, patchMap P i y = x := by
 rcases ((CollaredManifold.seamAtlas A.manifold B.manifold P.gluing.pushout).covers x) with ⟨x,h⟩|⟨x,h⟩|⟨x,h⟩
 · exact ⟨some true, x, h⟩
 · exact ⟨some false, x, h⟩
 exact ⟨none, x, h⟩

set_option backward.isDefEq.respectTransparency false in
private theorem compat (i j : Option Bool) (x) (y) (H : patchMap P i x = patchMap P j y) :
    map (derivativeEquiv (local_emb P i x)) _ ((patchField u v i).field x) =
    map (derivativeEquiv (local_emb P j y)) _ ((patchField u v j).field y) := by
 classical
 by_cases e : i = j
 · subst i
   rw [(open_emb P j).injective H]
 rcases i with _|(_|_)
 all_goals rcases j with _|(_|_)
 · contradiction
 · exact (blue_agree P v _ _ H.symm).symm
 · exact (red_agree P u v h _ _ H.symm).symm
 · exact blue_agree P v _ _ H
 · contradiction
 · exact False.elim ((CollaredManifold.seamAtlas A.manifold B.manifold P.gluing.pushout).separate _
       _ H.symm)
 · exact red_agree P u v h _ _ H
 · exact False.elim ((CollaredManifold.seamAtlas A.manifold B.manifold P.gluing.pushout).separate _
       _ H)
 · contradiction

set_option backward.isDefEq.respectTransparency false in

/-- Build ambient orientation on X from given ones on its pieces with opposite induced
boundaries. -/
theorem exists_closedCut_field : ∃ w : Field X, fromLeft P w = u ∧ fromRight P w = v := by
 obtain ⟨W, hK, -⟩ :=
   exists_glued (Y := X) (ι := Option Bool) patchDomain (patchMap P) (local_emb P) (open_emb P)
   (patches_cover P) (patchField u v) (compat P u v h)
 refine ⟨W, ?_ , ?_⟩
 · exact ((AtlasOrientation.preserves_iff_eq_pullback ..).mp (hK (some true))).symm
 exact ((AtlasOrientation.preserves_iff_eq_pullback ..).mp (hK (some false))).symm

end Orientation

end

end OAI.Geometry.Manifold.Cutting
