import OAI.Geometry.Manifold.Cutting.ProperCut
import OAI.Geometry.Manifold.TangentOrientation

/-!
Putting the outward normal first in an oriented basis defines the induced boundary orientation,
independently of the positive collar height.
-/

namespace OAI.Geometry.Manifold.Cutting

noncomputable section

open Gluing TangentOrientation
open Filter Set Function TopologicalSpace _root_.Topology _root_.Manifold Module LinearMap
open scoped ContDiff
namespace Orientation
section Point
variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
open scoped Classical

variable (b : Basis (Fin n) ℝ E) (c : Basis (Fin n) ℝ F)

def outwardBasis (b : Basis (Fin n) ℝ E) : Basis (Fin (n+1)) ℝ (E × ℝ) :=
 ((b.prod ((Basis.singleton (Fin 1) ℝ).unitsSMul (fun _ => -1))).reindex
   (((Equiv.sumComm _ _).trans finSumFinEquiv).trans (finCongr (Nat.add_comm 1 n))))

private abbrev reindex : Fin n ⊕ Fin 1 ≃ Fin (n+1) :=
 (((Equiv.sumComm _ _).trans finSumFinEquiv).trans (finCongr (Nat.add_comm 1 n)))

omit [FiniteDimensional ℝ E] in
theorem outwardBasis_zero : outwardBasis b 0 = (0, -1) := by
 unfold outwardBasis
 rw [Basis.reindex_apply]
 have h : (reindex (n := n)).symm 0 = Sum.inr 0 := by
   apply reindex.injective
   simp [reindex]; rfl
 rw [h]
 simp [Basis.unitsSMul_apply]

omit [FiniteDimensional ℝ E] in
theorem outwardBasis_succ (i : Fin n) : outwardBasis b i.succ = (b i, 0) := by
 unfold outwardBasis
 rw [Basis.reindex_apply]
 have h : (reindex (n := n)).symm i.succ = Sum.inl i := by
   apply reindex.injective
   simp only [Equiv.apply_symm_apply]
   ext
   simp [reindex, Fin.natAdd]; omega
 rw [h]
 simp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma outwardBasis_map (e : E ≃ₗ[ℝ] F) : outwardBasis (b.map e) = (outwardBasis b).map
    (LinearEquiv.prodCongr e (LinearEquiv.refl ℝ ℝ)) := by
  apply DFunLike.ext
  intro i
  cases i using Fin.cases with
  | zero => simp [outwardBasis_zero]
  | succ i => simp [outwardBasis_succ]

variable {D : Basis (Fin n) ℝ E}

lemma outwardBasis_congr (c : Basis (Fin n) ℝ E) :
    (outwardBasis c).orientation = (outwardBasis b).orientation ↔
      c.orientation = b.orientation := by
  let f := b.equiv c (Equiv.refl _)
  have h : c = b.map f := DFunLike.ext _ _ fun i => by simp [f]
  calc
  _ ↔ ((outwardBasis b).map (LinearEquiv.prodCongr f (LinearEquiv.refl ℝ ℝ))).orientation = (outwardBasis b).orientation := by rw [← outwardBasis_map, ← h]
  _ ↔ 0 < f.toLinearMap.det := by
    rw [Basis.orientation_comp_linearEquiv_eq_iff_det_pos]
    change 0 < (f.toLinearMap.prodMap (LinearMap.id (R := ℝ) (M := ℝ))).det ↔ _
    rw [LinearMap.det_prodMap]
    simp
  _ ↔ c.orientation = b.orientation := by rw [h]; exact ((b.orientation_comp_linearEquiv_eq_iff_det_pos f)).symm

/-- For n=0 there is no basis representing negative. Work uniformly by rays. -/
def extendByBasis (a : ModelOrientation E n) : ModelOrientation (E × ℝ) (n+1) :=
  if a = b.orientation then (outwardBasis b).orientation else -(outwardBasis b).orientation

lemma extendByBasis_apply (c : Basis (Fin n) ℝ E) :
    extendByBasis b c.orientation = (outwardBasis c).orientation := by
  by_cases h : c.orientation = b.orientation
  · simp [extendByBasis, h, (outwardBasis_congr b c).mpr h]
  symm
  simp only [extendByBasis, ite_eq_right h]
  exact ((outwardBasis b).orientation_ne_iff_eq_neg _).mp ((mt (outwardBasis_congr b c).mp) h)

omit [FiniteDimensional ℝ E] in
lemma extendByBasis_neg (a : ModelOrientation E n) : extendByBasis b (-a) = -extendByBasis b a := by
  rcases b.orientation_eq_or_eq_neg a with h | h <;> subst a
  · simp [extendByBasis, (Ne.symm (Module.Ray.ne_neg_self b.orientation))]
  · rw [show - -b.orientation = b.orientation from _root_.neg_neg (b.orientation :
          ModelOrientation E n)]
    simp only [extendByBasis, ↓reduceIte, ite_eq_right
        (Ne.symm (Module.Ray.ne_neg_self b.orientation))]
    exact (_root_.neg_neg (((outwardBasis b).orientation) : ModelOrientation (E×ℝ) (n+1))).symm

lemma extendByBasis_independent (c : Basis (Fin n) ℝ E) (a : ModelOrientation E n) :
    extendByBasis b a = extendByBasis c a := by
  rcases c.orientation_eq_or_eq_neg a with h|h
  · rw [h, extendByBasis_apply, extendByBasis_apply]
  rw [h, extendByBasis_neg, extendByBasis_neg, extendByBasis_apply, extendByBasis_apply]

lemma extendByBasis_bijective : Bijective (extendByBasis b) := by
  constructor
  · intro x y
    rcases b.orientation_eq_or_eq_neg x with h|h <;>
      rcases b.orientation_eq_or_eq_neg y with g|g <;> simp [h,g,extendByBasis_apply,extendByBasis_neg,Ne.symm (Module.Ray.ne_neg_self (outwardBasis b).orientation), Module.Ray.ne_neg_self]
  intro x
  rcases (outwardBasis b).orientation_eq_or_eq_neg x with h|h
  · exact ⟨b.orientation, h.symm ▸ extendByBasis_apply b b⟩
  refine ⟨-b.orientation, ?_⟩; rw [h, extendByBasis_neg, extendByBasis_apply]

/-- Insert outward normal, works also for zero boundary dimension. -/
def extend (h : finrank ℝ E = n) : ModelOrientation E n ≃ ModelOrientation (E × ℝ) (n+1) :=
 Equiv.ofBijective _ (extendByBasis_bijective ((Module.finBasis ℝ E).reindex (finCongr h)))

lemma extend_apply (h : finrank ℝ E = n) (a : ModelOrientation E n) :
    extend h a = extendByBasis b a :=
 extendByBasis_independent _ b a

@[simp] lemma extend_at_basis (h : finrank ℝ E = n) :
    extend h b.orientation = (outwardBasis b).orientation := by
  rw [extend_apply b, extendByBasis_apply]

@[simp] lemma extend_neg (h : finrank ℝ E = n) (a : ModelOrientation E n) :
    extend h (-a) = -extend h a :=
  extendByBasis_neg _ _

lemma extend_natural (h : finrank ℝ E = n) (L : E ≃L[ℝ] F) (h' : finrank ℝ F = n)
    (a : ModelOrientation E n) :
 extend h' (map L n a) = map (L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (n+1) (extend h a) := by
  let b := (Module.finBasis ℝ E).reindex (finCongr h)
  have hp : extend h' (map L n b.orientation) =
    map (L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (n+1) (extend h b.orientation) := by
   change extend h' (Orientation.map (Fin n) L.toLinearEquiv b.orientation) = _
   rw [← Basis.orientation_map, extend_at_basis, extend_at_basis, outwardBasis_map,
       Basis.orientation_map]
   rfl
  rcases b.orientation_eq_or_eq_neg a with t|t <;> subst a
  · exact hp
  rw [extend_neg, TangentOrientation.map_neg, TangentOrientation.map_neg, extend_neg, hp]

end Point

section Heights
variable {n : ℕ}

abbrev Field (S : OpenManifold n) := AtlasOrientation S.atlas.I S.X n
local instance : ChartedSpace ℝ OpenUnit := unitIntervalAtlas.charts

lemma pos_mem (s t : OpenUnit) : t ∈ chartDomain unitIntervalAtlas.I s := by
 rw [chartDomain, extChartAt_source]
 change t ∈ (chartAt ℝ s).source
 convert (And.intro True.intro True.intro)
 rfl

lemma pos_invariant (s t : OpenUnit) : toChart (pos_mem s t) = ContinuousLinearEquiv.refl ℝ ℝ := by
 ext x
 have g : toChart (pos_mem s t) = toChart (pos_mem t t) := by
   apply DFunLike.ext
   intro x
   have h :
       ((toChart (pos_mem s t)).toContinuousLinearMap) =
         (toChart (pos_mem t t)).toContinuousLinearMap := by
     rw [toChart_eq_mfderiv, toChart_eq_mfderiv]
     rfl
   exact DFunLike.congr_fun h x
 rw [g]
 change transition (mem_extChartAt_source _) _ _ = _
 rw [transition_self]
 rfl

lemma mem_chart_prod {S : OpenManifold n} (s : S.X) (y : OpenUnit) ⦃p : S.X × OpenUnit⦄
    (hp : p.1 ∈ chartDomain S.atlas.I s) :
    p ∈ chartDomain (S.atlas.prod unitIntervalAtlas).I (s, y) := by
  rw [chartDomain, extChartAt_source] at *
  exact ⟨hp, by trivial⟩

lemma transition_prod {S : OpenManifold n} (s : S.X) (y : OpenUnit) ⦃p : S.X × OpenUnit⦄
    (hp : p.1 ∈ chartDomain S.atlas.I s) :
 toChart (mem_chart_prod s y hp) = (toChart hp).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) := by
   rw [← pos_invariant y p.2]
   apply DFunLike.ext
   intro v
   suffices (toChart (mem_chart_prod s y hp)).toContinuousLinearMap =
       (toChart hp).toContinuousLinearMap.prodMap (toChart (pos_mem y p.2)).toContinuousLinearMap from DFunLike.congr_fun this v
   rw [toChart_eq_mfderiv, toChart_eq_mfderiv, toChart_eq_mfderiv]
   have this :=
     mfderiv_prodMap (I := S.atlas.I) (I' := unitIntervalAtlas.I) (J := S.atlas.I)
       (J' := unitIntervalAtlas.I) (p := p)
     ((mdifferentiable_chart s).mdifferentiableAt (show p.1 ∈ (chartAt S.atlas.H s).source by rwa [chartDomain, extChartAt_source] at hp))
     ((mdifferentiable_chart y).mdifferentiableAt (show p.2 ∈ (chartAt unitIntervalAtlas.H y).source from by trivial))
   rw [chartedSpaceSelf_prod] at this
   exact this

lemma transition_vertical {S : OpenManifold n} (x : S.X) (y z : OpenUnit) :
    toChart (mem_chart_prod x y (mem_extChartAt_source (I := S.atlas.I) x) (p := (x, z))) =
 ContinuousLinearEquiv.refl ℝ (S.atlas.E × ℝ) := by
 rw [transition_prod x y (mem_extChartAt_source (I := S.atlas.I) x) (p := (x, z))]; conv => lhs; rw [toChart, transition_self]
 rfl

private lemma extend_symm_natural {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
 (h : finrank ℝ E = n) (L : E ≃L[ℝ] E) (a : ModelOrientation (E×ℝ) (n+1)) :
 extend h (map L n ((extend h).symm a)) =
  map (L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (n+1) a := by
 rw [extend_natural h L h, Equiv.apply_symm_apply]

private lemma extend_chartTransition (S : OpenManifold n) (i y : S.X) (t : OpenUnit)
    (j : y ∈ chartDomain S.atlas.I i)
 (a : Field (S.prod openUnitInterval)) :
 extend S.atlas.dim (map (toChart j) n ((extend S.atlas.dim).symm (a.field (y, t)))) =
 map (toChart (mem_chart_prod i t j (p := (y, t)))) (n+1) (a.field (y, t)) :=
 (extend_symm_natural S.atlas.dim (toChart j) (a.field (y, t))).trans (by rw [transition_prod i t (p := (y, t)) j]; rfl)

def atHeight (S : OpenManifold n) (w : Field (S.prod openUnitInterval)) (t : OpenUnit) :
    Field S where
 finrank_eq := S.atlas.dim
 field x := (extend S.atlas.dim).symm (w.field (x, t))
 locally_constant i x hx := by
   let k : ContinuousAt (fun y : S.X => (y, t)) x :=
     (continuous_id.prodMk continuous_const).continuousAt
   let m := k.tendsto
   have q := w.locally_constant (i, t) (x, t) (mem_chart_prod i t hx)
   filter_upwards [m.eventually q] with y hy j
   apply (extend S.atlas.dim).injective
   exact ((extend_chartTransition S i y t j w).trans
       (hy (mem_chart_prod i t j (p := (y, t))))).trans ((extend_chartTransition S i x t hx w).symm)

local instance : PreconnectedSpace OpenUnit := (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo)

theorem vertical (S : OpenManifold n) (w : Field (S.prod openUnitInterval)) (x : S.X)
    (y z : OpenUnit) :
    w.field (x, y) = w.field (x, z) := by
  have h : IsLocallyConstant (fun r : OpenUnit => w.field (x, r)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr; intro t
    let k : ContinuousAt (fun r : OpenUnit => (x, r)) t :=
      (continuous_const.prodMk continuous_id).continuousAt
    have j := k.tendsto.eventually (w.eventually_eq_in_chart (x, t))
    filter_upwards [j] with r hr
    have ep := hr (mem_chart_prod x t (mem_extChartAt_source (I := S.atlas.I) x) (p := (x, r)))
    erw [transition_vertical x t r] at ep
    exact (map_id _).symm.trans ep
  exact h.apply_eq_of_preconnectedSpace y z

lemma atHeight_const (S : OpenManifold n) (w : Field (S.prod openUnitInterval)) (y z : OpenUnit) :
 atHeight S w y = atHeight S w z := by
 apply AtlasOrientation.ext
 funext x
 exact congrArg (extend S.atlas.dim).symm (vertical S w x y z)

end Heights

variable {n : ℕ} {K : OpenManifold n}

private def middle : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩

set_option backward.isDefEq.respectTransparency false in
def boundary (A : RegionOver K) (w : Field A.manifold.inner.domain) : Field K :=
 atHeight K (AtlasOrientation.pullback A.manifold.innerCollar_local
     (K.atlas.prod unitIntervalAtlas).dim w) middle

set_option backward.isDefEq.respectTransparency false in
theorem boundary_eq (A : RegionOver K) (w : Field A.manifold.inner.domain) (x : K.X)
    (y : OpenUnit) :
    extend K.atlas.dim ((boundary A w).field x) =
      ((AtlasOrientation.pullback A.manifold.innerCollar_local (K.atlas.prod unitIntervalAtlas).dim
            w : Field (K.prod openUnitInterval)).field (x, y)) := by
  rw [boundary, atHeight_const K _ middle y]
  exact Equiv.apply_symm_apply ..

set_option backward.isDefEq.respectTransparency false in

theorem boundary_iff (A : RegionOver K) (w : Field A.manifold.inner.domain) (x : K.X) (y : OpenUnit)
    (a : ModelOrientation K.atlas.E n) :
 a = (boundary A w).field x ↔
 map (AtlasOrientation.derivativeEquiv (A.manifold.innerCollar_local (x, y))) (n+1)
   (extend K.atlas.dim a) = w.field (A.manifold.innerCollar (x, y)) := by
 rw [← AtlasOrientation.preserves_pullback A.manifold.innerCollar_local
     (K.atlas.prod unitIntervalAtlas).dim w (x, y)]
 constructor
 · rintro rfl; rw [boundary_eq]
 intro h
 apply (extend K.atlas.dim).injective
 rw [boundary_eq]
 exact (TangentOrientation.map _ _).injective h

end Orientation

end

end OAI.Geometry.Manifold.Cutting
