import OAI.Analysis.PositiveDeterminant.RankOne
import OAI.Geometry.Manifold.IsotopyExtension
import OAI.Geometry.Manifold.SupportedIsotopy
import OAI.Geometry.Skein.ConnectedComplement
import OAI.Geometry.Skein.SeparatingCut.AmbientIsotopy

/-!
A chart germ with positive Jacobian determinant can be straightened by a compactly supported ambient
isotopy.
-/

/-! Step ambient isotopies realizing charts. -/

namespace OAI.Geometry.Skein.BallIsotopy

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped ContDiff _root_.Topology
noncomputable section

open Manifold.IsotopyExtension Manifold.SupportedIsotopy SeparatingCut
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [FiniteDimensional ℝ E]
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [SigmaCompactSpace X] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Moves f to g on spacetime support arbitrarily tight around their tracks. -/
def IsotopicNear (U : Set X) (K : Set E) (f g : E→X) := ∃ L : Set X, IsCompact L ∧ L ⊆ U ∧
    ∃ M : Family E L, ∀ x ∈ K, (M.step 1 ∘ f) =ᶠ[𝓝 x] g

namespace IsotopicNear
variable {U : Set X} {K : Set E} {f g h : E→X}

omit [FiniteDimensional ℝ E] [SigmaCompactSpace X] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] in
@[refl] lemma refl (U : Set X) (K : Set E) (f : E→X) : IsotopicNear U K f f :=
 ⟨∅, isCompact_empty, empty_subset _, ⟨fun _ => Diffeomorph.refl _ _ _, rfl,
    fun _ _ _ => rfl, contMDiff_snd, contMDiff_snd⟩, fun _ _ => Eventually.of_forall fun _ => rfl⟩

omit [FiniteDimensional ℝ E] [SigmaCompactSpace X] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] in
@[symm] lemma symm (p : IsotopicNear U K f g) : IsotopicNear U K g f := by
 obtain ⟨L, a, b, M, m⟩ := p
 refine ⟨L,a,b,⟨fun t=>(M.step t).symm,by rw [M.starts];rfl, fun t x i=> symm_away _
     (fun y i => M.off t i) x i, M.smooth_inv, M.smooth⟩, fun x i => ?_⟩
 filter_upwards [m x i] with y h
 change (M.step 1).symm (g y) = _; rw [←h]; exact (M.step 1).symm_apply_apply _

omit [FiniteDimensional ℝ E] [SigmaCompactSpace X] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] in
@[trans] lemma trans (p : IsotopicNear U K f g) (q : IsotopicNear U K g h) :
    IsotopicNear U K f h := by
 obtain ⟨L, a, b, M, c⟩ := p; obtain ⟨R, u, v, N, h₁⟩ := q
 refine ⟨L∪R, a.union u, union_subset b v,
   ⟨fun t=>(M.step t).trans (N.step t),by rw [M.starts,N.starts];rfl,?_,
     N.smooth.comp (contMDiff_fst.prodMk M.smooth), M.smooth_inv.comp (contMDiff_fst.prodMk N.smooth_inv)⟩,
    ?_⟩
 · intro t x i; change (N.step t) (M.step t x) = _
   rw [M.off t (fun y => i (Or.inl y)), N.off t (fun y => i (Or.inr y))]
 intro x i; filter_upwards [c x i, h₁ x i] with y j l using
   (congrArg (N.step 1) j).trans l

omit [FiniteDimensional ℝ E] [SigmaCompactSpace X] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma mono (p : IsotopicNear U K f g) {L : Set E} {V : Set X} (a : U ⊆ V) (b : L ⊆ K) :
    IsotopicNear V L f g := by
 obtain ⟨x, h, l, y, z⟩ := p; exact ⟨x, h, l.trans a, y, fun x i => z x (b i)⟩

end IsotopicNear

variable {K : Set E} {U : Set X} {f : ℝ → E → X} {t : ℝ}

lemma eventually_isotopicNear (k : IsCompact K) (A : Manifold.SmoothPartialEquiv E E E X)
    (w : (f t) = A)
    (d : K ⊆ A.source)
    (u : ∀ x ∈ K, f t x ∈ interior U)
    (h : ∀x ∈ K, ∀ᶠ p : ℝ×E in 𝓝 (t, x), ContMDiffAt (ProductModel ℝ E) 𝓘(ℝ, E) ∞ (uncurry f) p) :
    ∀ᶠ s in 𝓝 t, IsotopicNear U K (f t) (f s) := by
  let T := A '' K
  have m : T⊆ interior U := by unfold T; rw [← w]; exact image_subset_iff.mpr u
  let g : ℝ×X→X := fun p => f p.1 (A.symm p.2)
  have j y (i:y∈T) : y∈A.target := by obtain ⟨x,k,rfl⟩:=i; exact A.mem_target (d k)
  have q x (b : x ∈ T) : g ∘ (fun y => (t, y)) =ᶠ[𝓝 x] id := by
    filter_upwards [A.open_target.mem_nhds (j x b)] with y p
    change f t _ = y; rw [w, A.apply_symm_apply p]
  have b y (i : y ∈ T) : ∀ᶠ p : ℝ×X in 𝓝 (t, y), ContMDiffAt (ProductModel ℝ E) 𝓘(ℝ, E) ∞ g p := by
    obtain ⟨x, k, rfl⟩ := i
    let T : Tendsto (fun p : ℝ×X => (p.1, A.symm p.2)) (𝓝 (t, A x)) (𝓝 (t, x)) := by
      have v : ContinuousAt (fun p : ℝ×X => (p.1, A.symm p.2)) (t, A x) :=
        continuousAt_fst.prodMk ((A.symm.continuousAt (A.mem_target (d k))).comp (f := Prod.snd) continuousAt_snd)
      simpa only [ContinuousAt, A.symm_apply_apply (d k)] using v
    filter_upwards [T.eventually (h _ k), continuousAt_snd.eventually
        (A.open_target.mem_nhds (A.mem_target (d k)))] with z i n
    exact i.comp₂ (f := Prod.fst) (g := fun z : ℝ×X => A.symm z.2) contMDiffAt_fst
      ((A.symm.contMDiffAt n).comp z contMDiffAt_snd)

  obtain ⟨e, a⟩ :=
    exists_germExtension (E := E) (k.image_of_continuousOn (A.continuousOn.mono d)) g q b m univ_mem
  have l : ∀ᶠ s in 𝓝 t, ∀x ∈ T, (fun p : ℝ×X => e p.1 p.2) =ᶠ[𝓝 (s, x)] g := tube_compact
    (k.image_of_continuousOn (A.continuousOn.mono d)) (p := fun z =>
    (fun p : ℝ×X => e p.1 p.2) =ᶠ[𝓝 z] g) (x := t) (fun _ i => (a.eventually_eq _ i).eventually_nhds)
  filter_upwards [l] with s v
  obtain ⟨L, k, m, z⟩ := a.compact_support
  refine ⟨L, k, m,
    ⟨fun r=>e (smoothInterpolate t s r),by rw [smoothInterpolate_zero]; exact a.start,fun t x m=> z x m _,
    a.smooth.comp (((smoothInterpolate_smooth t s).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    a.smooth_inv.comp (((smoothInterpolate_smooth t s).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) ⟩, ?_⟩
  intro x p
  rw [w]; filter_upwards [A.open_source.mem_nhds (d p),
    (continuousAt_const.prodMk (A.continuousAt (d p))).eventually (v _ (mem_image_of_mem _ p))] with y i v
  change e (smoothInterpolate t s 1) (A y) = _
  rw [smoothInterpolate_one]; exact v.trans (show g (s, A y) = f s y from congrArg (f s) (A.symm_apply_apply i))

lemma isotopicNear_of_preconnected (k : IsCompact K) (a b : ℝ) {I : Set ℝ} (i : a ∈ I) (j : b ∈ I)
    (c : IsPreconnected I)
    (l : ∀ t ∈ I, ∃c : Manifold.SmoothPartialEquiv E E E X, (f t) = c ∧ K ⊆ c.source)
    (f_sm : ∀ t ∈ I, ∀x ∈ K, ∀ᶠ p : ℝ×E in 𝓝 (t, x), ContMDiffAt (ProductModel ℝ E) 𝓘(ℝ, E) ∞
        (uncurry f) p)
    (h : ∀ t ∈ I, MapsTo (f t) K (interior U)) : IsotopicNear U K (f a) (f b) := by
  let V := {x:ℝ|IsotopicNear U K (f a) (f x)}
  have n : I ⊆ interior V ∪ interior Vᶜ := by
    intro x i
    obtain ⟨A, w, r⟩ := l x i
    have d := eventually_isotopicNear k A w r (fun y => @h x i y) (f_sm x i)
    by_cases j : x ∈ V
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (d.mono fun y h =>
       IsotopicNear.trans j h))
    exact Or.inr (mem_interior_iff_mem_nhds.mpr (d.mono fun y h k =>
       j (IsotopicNear.trans k h.symm)))
  have m : a ∈ V := IsotopicNear.refl ..
  change b ∈ V
  refine interior_subset ((c.subset_left_of_subset_union ?_ ?_ ?_ n ?_) j)
  · exact isOpen_interior
  · exact isOpen_interior
  · exact disjoint_compl_right.mono interior_subset interior_subset
  exact ⟨a, i, (n i).resolve_right fun p => interior_subset p m⟩

end

end OAI.Geometry.Skein.BallIsotopy

/-! Build translation, linear, nonlinear (normalized) series of local lifts supported in U. -/

namespace OAI.Geometry.Skein.BallIsotopy

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped ContDiff _root_.Topology
noncomputable section

open Manifold.IsotopyExtension SeparatingCut
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [FiniteDimensional ℝ E]

open Metric

lemma isotopicNear_of_smooth_family {W : ℝ → E → E} {U K : Set E} (k : IsCompact K)
    {a b : ℝ} {I : Set ℝ} (i : a ∈ I) (j : b ∈ I) (p : IsPreconnected I)
    (s : ∀t ∈ I, InjOn (W t) K) (h : ∀t ∈ I, MapsTo (W t) K (interior U))
    (v : ∀ t ∈ I, ∀ x ∈ K, (fderiv ℝ (W t) x).IsInvertible)
    (r : ∀ t ∈ I, ∀ x ∈ K, ∀ᶠ p in 𝓝 (t, x), ContDiffAt ℝ ∞ (uncurry W) p) :
    IsotopicNear U K (W a) (W b) := by
  refine isotopicNear_of_preconnected k a b i j p (fun t y => ?_) (fun t y x j => ?_) h
  · let := FiniteDimensional.complete ℝ E
    have l (x) (e : x ∈ K) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (W t) x := by
      refine Manifold.isLocalDiffeomorphAt_of_invertible_fderiv ?_ (v t y x e)
      let J := r t y x e
      let P : Tendsto (fun z : E => (t, z)) (𝓝 x) (𝓝 (t, x)) :=
        continuousAt_const.prodMk continuousAt_id
      exact (P.eventually J).mono fun z i => i.comp z (contDiffAt_const.prodMk contDiffAt_id)
    obtain ⟨c, a, j, n⟩ :=
      Manifold.EmbeddingChart.chart_near (F := E) (E := E) (id : E→E) k (s t y) l
        (subset_univ _) isOpen_univ
    exact ⟨c, n.symm, a⟩
  unfold ProductModel; rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (r t y x j).mono fun z i => i.contMDiffAt

abbrev affineMap (x : E) (T : E→ₗ[ℝ] E) (y : E) := x + T y

open OAI.Analysis.PositiveDeterminant
variable {x : E} {U : Set E}

lemma isotopicNear_of_det_pos (q : x ∈ interior U) (T : E→ₗ[ℝ] E) (i : 0 < T.det) :
    IsotopicNear U {(0 : E)} (affineMap x LinearMap.id) (affineMap x T) := by
  refine induction_of_pos (P := fun T => IsotopicNear U {(0 : E)} (affineMap x LinearMap.id)
      (affineMap x T)) ?_ ?_ T i
  · exact IsotopicNear.refl ..
  intro L l F v p k
  refine k.trans (IsotopicNear.symm ?_)
  let H : ℝ→ E→ E := fun t => affineMap x (rankOneUpdate F (t • v) ∘ₗ L)
  have z (t : ℝ) (y : E) : H t y = x+(L y)+t•(F (L y) • v) := by
    dsimp [H, affineMap, rankOneUpdate]; rw [smul_comm, add_assoc]; rfl
  rw [← show H 0 = affineMap x L from funext (fun y => by simp [z, affineMap]), ← show H 1 =
      affineMap x (rankOneUpdate F v∘ₗ L) by simp [H]]
  refine isotopicNear_of_smooth_family isCompact_singleton (left_mem_Icc.mpr (zero_le_one' ℝ))
    (right_mem_Icc.mpr (zero_le_one' ℝ)) isPreconnected_Icc ?_ ?_ ?_ ?_
  · exact fun _ _ _ i _ j _ => (Set.mem_singleton_iff.mp i).trans (Set.mem_singleton_iff.mp j).symm
  · rintro t y u rfl
    simpa only [H, affineMap, map_zero, add_zero]
  · intro t i y _
    let L' := rankOneUpdate F (t • v) ∘ₗ L
    change (fderiv ℝ (fun y => x+L' y) y).IsInvertible
    let f : E→L[ℝ]E := L'.toContinuousLinearMap
    have d : 0 < L'.det := by
      unfold L'; rw [LinearMap.det_comp, det_rankOneUpdate F]
      apply mul_pos _ l
      rw [map_smul,smul_eq_mul]; rcases le_or_gt 0 (F v) with h|h
      · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg i.1 h)
      linarith [mul_le_mul_of_nonpos_right i.2 h.le]
    let e := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr d.ne')).toContinuousLinearEquiv
    have hh : HasFDerivAt (fun q => x + L' q) (e : E→L[ℝ]E) y := by
      convert (f.hasFDerivAt (x := y)).const_add x using 1
      all_goals first | rfl | (ext; simp [e,f])
    exact hh.fderiv ▸ ContinuousLinearMap.isInvertible_equiv
  intro t i y j
  apply Eventually.of_forall
  intro p
  rw [show uncurry H = fun u : ℝ×E => x+ L u.2 + u.1 • ((F (L u.2)) • v) from funext fun _ => z ..]
  exact ((contDiffAt_const.add (L.toContinuousLinearMap.contDiff.contDiffAt.comp p
          contDiffAt_snd)).add
      (contDiffAt_fst.smul (((F∘ₗ L).toContinuousLinearMap.contDiff.contDiffAt.comp p contDiffAt_snd).smul contDiffAt_const)))

end

end OAI.Geometry.Skein.BallIsotopy

namespace OAI.Geometry.Skein.BallIsotopy

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold Metric
open scoped ContDiff _root_.Topology
noncomputable section

open Manifold.IsotopyExtension SeparatingCut
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [FiniteDimensional ℝ E]
variable {U : Set E} {C D : Manifold.SmoothChart E E}

omit [FiniteDimensional ℝ E] in
private lemma deriv_eq {x : E} (_i : x ∈ C.source) : fderiv ℝ C x = C.tangent x := by
    rw [tangent, mfderiv_eq_fderiv]

lemma isotopicNear_translation (i : (0 : E) ∈ C.source) (u : C 0 ∈ interior U)
    (a : 0 < (C.tangent (0 : E)).det) :
    IsotopicNear U {(0 : E)} (affineMap (C 0) LinearMap.id) C := by
  let x := C 0
  let T : E ≃L[ℝ] E := C.tangentIso i
  let t := T.toContinuousLinearMap.toLinearMap
  have w : IsotopicNear U {(0 : E)} (affineMap x t) C := by
    let G := affineMap x t
    let f (r : ℝ) (v : E) := G v + r • (C v-G v)
    rw [← show f 0=affineMap x t from funext fun v=>by simp [G,f],
        ← show f 1=C from funext fun v=>by dsimp [f];rw [one_smul]; abel]
    refine isotopicNear_of_smooth_family isCompact_singleton (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) isPreconnected_Icc ?_ ?_ ?_ ?_
    · exact fun _ _ _ i _ j _ => (mem_singleton_iff.mp i).trans (mem_singleton_iff.mp j).symm
    · rintro r _ v rfl; simpa only [f, G, affineMap, x, map_zero, add_zero, sub_self, smul_zero] using u
    · rintro r _ v (hv : v = (0 : E)); subst v
      have hh : HasFDerivAt G T.toContinuousLinearMap (0 : E) :=
        T.toContinuousLinearMap.hasFDerivAt.const_add _
      have bb : HasFDerivAt C T.toContinuousLinearMap (0 : E) :=
        (show fderiv ℝ C 0 = T.toContinuousLinearMap from deriv_eq i) ▸ ((C.contMDiffAt i).contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have q : HasFDerivAt (f r) T.toContinuousLinearMap (0 : E) := by
        convert hh.add ((bb.sub hh).const_smul r) using 1
        all_goals first | rfl | simp
      exact q.fderiv ▸ ContinuousLinearMap.isInvertible_equiv
    rintro r _ v (hv : v = (0 : E)); subst v
    filter_upwards [continuousAt_snd.eventually (C.open_source.mem_nhds i)] with w i
    have z : ContDiffAt ℝ ∞ (fun w : ℝ×E => G w.2) w := by
      exact contDiffAt_const.add (T.toContinuousLinearMap.contDiff.contDiffAt.comp w contDiffAt_snd)
    exact z.add (contDiffAt_fst.smul (((C.contMDiffAt i).contDiffAt.comp w contDiffAt_snd).sub z))
  exact (isotopicNear_of_det_pos u t a).trans w

/-- Balls at arbitrary two points of a convex open. -/
lemma isotopicNear_of_convex (k : Convex ℝ U) (p : IsOpen U) {x y : E} (a : x ∈ U) (b : y ∈ U) :
    IsotopicNear U {(0 : E)} (affineMap x LinearMap.id) (affineMap y LinearMap.id) := by
  let H (t : ℝ) (z : E) := x+t • (y-x)+z
  have u := p.interior_eq
  rw [← show H 0 = affineMap x LinearMap.id from funext fun _=>by simp [H,affineMap], ← show H 1=affineMap y LinearMap.id by
    funext; simp only [H, affineMap, LinearMap.id_coe, id_eq, one_smul]; abel]
  refine isotopicNear_of_smooth_family isCompact_singleton (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) isPreconnected_Icc ?_ ?_ ?_ ?_
  · exact fun _ _ _ i _ j _ => (mem_singleton_iff.mp i).trans (mem_singleton_iff.mp j).symm
  · rintro t i z (rfl : z = 0)
    simp only [H, add_zero, u]
    refine k.segment_subset a b (show x + t•(y-x) ∈ segment ℝ x y from ?_)
    rw [segment_eq_image' ..]; exact ⟨_, i, rfl⟩
  · intro t _ z _
    refine ⟨ContinuousLinearEquiv.refl ℝ E, ((hasFDerivAt_id (𝕜 := ℝ) z).const_add _).fderiv.symm⟩
  intro t _ x _; exact Eventually.of_forall fun _=>by exact (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)).add contDiffAt_snd

end

end OAI.Geometry.Skein.BallIsotopy

namespace OAI.Geometry.Skein.BallIsotopy

open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph _root_.Manifold Metric
open scoped ContDiff _root_.Manifold Function
noncomputable section

open Manifold.IsotopyExtension SeparatingCut Manifold.SupportedIsotopy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [FiniteDimensional ℝ E]
variable {U : Set E} {C D : Manifold.SmoothChart E E}

lemma translations_isotopicNear (o : IsOpen U) (u : IsPreconnected U) {x y : E} (a : x ∈ U)
    (b : y ∈ U) :
    IsotopicNear U {(0 : E)} (affineMap x LinearMap.id) (affineMap y LinearMap.id) := by
  classical
  let P := {z|IsotopicNear U {(0:E)} (affineMap x LinearMap.id) (affineMap z LinearMap.id)}
  have c : U ⊆ interior P ∪ interior Pᶜ := by
    intro z i
    obtain ⟨r, h, q⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds i)
    let W := ball z r
    have l : y ∈ U := b
    have m :=
      fun y j => isotopicNear_of_convex (E := E) (x := z) (U := W)
        (convex_ball z r) Metric.isOpen_ball
      (mem_ball_self h) (y := y) j
    by_cases v : z ∈ P
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds z h)
        (fun y j => IsotopicNear.trans v ((m y j).mono q Subset.rfl))))
    exact Or.inr (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds z h)
        (fun y j d => v (IsotopicNear.trans d ((m y j).mono q Subset.rfl).symm))))
  have k : x ∈ P := IsotopicNear.refl ..
  change y ∈ P
  refine interior_subset ((u.subset_left_of_subset_union isOpen_interior
    isOpen_interior (disjoint_compl_right.mono interior_subset interior_subset) c ?_) b)
  exact ⟨x, a, (c a).resolve_right fun p => interior_subset p k⟩

end

end OAI.Geometry.Skein.BallIsotopy
