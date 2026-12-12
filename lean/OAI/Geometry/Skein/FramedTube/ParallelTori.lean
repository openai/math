import OAI.Geometry.ExoticSphere.SlotChart

/-!
Supported isotopies that identify tube charts near the parallel tori preserve their phased filling
class. A contraction of the planar fibers about one core yields such an isotopy for nested charts.
-/

namespace OAI.Geometry.Skein.FramedTube.ParallelTori

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Skein SeparatingCut
open Set Filter Manifold.PartialDiffeomorph Function
open ExoticSphere.SlotChart.Framing

variable {S : Ambient} {J : Band}
local notation "mmField" => Euclidean 2
local notation "B" => 𝓘(ℝ,TubeModel)

open SeparatingCut.ParallelTori

private abbrev openCylinder : Set TorusTube := univ ×ˢ disk 2

private abbrev closedCylinder : Set TorusTube :=
  univ ×ˢ Metric.closedBall (0 : mmField) OppositeFramings.outRadius

abbrev center := (parallelPoint false).val

private lemma parallelPoint_mem (b : Bool) (z : Torus) :
    (z, (parallelPoint b).val) ∈ closedCylinder := by
  refine ⟨trivial, mem_closedBall_zero_iff.mpr ?_⟩; rw [parallelPoint_norm]; norm_num [OppositeFramings.outRadius]

variable {A D : IndexedFilling S} {X Y : FramedTube S.X} {F : PositiveDiffeomorph S}

def TransportsChart (X Y : FramedTube S.X) (F : PositiveDiffeomorph S) :=
  ∀ x ∈ univ ×ˢ Metric.closedBall (0 : mmField) OppositeFramings.outRadius,
  F.chart ∘ X.chart =ᶠ[𝓝 x] Y.chart

lemma TransportsChart.symm (h : TransportsChart X Y F) : TransportsChart Y X F.symm := fun x t =>
  ((h x t).symm.fun_comp F.symm.chart).trans
    (.of_forall fun _ => F.f.symm_apply_apply _)

lemma tubePhase_chart {p : TorusTube} (a : p ∈ closedCylinder) :
    tubePhase (S := S) X (X.chart p) = τ p.2 := by
  unfold tubePhase; rw [ite_eq_left (X.chart.mem_target (X.source_contains (lies a))), tubeCoordinate, comp_apply, X.chart.symm_apply_apply (X.source_contains (lies a))]

lemma TransportsChart.image_closedTube (h : TransportsChart X Y F) :
    closedTube (S := S) Y = F.chart '' closedTube (S := S) X := by
  unfold closedTube; rw [← image_comp]; exact Eq.symm (image_congr fun x k => (h x k).self_of_nhds)

lemma TransportsChart.tubePhase_comp_symm (h : TransportsChart X Y F) :
    (tubePhase (S := S) X) ∘ F.symm.f = tubePhase (S := S) Y := by
  classical
  funext p
  change (tubePhase X) _ = _
  by_cases e : p ∈ closedTube (S := S) Y
  · obtain ⟨p, k, rfl⟩ := e
    have u : F.symm.f (Y.chart p) = X.chart p := (h.symm p k).self_of_nhds
    rw [u, tubePhase_chart k, tubePhase_chart k]
  rw [tubePhase_off _ e, tubePhase_off]; intro j; exact e (h.image_closedTube ▸ (show _ from ⟨_, j, F.f.apply_symm_apply _⟩))

lemma push_eq (h : TransportsChart X Y F) (s : SeparatingCut.ParallelTori A X)
    (t : SeparatingCut.ParallelTori D Y) (x y) (w : F.SupportedIn (S.gap J.lo J.hi)) :
   (s.action x).push F w = t.action y := by
  apply PhasedFilling.ext
  · exact RelativeFilling.ext rfl (matched s t F (fun z i => h (z, (parallelPoint i).val)
          (parallelPoint_mem _ _)))
  exact h.tubePhase_comp_symm

theorem cls_eq_of_isotopy (s : SeparatingCut.ParallelTori A X) (t : SeparatingCut.ParallelTori D Y)
    (w : BetweenCuts (S := S) X J) (y : BetweenCuts (S := S) Y J)
 (u : ∃ m : PositiveDiffeomorph S, m.IsotopicIn (S.gap J.lo J.hi) ∧ TransportsChart X Y m) :
   (s.action w).cls = (t.action y).cls := by
 rcases u with ⟨m, r, h⟩; exact ((s.action w).cls_move m r).trans (congrArg PhasedFilling.cls (push_eq h s t w y r.within))

def contractFiber (u : ℝ) (x : mmField) := center+u • (x-center)

lemma contractFiber_eq (u : ℝ) (x : mmField) : contractFiber u x = (1-u) • center + u • x := by
  rw [sub_smul, one_smul, contractFiber, smul_sub]; abel

private def scale (u : ℝ) (t : ℝ) : ℝ := u+(1-u)*Real.smoothTransition t

private lemma scale_mem_Ioc {u t : ℝ} (p : 0 < u) (q : u ≤ 1) : 0 < scale u t ∧ scale u t ≤ 1 := by
  dsimp [scale]
  have a := Real.smoothTransition.nonneg t; have b := Real.smoothTransition.le_one t
  constructor <;> nlinarith

def compress (u : ℝ) (p : 0 < u) : TorusTube ≃ₘ⟮B, B⟯ TorusTube where
  toFun := Prod.map id (contractFiber u)
  invFun := Prod.map id (contractFiber u⁻¹)
  left_inv q:= by rcases q with ⟨z,a⟩; dsimp only [Prod.map,id_eq,contractFiber]; rw [add_sub_cancel_left,inv_smul_smul₀ p.ne',add_sub_cancel]
  right_inv q:= by rcases q with ⟨z,a⟩; dsimp only [Prod.map,id_eq,contractFiber]; rw [add_sub_cancel_left,smul_inv_smul₀ p.ne',add_sub_cancel]
  contMDiff_toFun := by
    have t : ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞ (Prod.map (id (α := Torus)) (contractFiber u)) := contMDiff_fst.prodMk (ContMDiff.comp (f := Prod.snd (α := Torus)) (ContDiff.contMDiff (show ContDiff ℝ ∞ (contractFiber u) from (by unfold contractFiber; fun_prop))) contMDiff_snd)
    rw [← modelWithCornersSelf_prod] at t; exact t
  contMDiff_invFun := by
    have t : ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞ (Prod.map (id (α := Torus)) (contractFiber u⁻¹)) := contMDiff_fst.prodMk (ContMDiff.comp (f := Prod.snd (α := Torus)) (ContDiff.contMDiff (show ContDiff ℝ ∞ (contractFiber u⁻¹) from (by unfold contractFiber; fun_prop))) contMDiff_snd)
    rw [← modelWithCornersSelf_prod] at t; exact t

variable (Y : FramedTube S.X) (u : ℝ) (p : 0 < u) (q : u ≤ 1)

include q
private lemma compress_mem_of_convex (s : Set mmField) (c : Convex ℝ s) (x : TorusTube)
    (e : x ∈ univ ×ˢ s) (d : center ∈ s) :
    ParallelTori.compress u p x ∈ univ ×ˢ s := by
  refine ⟨trivial, ?_⟩; change contractFiber u x.2 ∈ s; exact contractFiber_eq u _ |>.symm ▸ c d e.2 (by linarith) p.le (by ring)

private abbrev scaledChart (t : ℝ) :=
  (ParallelTori.compress (scale u t) (scale_mem_Ioc (t := t) p q).1).toPartialDiffeomorph.trans
    Y.chart

private theorem subset_scaledChart_source (t : ℝ) :
    openCylinder ⊆ (scaledChart (S := S) Y u p q t).source := by
   intro x h; exact ⟨trivial, Y.source_contains (compress_mem_of_convex _ (scale_mem_Ioc p q).1 (scale_mem_Ioc p q).2 _ (convex_ball ..) _ h (parallelPoint false).prop)⟩

set_option maxHeartbeats 400000 in
private def chartFamily : ChartFamily S TubeModel TorusTube openCylinder where
 chart t := scaledChart (S := S) Y u p q t
 subset_source := subset_scaledChart_source Y u p q
 isOpen := isOpen_univ.prod Metric.isOpen_ball
 smooth t y h := by
   let f : ℝ × TorusTube→ TorusTube := fun p => (p.2.1, contractFiber (scale u p.1) p.2.2)
   have l : ContDiff ℝ ∞ (fun v : ℝ×mmField => contractFiber (scale u v.1) v.2) := by
     have c : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff; unfold scale contractFiber; fun_prop
   have m : ContMDiff (TimeProductModel TubeModel) B ∞ f := by
      change ContMDiff ((modelWithCornersSelf ℝ ℝ).prod _) _ _ _
      rw [modelWithCornersSelf_prod (F := mmField)];
      have h' :
          ContMDiff ((modelWithCornersSelf ℝ ℝ).prod ((modelWithCornersSelf ℝ TorusModel).prod
                (𝓡 2))) (modelWithCornersSelf ℝ (ℝ × mmField)) ∞ (fun p :
              ℝ× TorusTube => (p.1, p.2.2)) := by
         rw [← chartedSpaceSelf_prod, modelWithCornersSelf_prod (E := ℝ) (F := mmField)]; exact contMDiff_fst.prodMk contMDiff_snd.snd
      have y :
          ContMDiff ((modelWithCornersSelf ℝ ℝ).prod ((modelWithCornersSelf ℝ TorusModel).prod
                (𝓡 2))) (𝓡 2) ∞ ((fun v : ℝ×mmField => contractFiber (scale u v.1) v.2) ∘
              (fun p : ℝ × TorusTube => (p.1, p.2.2))) :=
        l.contMDiff.comp h'
      exact contMDiff_snd.fst.prodMk y
   exact (Y.chart.contMDiffAt (subset_scaledChart_source Y u p q t h).2).comp (t, y) m.contMDiffAt

private lemma chartFamily_zero (x : TorusTube) :
    (chartFamily Y u p q).chart 0 x = Y.chart (ParallelTori.compress u p x) := by
   change Y.chart (_, contractFiber _ _) = Y.chart (_, contractFiber _ _); simp only [scale, Real.smoothTransition.zero, mul_zero, add_zero]

private lemma chartFamily_one (x : TorusTube) : (chartFamily Y u p q).chart 1 x = Y.chart x := by
   change Y.chart (_, contractFiber _ _) = Y.chart _; simp [scale, Real.smoothTransition.one, contractFiber]

theorem exists_isotopy_of_germ (w : BetweenCuts (S := S) Y J) (e : ∀ᶠ x in 𝓝ˢ closedCylinder,
      X.chart x = Y.chart (ParallelTori.compress u p x)) :
   ∃ F : PositiveDiffeomorph S, F.IsotopicIn (S.gap J.lo J.hi) ∧ TransportsChart X Y F := by
   refine (AmbientSlide.slides_of_isPreconnected (b := chartFamily Y u p q) (K := closedCylinder)
       (Z := S.gap J.lo J.hi) (isCompact_univ.prod (isCompact_closedBall ..)) lies
             (by apply S.gap_open) (fun t x a => by
          obtain ⟨x, k, rfl⟩ := a
          exact w (show Y.chart (ParallelTori.compress (scale u t) (scale_mem_Ioc p q).1 x) ∈
              closedTube (S := S) Y from
            mem_image_of_mem _ (compress_mem_of_convex (scale u t) (scale_mem_Ioc p q).1 (scale_mem_Ioc p q).2 _ (convex_closedBall ..) _ k (parallelPoint_mem false x.1).2))) 0 1).elim ?_
   rintro m ⟨i, a⟩; refine ⟨m, i, fun x k => ?_⟩; change m.f ∘ X.chart =ᶠ[𝓝 x] Y.chart
   filter_upwards [nhds_le_nhdsSet k e, a x k] with x l v; dsimp only [comp_apply] at v ⊢; rw [chartFamily_zero, chartFamily_one] at v; rw [l]; exact v

theorem exists_isotopy_of_compression (w : BetweenCuts (S := S) Y J)
    (e : ∀ x, X.chart x = Y.chart (ParallelTori.compress u p x)) :
   ∃ F : PositiveDiffeomorph S, F.IsotopicIn (S.gap J.lo J.hi) ∧ TransportsChart X Y F :=
     exists_isotopy_of_germ Y u p q w (.of_forall e)

end

end OAI.Geometry.Skein.FramedTube.ParallelTori
