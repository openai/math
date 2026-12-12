module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.LogAnalysis
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DiskDescent
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Vertical

/-!
# Extending a family of logarithmic periods jointly
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Operator

variable {n : Type} [Fintype n] [DecidableEq n]

namespace Stream
open PurePeriod
local notation "M" => Matrix n n ℂ
variable {U : Stream n}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {P : W × ℂ → Matrix n n ℂ} {x : W}

lemma gather
    (p : ∀ᶠ y in sky x, AnalyticAt ℂ P y ∧ IsUnit (P y) ∧
      P (y.1,y.2+1) = (U.f 1).val * P y)
    (g : ∀ᶠ w in 𝓝 x, ∃ G, U.Seal (fun z => P (w,z)) G) :
    ∃ F : W × ℂ → M, AnalyticAt ℂ F (x,0) ∧ IsUnit (F (x,0)) ∧
      ∀ᶠ y in sky x, P y = (U.f y.2).val * F (skyDown y) := by
  rw [sky,high_eq] at p
  obtain ⟨s,ms,_,⟨t,mt,i⟩,pt⟩ := mem_prod_iff.mp p
  obtain ⟨r,rp,a⟩ := Metric.nhds_basis_closedBall.mem_iff.mp mt
  have ok : ∀ᶠ w in 𝓝 x, ∃ F : ℂ → GL n ℂ,
      (∀ z, ‖e z‖ ≤ r → P (w,z) = (U.f z).val * (F (e z)).val) ∧
      (∀ q, ‖q‖ < r → AnalyticAt ℂ (fun q => (F q).val) q) := by
    filter_upwards [g,ms] with w h mw
    obtain ⟨_,G⟩ := h
    refine (G.fill ?_).imp (fun _ h => h.2)
    intro z m
    have f := @pt (w,z) ⟨mw,i (a (mem_closedBall_zero_iff.mpr m))⟩
    exact ⟨f.1.comp (analyticAt_const.prod analyticAt_id), f.2⟩
  obtain ⟨v,mv,mkF⟩ := eventually_iff_exists_mem.mp ok
  choose! F h using mkF
  have b := Metric.ball_mem_nhds (0:ℂ) rp
  let f (y : W × ℂ) := (F y.1 y.2).val
  refine ⟨f,?_,(F _ _).isUnit,?_⟩
  swap
  · filter_upwards [tendsto_fst mv,tendsto_snd ((high_e.mono_right nhdsWithin_le_nhds) b)]
      with ⟨w,z⟩ hw m
    exact (h w hw).1 z (mem_ball_zero_iff.mp m).le
  apply PurePeriod.vertical (0,1)
  swap
  · filter_upwards [continuousAt_fst mv,continuousAt_snd b] with ⟨w,q⟩ hw m
    simpa [f,Function.comp_def] using ((show AnalyticAt ℂ (fun q => (F w q).val) (q + 0) from
      by simpa using (h w hw).2 q (mem_ball_zero_iff.mp m)).comp
      (analyticAt_const (v:=q) |>.add analyticAt_id))
  filter_upwards [mem_nhdsWithin_of_mem_nhds b,self_mem_nhdsWithin] with q mq ne
  obtain ⟨l,al,el⟩ := HodgeMetric.lift_q ne
  change ∀ᶠ t in _, e (l t) = t at el
  simp only [Prod.smul_mk,smul_zero,smul_eq_mul,mul_one,Prod.mk_add_mk,add_zero,zero_add]
  have ap := (@pt (x,l q) ⟨mem_of_mem_nhds ms, i (a
    (by rw [el.self_of_nhds]; exact Metric.ball_subset_closedBall mq))⟩).1
  have u : AnalyticAt ℂ (fun z => (U.f z).val) (-(l q)) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (.of_forall fun _ =>
      (U.deriv _).differentiableAt)
  have aa : AnalyticAt ℂ (fun y => l y.2) (x,q) := al.comp analyticAt_snd
  apply ((u.comp (x := (x,q)) (f := fun y => -l y.2) aa.neg).mul
    (ap.comp (x := (x,q)) (f := fun y => (y.1,l y.2)) (analyticAt_fst.prod aa))).congr
  filter_upwards [continuousAt_fst mv,continuousAt_snd.eventually el,
    continuousAt_snd (Metric.isOpen_ball.mem_nhds mq)] with ⟨w,z⟩ hw ez m
  dsimp at ez
  dsimp
  rw [(h w hw).1 _ (by rw [ez]; exact (mem_ball_zero_iff.mp m).le),
    ez,U.neg,← mul_assoc,Units.inv_mul,one_mul]

end Stream
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
