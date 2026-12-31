module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllReducedGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedBasic

/-!
# Relationship to local Cal operators
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise _root_.ContDiff Topology
sb_fix_matrix

open _root_.Filter Ax Chart Reduced

open Cal EE.Spot

variable {𝕜 : Type} [RCLike 𝕜]

def ReducedRic : Binary .m .m 𝕜 :=
  fun g b x => redForm (jetTwo g x) (jetTwo b x)

def GaugeW : Binary .m .v 𝕜 :=
  fun g b x => wForm (jetTwo g x) (jetTwo b x)

def GaugeB : Binary .m .v 𝕜 :=
  fun g h x => bForm (jetTwo g x) (jetTwo h x)

def SymD : Binary .v .m 𝕜 :=
  fun g v x => symForm (jetTwo g x) (jetTwo v x)

attribute [local instance] laws_real

variable {x : V 4} {g b h : V 4 → Mx (Fin 4) 𝕜} {v : V 4 → Vec (Fin 4) 𝕜}

lemma pd_dm (hg : niceM g x) (i) : pd i g x = dm g x i :=
  Matrix.ext (hg.fderiv_D i)

lemma pd_dv (hv : niceV v x) (i) : pd i v x = dv v x i :=
  funext (hv.fderiv_D i)

lemma jetTwo_ms (hg : niceM g x) : jetTwo g x = ms g x := by
  refine Prod.ext rfl (Prod.ext (funext (pd_dm hg)) (funext fun i => funext fun j => ?_))
  have e : pd j g =ᶠ[𝓝 x] fun y => dm g y j :=
    hg.eventually.mono fun _ hy => pd_dm hy _
  exact e.pd_eq.trans (pd_dm (nice_dm hg _) _)

lemma jetTwo_vs (hv : niceV v x) : jetTwo v x = vs v x := by
  refine Prod.ext rfl (Prod.ext (funext (pd_dv hv)) (funext fun i => funext fun j => ?_))
  have e : pd j v =ᶠ[𝓝 x] fun y => dv v y j :=
    hv.eventually.mono fun _ hy => pd_dv hy _
  exact e.pd_eq.trans (pd_dv (nice_dv hv _) _)

lemma L_Lich (hg : niceM g x) (hh : niceM h x) :
    L .m g h x = Lich g h x := by
  rw [L, jetTwo_ms hg, jetTwo_ms hh, Lich]; rfl

lemma L_Vect (hg : niceM g x) (hv : niceV v x) :
    L .v g v x = Vect g v x := by
  rw [L, jetTwo_ms hg, jetTwo_vs hv, Vect]; rfl

lemma symD_eq (hg : niceM g x) (hv : niceV v x) : SymD g v x = DeT.symD g v x := by
  rw [SymD, jetTwo_ms hg, jetTwo_vs hv]; rfl

lemma symD_zero (g : V 4 → Mx (Fin 4) 𝕜) : SymD g 0 x = 0 := by
  rw [SymD, jetTwo_zero]
  exact (linear_symForm _).map_zero

lemma gaugeB_zero (g : V 4 → Mx (Fin 4) 𝕜) : GaugeB g 0 x = 0 := by
  rw [GaugeB, jetTwo_zero]
  exact (linear_bForm _).map_zero

section
variable [GaugeTheory]

lemma gaugeB_eq (hg : IsMetricAt g x) (hh : IsSymmAt h x) :
    GaugeB g h x = bGauge g h x := by
  rw [GaugeB, jetTwo_ms hg.nice, jetTwo_ms hh.nice]
  exact (hg.reduced.bGauge_eq hh).symm

lemma gaugeW_eq (hg : IsMetricAt g x) (hb : IsMetricAt b x) :
    GaugeW g b x = DeT.w g b x := by
  rw [GaugeW, jetTwo_ms hg.nice, jetTwo_ms hb.nice]
  exact (hg.reduced.w_eq hb).symm

lemma reducedRic_H (hg : IsMetricAt g x) (hb : IsMetricAt b x) (hv : niceV v x) :
    DeT.red g b v x = ReducedRic g b x + SymD g v x := by
  rw [ReducedRic, SymD, jetTwo_ms hg.nice, jetTwo_ms hb.nice, jetTwo_vs hv]
  exact hg.reduced.red_eq hb hv

lemma reducedRic_eq (hg : IsMetricAt g x) (hb : IsMetricAt b x) :
    ReducedRic g b x = DeT.red g b 0 x := by
  rw [reducedRic_H (v := 0) hg hb (niceV.const 0), symD_zero, add_zero]

end

variable {φ : V 4 → V 4}

lemma jac_eq (n : niceV φ x) :
    EE.Spot.jac 𝕜 φ x = (jacmat φ x).map (algebraMap ℝ 𝕜) := by
  refine Matrix.ext fun i j => ?_
  rw [jac_apply, Matrix.map_apply, jacmat_apply, pd_dv n]
  rfl

lemma back_m (n : niceV φ x) :
    back .m φ g x = EE.Spot.pull φ g x := by
  rw [back, EE.Spot.pull, jac_eq n, Rank.pull_m, EE.pull]

lemma back_v (n : niceV φ x) :
    back .v φ v x = pullOne φ v x := by
  rw [back, pullOne, jac_eq n, Rank.pull_v]

lemma spot_chart (d : IsChange φ x) : IsChartAt φ x := by
  have n : niceV φ x := niceV_real.mpr ((d.cd.eventually (by decide)).mono
    fun _ hy => hy.of_le le_top)
  have e : jacmat φ x = Jac φ x := Matrix.ext fun i j => n.fderiv_D j i
  exact ⟨n, e ▸ d.ne⟩

lemma spot_symm {m} (g2 : GoodTwo .m m g x) (n : SmoothNear g x) :
    IsSymmAt g x := ⟨niceM_real.mpr n,g2.sym⟩

lemma spot_metric (g2 : GoodTwo .m true g x) (n : SmoothNear g x) :
    IsMetricAt g x := ⟨niceM_real.mpr n,g2.sym,g2.usable⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine
