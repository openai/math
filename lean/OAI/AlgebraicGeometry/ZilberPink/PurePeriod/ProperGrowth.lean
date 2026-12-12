module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.AlgebraicSNCModel
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Forms
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.HeckeHeight
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Ratio
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Sector
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Escape

/-!
# WeightCondition
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}

private lemma fast {r : ℝ} (h : 1 < r) :
    ¬ Soft atTop (fun n : ℕ => (n : ℝ)) (fun n => r ^ n) := by
  rw [Soft.iff (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))]
  rintro ⟨k,b⟩
  obtain ⟨n,b,c⟩ := (b.and ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k h).bound
    (by norm_num : (0:ℝ)<1/2))).exists
  have pos : 0 < ‖r ^ n‖ := norm_pos_iff.mpr (pow_ne_zero _ (lt_trans zero_lt_one h).ne')
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ k)] at c
  linarith

namespace SNCModel

variable [QForm V.X] {C : SNCModel V} [QForm C.T]

lemma AlgebraicSNCModel.forms (G : C.AlgebraicSNCModel) (P : FormEmbedding V) (m : QMorph P.φ) : Nonempty (Forms V) := by
  refine ⟨P.L,P.ι,P.f,P.form,P.φ,m,P.injective,P.rep,P.ratio G,?_⟩
  intro g hg q hq eig d K inst rep
  let x (n : ℕ) := V.p (g^n • d)
  have ov n : Over (P.φ (x n)) K := rep n
  obtain ⟨B,_,b⟩ := G.iterate m hg d (fun n => (ov n).qpt)
  obtain ⟨D,esc⟩ := V.escape hg eig d
  apply fast (show 1 < ‖(q : ℂ)‖ by simp; exact_mod_cast hq)
  apply Soft.compact (fun n => C.u (x n))
  intro y
  let l := atTop ⊓ comap (fun n => C.u (x n)) (𝓝 y)
  have t : Tendsto (fun n => C.u (x n)) l (𝓝 y) :=
    map_le_iff_le_comap.mpr inf_le_right
  have r : Tendsto (fun n => C.u (x n)) l (𝓝[range C.u] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ t (Eventually.of_forall fun _ => mem_range_self _)
  obtain ⟨I,_,z,S,h⟩ := G.snc y
  have dep : Soft l (fun n => (n : ℝ)) (fun n => depth S (z (C.u (x n)))) := by
    refine soft_depth.mpr fun i _ => ?_
    obtain ⟨A,a,p⟩ := elev_log K m P.injective (fun w => z (C.u w) i)
    apply ((Soft.const A).mul ((Soft.const (1:ℝ)).add
      ((Soft.const B).mul ((Soft.const (1:ℝ)).add Soft.self)))).of_le
    filter_upwards [t.eventually (h.eventually.filter_mono (finer_q _))] with n k
    exact (p _ ((k.qmorphAt.comp (G.u.qmorphAt _)).apply i) (ov n)).trans
      (mul_le_mul_of_nonneg_left (by gcongr; exact b n) a)
  obtain ⟨f,g,h⟩ := h.chart.sncChart.sector (fun _ => true)
  apply ((Soft.const D).mul (g.pull r dep)).of_le
  filter_upwards [r.eventually h] with n h
  rw [Real.norm_of_nonneg (by positivity)]
  exact esc _ _ (C.openImm.imm.injective h.1.symm)

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
