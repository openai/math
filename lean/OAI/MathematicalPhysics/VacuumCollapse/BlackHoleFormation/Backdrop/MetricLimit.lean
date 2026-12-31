module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.BackdropLimit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.VIBackdropCompare
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormComp
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Metric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Late translates on finite radial ranges
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop

set_option autoImplicit false
open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix
open _root_.Filter _root_.Set Topology Kerr
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {ι : Type*} {l : Filter ι} {d : ι → Backdrop} {δ : ℝ} {k : ℕ}
variable (hd : ∀ᶠ i in l, (d i).Valid k δ)
variable {p : V 4} (hp : ‖p‖ < 1/100)
variable (hf : Tendsto (fun i => (d i).m.final) l (𝓝 p))
variable {s : ι → ℝ} (hs : Tendsto s l atTop)

include hd hp hf hs

public lemma limit_metric {z : V 4} (hz : x z ∈ Ioo 0 0.500001) :
    TendsCAt k l (fun i y => (d i).g (y + tx (s i) 0)) (Model.g p) z := by
  let L := l ×ˢ 𝓝 z
  let Z := fun q : ι × V 4 => q.2 + tx (s q.1) 0
  let P := fun q : ι × V 4 => (d q.1).m.path (Z q 0)
  have ht : Tendsto (fun q => Z q 0) L atTop :=
    (((continuous_apply 0).continuousAt.tendsto.comp tendsto_snd)).add_atTop
      (hs.comp tendsto_fst)
  have hD : ∀ᶠ q in L, (d q.1).Valid k δ := tendsto_fst.eventually hd
  have hP : Tendsto P L (𝓝 p) := limit_path hD ht (hf.comp tendsto_fst)
  obtain ⟨a, ha, haz⟩ := exists_between hz.1
  have band : Icc a 0.500001 ⊆ Model.band :=
    Icc_subset_Ioo (lt_trans (by norm_num) ha) (by norm_num)
  obtain ⟨C, hc, cmp⟩ := exists_jnorm_le_bnorm (E := Mat 4 4) k ha
    (show (0.500001 : ℝ) < 2 by norm_num)
  have hinf : (k : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)) := WithTop.coe_le_coe.mpr le_top
  have model : TendsCAt k L (fun q => Model.g (P q)) (Model.g p) z :=
    ((tendsCAt_const hP).prodMk tendsCAt_id).andThen
      ((Model.contDiffAt_g_joint hp (band ⟨haz.le, hz.2.le⟩)).of_le hinf).tendsCAt
  have he : Tendsto (fun q => C * (d q.1).m.env (Z q 0)) L (𝓝 0) := by
    simpa only [mul_zero] using (limit_env hD ht).const_mul C
  have hx : Tendsto (fun q => x (Z q)) L (𝓝 (x z)) := by
    simp only [Z, x_add_time]
    exact continuous_x.continuousAt.tendsto.comp tendsto_snd
  refine TendsCAt.of_compare model he ?_
  filter_upwards [hD, ht.eventually (eventually_gt_atTop (-0.01)),
    hx.eventually (Ioo_mem_nhds haz hz.2), hP.norm.eventually (gt_mem_nhds hp)]
    with q h h0 hx hp
  have hm : Z q ∈ Cylinder := ⟨h0, ha.trans hx.1, hx.2⟩
  have hb : x (Z q) ∈ Icc a 0.500001 := ⟨hx.1.le, hx.2.le⟩
  have hcd := (h.settles.vacuum.smooth _ hm).of_le
    ((Nat.cast_le.mpr h.order).trans le_self_add)
  let G := (d q.1).g - Model.g (P q)
  refine ⟨hcd.comp (f := (· + tx (s q.1) 0)) _
    (contDiffAt_id.add contDiffAt_const), ?_⟩
  have e : (fun y => (d q.1).g (y + tx (s q.1) 0)) - Model.g (P q) =
      fun y => G (y + tx (s q.1) 0) :=
    funext fun y => congrArg (_ - ·) (Model.g_eq_of_sp_eq _ (by rw [sp_add, sp_tx, add_zero]))
  rw [e, jnorm_comp_add_right]
  exact (cmp hb (hcd.sub ((Model.contDiffAt_g hp (band hb)).of_le hinf))).trans
    (mul_le_mul_of_nonneg_left ((bnorm_mono h.order).trans (h.settles.conormal _ hm)) hc.le)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop
