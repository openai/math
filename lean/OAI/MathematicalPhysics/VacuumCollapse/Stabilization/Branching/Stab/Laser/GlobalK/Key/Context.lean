module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Data
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.Seam
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key

/-!
# Geometry for focus estimates

The base assumptions on `Key` supply the geometry input to local
wave estimates near a focus (cf. [V] L4). In particular the pair
of phases have second-order conormal errors from the light cones of
the frozen operator.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray Branching.EAlg SmoothBranching.EAlg
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

def context (K : Key) (i : Fin K.count) : Focus.Context Reduced.Param SymIx :=
  ⟨Reduced.qform, K.param, K.base, K.fleet.chart i, K.fleet.toChart i,
   fun b => K.fleet.φ i (if b then .back else .out)⟩

lemma context_node (K : Key) (i : Fin K.count) :
    (K.context i).node = (K.fleet.node i).event := by
  change K.fleet.chart i 0 = _
  simpa using (K.fleet.chart_center i 0).trans (K.fleet.center_zero i)

namespace Core
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.Grow

variable {K : Key} (g : K.Core) (i : Fin K.count)
include g

private lemma axis_time (t : ℝ) (ht : |t| < K.fleet.maxT) :
    ∃ τ : ℝ, 0 < τ ∧ jacmat (K.fleet.chart i) (tx t 0) 0 = tx τ 0 := by
  have ax := g.geometry.axis i t ht
  let N := sliceNormal (K.fleet.g (K.fleet.center i t))
  have hp : 0 < N 0 := by
    unfold N Fleet.center
    rw [ax.sliced.sliceNormal_zero]
    exact inv_pos.mpr ax.sliced.lapse_pos
  refine ⟨N 0, hp, ?_⟩
  have he (z : V 4) : jacmat (K.fleet.chart i) (tx t 0) 0 ⬝ᵥ z = z 0 * N 0 := by
    have h := ax.frame_tx (z 0) (sp z)
    rw [tx_sp] at h
    exact (congrFun h 0).trans (by rw [Pi.add_apply, tx_zero, add_zero]; rfl)
  ext j
  have hj := he (Pi.single j 1)
  rw [dotProduct_single, mul_one] at hj
  rw [hj]
  cases j using Fin.cases <;> simp

open Branching.Stab.Laser.Polar SmoothBranching.Stab.Laser.Polar

private lemma cones (x : Hy (V 4)) (hx : Near (𝓝 0) x)
    (hr : Ev (0 < rz x)) (h : Half) :
    SmoothJetAt Budget.base (rz x ^ 2)
      ((fun w => K.fleet.φ i h (K.fleet.chart i w) - (w 0 + -h.sign * rz w)) ∘
        Focus.zoom 1 (rz x) x) 0 := by
  let c := K.cove i
  have gc : c.Core := g.cove i
  obtain ⟨u, hu, hdir⟩ := (isCompact_rad_eq 1).exists_near
    (x := dir (sp x)) (hr.mono fun h => rad_dir (rz_pos_iff.mp h))
  let z₀ : V 4 := tx 0 u
  let z : Hy (V 4) := tx (x 0) (dir (sp x))
  have hz : Near (𝓝 z₀) z := ((hx.map_nhds (continuous_apply 0).continuousAt).prodMk hdir).map_nhds
    ((contDiff_fst (𝕜 := ℝ) (n := ∞)).tx contDiff_snd).continuous.continuousAt
  have hs : Near (𝓝 0) (rz x) := by
    simpa [rz] using hx.map_nhds continuous_rz.continuousAt
  have hp := hs.prodMk hz
  have hd : ∀ᶠ p : ℝ × V 4 in 𝓝 (0,z₀), diamond c.maxT (sh p.1 p.2) ∧ 0 < rz p.2 := by
    have hm : diamond c.maxT (sh 0 z₀) := by
      simpa [z₀, sh, diamond, rz] using gc.positive
    have hj : 0 < rz z₀ := by simp [z₀, show rad u = 1 from hu]
    exact (continuous_sh.continuousAt.eventually hm.eventually).and
      ((continuous_rz.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hj))
  have hxj : SmoothJetAt Budget.base 1 (fun p => c.rem h p.1 p.2) (rz x, z + 0) := by
    simpa using JAt.of_near (b := .base) (s := True)
      (hd.mono fun p h => gc.rem_cd h.1 _ h.2) hp
  have hn : SmoothJetAt Budget.base 1 (fun v => c.rem h (rz x) (z + v)) 0 := by
    refine hxj.comp_centered (f := fun v => (rz x, z + v)) ?_
    have hj := JAt.of_near (b := .base) (s := True)
      (f := fun v : V 4 => ((0 : ℝ), v))
      (Eventually.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_id)
      (Near.const 0)
    simpa using hj
  have hc : SmoothJetAt Budget.base (rz x ^ 2)
      (fun _ : V 4 => rz x ^ 2) 0 := JAt.const (by ugrow [])
  have hm := hc.mul hn
  simp only [mul_one] at hm
  refine hm.congr ?_
  filter_upwards [hr, hp.ev hd] with idx hr hm
  obtain ⟨hm,hp⟩ := hm
  change diamond c.maxT (sh (rz x) z) at hm
  change 0 < rz z at hp
  have ha : Tendsto (fun v => z + v) (𝓝 0) (𝓝 z) := by
    simpa using tendsto_const_nhds (x := z) |>.add (tendsto_id (x := 𝓝 (0 : V 4)))
  filter_upwards [((continuous_sh.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds ha)).eventually hm.eventually),
    ha.eventually (continuous_rz.continuousAt.eventually (lt_mem_nhds hp))] with v hd hp
  have he : Focus.zoom 1 (rz x) x v = sh (rz x) (z + v) := by
    rw [sh_add]
    simp only [Focus.zoom, z, sh, tx_zero, sp_tx, rz, rad_smul_dir, tx_sp, one_mul]
  change diamond c.maxT (sh (rz x) (z + v)) at hd
  have ef := gc.fan_eq hd h hr hp
  change K.fleet.φ i h (K.fleet.chart i _) = _ at ef
  rw [Function.comp_apply, he, ef, sh_time, rz_sh hr.le]
  ring

lemma context_ok : (K.context i).OK := by
  have hd : diamond K.fleet.maxT 0 := by simpa [diamond, rz] using g.geometry.maxT_pos
  have hx : (K.context i).node ∈ K.fleet.diamond i K.fleet.maxT := ⟨0,hd,rfl⟩
  have he := (g.geometry.diamond_open i le_rfl).mem_nhds hx
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < K.fleet.maxT :=
    continuous_abs.continuousAt.eventually
      (gt_mem_nhds (by rw [abs_zero]; exact g.geometry.maxT_pos))
  refine ⟨?_, ?_, ?_, ?_, ht.mono (axis_time g i), ?_, ?_⟩
  · have h : Reduced.Good ((K.context i).base (K.context i).node).2 :=
      g.base_good (g.geometry.diamond i hx)
    exact (continuous_snd.continuousAt.eventually (Reduced.isOpen_good.eventually_mem h)).mono
      (fun _ hy => ⟨Reduced.qform_smooth hy, Reduced.psym_sym _⟩)
  · exact Filter.eventually_of_mem he fun _ hy =>
      (g.param_cd (g.geometry.diamond i hy)).prodMk (g.base_cd (g.geometry.diamond i hy))
  · exact hd.eventually.mono fun _ hz =>
      ⟨g.geometry.chart_cd i hz, g.geometry.left_inv i hz⟩
  · exact Filter.eventually_of_mem he fun _ hy =>
      ⟨g.geometry.toChart_cd i hy, g.geometry.right_inv hy⟩
  · filter_upwards [ht] with t ht
    dsimp only [context, Focus.Context.base]
    rw [K.fleet.chart_center i t]
    have hc : K.fleet.center i t ∈ K.fleet.diamond i K.fleet.maxT :=
      ⟨tx t 0, by simpa [dia], K.fleet.chart_center ..⟩
    exact ⟨_, g.psScale_pos (g.geometry.diamond i hc), g.chart_psym i t ht⟩
  · intro x hx hr b
    have es : Focus.sign b = -(if b then Half.back else Half.out).sign := by
      cases b <;> simp [Focus.sign, Half.sign]
    simp only [Focus.cone, es]
    exact cones g i x hx hr _

end Core

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
