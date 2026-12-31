module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Intro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header

/-!
# Keeping a red seed across strong transfers

A seed satisfying the local safety criterion (in particular the red
phase itself) also locates the red phase in nearby members of a strong
family. In rank surgery we use this in the opposite chamber to leave
the seed fixed when recovering the dials.
-/

set_option autoImplicit false

open scoped SmoothBranching.Ultra.UPar
open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar
open scoped Topology Matrix.Norms.Elementwise

variable [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell} (h : Header φ r s)
    {U : Set (V 4)} {seed : Phase}
include h

public lemma safe_red (hU : {z | rad (sp z) < 0.104} ⊆ U) :
    Frame.Safe s.P s.i (s.red 0) (s.red 0) U := by
  refine Frame.safe_self ⟨h.lives_red _ _, fun t _ => hU ?_⟩
  change rad (sp (tx t (pRay s.i 0 (s.red 0) t).1)) < _
  rw [sp_tx, h.pRay_red, Shell.red, h.setting.valid.rad_phase]
  exact (h.front.band _ _).2

variable [HeaderStrong] {ι : Type} {l : Filter ι} {v : ι → Shell}
    (hv : StrongShell φ l v s)
include hv

private lemma seed_plot {z : V 4} (hz : rad (sp z) < Sector.R) :
    PlotAt φ.j l (fun i _ => (v i).i) (fun _ => s.i) ((0 : ℝ), z) := by
  refine plotAt_dummy (hv.chamber_i z trivial)
    (h.setting.setup.reg z ⟨trivial, rad_nonneg _, hz.le⟩) ?_ _
  have hz' : ∀ᶠ y in 𝓝 z, rad (sp y) < Sector.R :=
    (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hz)
  filter_upwards [tendsto_fst.eventually (h.strong' hv), tendsto_snd.eventually hz']
    with y hi hz
  exact hi.setting.setup.reg y.2 ⟨trivial, rad_nonneg _, hz.le⟩

public lemma safe_strong [Frame.ReadingAPI] (ho : IsOpen U)
    (hU : U ⊆ {z | rad (sp z) < Sector.R})
    (hs : Frame.Safe s.P s.i seed (s.red 0) U) :
    ∀ᶠ i in l, Frame.Safe (v i).P (v i).i seed ((v i).red 0) U := by
  have hp : Frame.Periods φ.j l (fun _ _ => s.P) (fun i _ => (v i).i)
      (fun _ => s.P) (fun _ => s.i) (0 : ℝ) := by
    refine ⟨.of_forall fun _ => h.echo.back .i, ?_, tendsCAt_fixed⟩
    filter_upwards [tendsto_fst.eventually ((h.strong' hv).and hv.same_P)] with y hy
    rw [← hy.2]; exact hy.1.echo.back .i
  have hj : 2 ≤ φ.j := by upar at h.farm.turf.tower
  have hh : Frame.Hit φ.θ.a s.P s.i seed U := hs.hit h.frame_red
  have he := hs.locate_eq h.frame_red.toFixed
  have hf := Frame.continue_seed (b := fun _ => seed) (bi := fun _ _ => seed) hj hp ho hh
    (fun f hd t ht => h.seed_plot hv (hU ((hh.safe f hd).1.mem t (Icc_subset_uIcc ht))))
    continuousAt_const tendsto_const_nhds
  have he' := ((h.faceConvergence' hv).red 0 trivial).tendsto_apply
    (tendsto_const_nhds (x := (0 : ℝ)))
  rw [← he] at he'
  obtain ⟨_, eq⟩ := (hf.follow.facts hj).residual
  filter_upwards [(tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds he')).eventually eq,
    (tendsto_id.prodMk tendsto_const_nhds).eventually hf.eventually_hit,
    h.strong' hv, hv.same_P] with i hi hh hv he
  have h' := hi.2
  dsimp only [id] at h' hh
  rw [← he] at h' hh
  rw [hv.frame_red.fixed, dist_self, mul_zero, dist_le_zero] at h'
  exact h'.symm ▸ hh.safe

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header
