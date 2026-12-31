module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.IVReturnDiscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.RankDialPlay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVRenderFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

open Stabilization

/-!
# Spinning up: disk gives rank on physical tangents

Differentiate a line through the target, lifted by the disk.
The lift is only C¹ but the ambient readings are differentiable on
high-regularity cells. Thus we may compute their derivatives by
substituting a straight line through the metric.
-/

set_option autoImplicit false

section
open scoped Ultra.UPar
open Stabilization.Branching Stabilization.Branching.Rig
open Stabilization.Branching.Cal SmoothBranching.Cyl Stabilization.Branching.Cyl Stabilization Filter
open scoped Topology FastInstances Matrix.Norms.Elementwise

namespace Dials
open Stabilization.Branching.Rig.Dials
open Hb

private lemma inputs_line (j : Job) (x : Dials.X j) (a v : A j) (t : ℝ) :
    inputs j x (a + t • v) = inputs j x a + t • inputs j 0 v := by
  funext l
  simp only [inputs, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> simp

private lemma readout [MarkAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p k : ℕ} {α : ℝ} {j : Job} {d : Dials} {U : Set (V 4)}
    {g : Fabric} {x : Dials.X j} {a : A j} {q : Hb.Program} {obs : Fabric → E}
    (hd : Probe.Disc α p k (fun g => d.eval j obs g x) g a)
    (hα : 1 < α) (hp : j.P = Cyl.shift p) (hx : j.tier = .top)
    (hk : 2 + j.loss ≤ k)
    (hi : ∀ y ∈ interior U, Sliced (gi g y))
    (hw : d.kit.Works j 2)
    (hm : d.Mounted j U g x a q)
    (ho : ∀ g' : Probe.Cell p k, g'.val = g →
      ContDiffAt ℝ 2 (fun u => obs u.val) g')
    (y : Pass.Y j) (b : E) :
    ∃ h dz, Render.CapTangent 2 p k g h ∧
      Pass.Allowed j dz ∧ Pass.diff j d.kit (gi g) (inputs j x a) (gi h) dz = y ∧
      HasDerivAt (fun t : ℝ => obs (g + t • h)) b 0 := by
  obtain ⟨D, rfl, rfl, cd, he⟩ := hd
  have hc : DifferentiableAt ℝ (Render.cellRead (fun g => d.eval j obs g x)) (D 0) := by
    have hh := cd_eval hw hm hk hp hi le_rfl (ho _ rfl)
    exact (hh.fun_comp (f := fun z => (z.1, x, z.2)) (D 0)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).differentiableAt (by decide)
  let target : Y j E := (b, y.1, y.2.1, fun _ => (y.2.2, 0))
  obtain ⟨h, v, tan, hd⟩ := Render.span_disk (by omega) hc
    (cd.differentiableAt one_ne_zero) he target
  simp only [eval, gi, back_add, back_smul, inputs_line] at hd
  refine ⟨h, inputs j 0 v, tan.of_full hα, ?_, ?_, hd.fst⟩
  · intro l hl
    simp [inputs, hl]
  · refine Prod.ext (funext fun i => (hasDerivAt_pi.mp hd.snd.fst i).deriv)
      (Prod.ext (funext fun i => (hasDerivAt_pi.mp hd.snd.snd.fst i).deriv) ?_)
    exact HasDerivAt.deriv (hasDerivAt_pi.mp hd.snd.snd.snd ⟨(), hx⟩).fst

end Dials

private lemma sliced [SiteCore] [HeaderFace] {φ : Farm} {r} {s : Shell}
    (h : Header φ r s) : ∀ x ∈ gatehouse, Sliced (s.i x) := by
  intro x hx
  have hrad : rad (sp x) ≤ Geometry.Sector.R :=
    (show rad (sp x) < 0.112 from hx).le.trans (by norm_num [Geometry.Sector.R])
  exact (h.setting.setup.reg x ⟨trivial, rad_nonneg _, hrad⟩).sliced

public theorem makeDiscAPI [SiteCore] [HeaderFace] [HeaderWorld] [Hb.MarkAPI] [Frame.ReadingAPI] :
    DiscAPI where
  reach {e s d x a seed} arm head depth y b := by
    have hk : 2 + (e.job s.P).loss ≤ 97 * e.θ.S / 100 := by
      change 2 + (e.design.J + 4 * e.θ.a + 150) ≤ _
      rw [depth]
      upar at (show e.θ.Valid from head.farm.turf).tower
    have h4 : 4 ≤ 97 * e.θ.S / 100 := by have := (e.job s.P).loss_bound; omega
    refine Dials.readout arm.disc (cutAll_pos _) arm.period rfl hk
      (fun x hx => sliced (s := s.shell) head x (interior_subset hx))
      (arm.works.of_le (show 2 ≤ e.θ.S by omega)) arm.mounted ?_ y b
    intro g hg
    refine Dials.cd_revRates h4 arm.period ?_ isOpen_gatehouse ?_
      ⟨_, PRS.faceCLM_val head.p_pos true⟩
    · rw [hg]
      exact arm.safe.hit head.rev.frame_red.facts.present
    · rw [hg]
      exact sliced (s := s.shell.rev) head.rev

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.makeDiscAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
