module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge.Quad
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot.Stable

/-!
# Secant smoothness through the ray ODEs

To get matching secant limits, interpolate projected metric jet data
along each of the two secants. By the hypotheses both interpolations
have the same smooth limit (using a canonical ambient lift of the common
variation by pointwise secant limits). We needn't preserve the cylinder
hypotheses along these interpolations: we have local stability along a
successful route, with all needed identifications at the actual cylinders;
see `Ray/Stable`. This controls the secants of hit labels. Then compose
with launch data and sky charts, differentiate and evaluate at moving points.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

section
namespace Optics.Bridge
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr SmoothBranching.Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Shoot

variable {θ : Quad} {c : Cyl} {M : ℕ} {ci : Hy (Four → Cyl)}

lemma hit_smoothAt [Cyl.API] {e : Phase}
    (hc : ∀ a, Cyl.Tends 5 M uf (fun j ↦ @ci j a) c)
    (hj : ∀ z, Scri.OK M z → Scri.projects M z ∈ c.dom →
      θ.SmoothAt 5 (fun a ↦ Scri.gw (ci a).g ∘ Scri.projects M)
        (Scri.gw c.g ∘ Scri.projects M) z)
    (ho : c.Outflow) (hh : c.Hit e) :
    θ.SmoothAt 4 (fun a ↦ (ci a).hit) c.hit e := by
  have hg := (hc (false, false)).limit
  have hz := slice_zero hh
  obtain ⟨τ, hr⟩ := route hg ho hh
  let v := θ.secFn (fun a ↦ Scri.gw (ci a).g) false
  let R (p : ℝ × Phase) := report M τ (drift c v p.1) p.2
  refine Quad.HasDefectAt.of_secant
    (fun _ y ↦ fderiv ℝ R (0, y) (1, 0)) ?_ (.of_forall fun _ ↦ sub_self _)
  filter_upwards [(hr.regular hg hz).1] with e hr i
  have hp := blend_perturb (δ := @θ.ε) (hc (i, false)) (hc (i, true)) v (by
    intro z ho hm
    have h := hj z ho hm
    refine ((h.secant i).congr_lim .rfl ?_).slope
    cases i
    · exact .rfl
    · exact h.defect.mono fun _ h ↦ sub_eq_zero.mp h)
  have sec := PRS.SecantAt.path (k := (4 : ℕ)) θ.step (hp.report_tends hz hr)
    (by decide) (by decide)
  refine sec.congr ?_ ?_ ?_ .rfl
  · simpa only [blend_zero] using report_seq (hc (i, false)) hz hr
  · filter_upwards [tendsto_fst.eventually θ.step.ne, report_seq (hc (i, true)) hz hr]
      with p hne h
    simpa only [blend_self _ _ hne] using h
  · filter_upwards [(hr.regular hg hz).1] with y hr
    rw [drift_zero]
    exact report_eq hg hz hr

variable {f : V 3 → ℝ} {fi : Hy (Four → V 3 → ℝ)}

lemma launch_smoothAt {n} (hv : ValidAt 5 f n) (hf : θ.SmoothAt 5 fi f n) :
    θ.SmoothAt 3 (fun a ↦ launch (fi a)) (launch f) n := by
  have polar_cd : ContDiff ℝ 6 (fun q : ℝ × V 3 ↦ polar 0 q.1 q.2) :=
    contDiff_polar contDiff_const contDiff_fst contDiff_snd
  have hp : θ.SmoothAt 3 (fun a ↦ edgePt (fi a)) (edgePt f) n :=
    ((hf.prodMk (.fixed contDiffAt_id)).post polar_cd.contDiffAt (by decide)).of_le (by decide)
  rw [← hv.ang_eq] at hf
  have fa := hf.pre (contDiffAt_ang hv.x_lt)
  have hg := ((Quad.SmoothAt.fixed (contDiffAt_x hv.x_lt)).prodMk fa).post
    (contDiffAt_fst.sub contDiffAt_snd) le_rfl
  have md : ContDiff ℝ 4
      (fun d : V 4 →L[ℝ] ℝ ↦ fun j : Fin 3 ↦ d (Pi.single j.succ 1)) :=
    contDiff_pi.mpr fun _ ↦ contDiff_id.clm_apply contDiff_const
  exact (hp.post contDiff_sp.contDiffAt le_rfl).prodMk
    ((hp.andThen (hg.fderiv_right le_rfl) le_rfl).post md.contDiffAt (by decide))

public theorem quadAPI [Cyl.API] [RayAPI] : QuadAPI where
  see {c M f s t x} hg hw :=
    let h := live_of_winner hg hw
    ⟨(hg.edge.valid hg.good.w_lt (unit_param s x)).lt, h.hit, h.denom⟩
  observe {θ c M ci f fi s t x} ho hc hj hf hx h := by
    have hit := hit_smoothAt (fun a ↦ (hc a).of_le (by decide) (by decide)) hj ho h.hit
    have hu := unit_param s (Quad.limit x)
    have edge := hf _ hu
    have ray := (launch_smoothAt ⟨hu, h.lt, edge.cd⟩ edge).pre (sph.contDiff_param s _).contDiffAt
    have label := ray.andThen hit le_rfl
    have sees (a) (y : Hy (V 2)) (hy : Near (𝓝 (Quad.limit x)) y) :
        Ev (Sight (ci a) (fi a) s t y) := by
      have v := edge.pre (sph.contDiff_param s _).contDiffAt
      have w := (label.base a).tendsto_apply hy
      filter_upwards [((v.base a).tendsto_apply hy).eventually (gt_mem_nhds h.lt),
        (tendsto_id.prodMk ((ray.base a).tendsto_apply hy)).eventually
          (RayAPI.tends (hc a) ho h.hit).lives,
        w.eventually ((sph.contDiff_denom t 1).continuous.continuousAt.eventually_ne h.denom)]
        with _ u v w using ⟨u, v, w⟩
    refine ⟨fun a => sees a _ (hx.near a), ?_⟩
    have sm := label.post (sph.contDiffAt_proj t _ h.denom) le_rfl
    have chart := sm.congr (g := fun a ↦ ((ci a).lens (fi a)).X s t) (by
      intro a y hy
      filter_upwards [(hc a).eventually, sees a y hy] with _ v r using (X_eq v r.hit).symm)
    have d := chart.fderiv_right (m := 2) le_rfl
    exact (d.eval (by decide) hx).prod ((d.fderiv_right le_rfl).eval le_rfl hx)

end Optics.Bridge
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Optics.Bridge.quadAPI

end Assembly.Main

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
