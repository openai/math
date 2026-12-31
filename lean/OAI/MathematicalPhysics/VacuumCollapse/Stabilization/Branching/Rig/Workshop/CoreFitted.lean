module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CorePatch
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Estimates for the patched cone chart and frame
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

lemma Land.change [Zoom] [Depth] [Bench] {d : Hy Kit} {i : Hy Lift} {x y : Hy (V 4)}
    (l : Land d i x) (e : Ev (y = x)) : Land d i y where
  loc := (l.loc.and e).mono fun g => g.2.symm ▸ g.1
  lat_le := (l.lat_le.and e).mono fun g => g.2.symm ▸ g.1
  same := (l.same.and e).mono fun g => g.2.symm ▸ g.1
  clear w := ((l.clear w).and e).mono fun g => g.2.symm ▸ g.1

namespace Station
open scoped Vec

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable {z : Hy (V 4)}

structure Fitted (z : Hy (V 4)) : Prop where
  gauge : h.Gauge subp (h.D.ψ z) (h.D.normJ z) (blend r bearing z)
  radius : rad (h.D.ψ z) ≐[mac] h.D.v.L * tail r z
  displacement :
    ‖h.D.ψ z - h.D.v.x‖ ≐[mac] h.D.v.L * tail r z * min 1 (rad z)
  ψ : Pulse.Reg subp r (h.D.v.L * tail r z * R r z) (fun y => h.D.ψ y - h.D.v.x) z
  jac : Pulse.Reg subp r (h.D.v.L * tail r z) (jacmat h.D.ψ) z
  M : Pulse.Reg subp r 1 h.D.helmet z

variable [CurvatureAPI]

section Near
open scoped SmoothBranching.Rig.Pulse.PJ

variable (g : ‖z‖ ≺[light] 1)
include g

omit [CurvatureAPI] in
lemma flatJ : Ev (h.D.normJ =ᶠ[𝓝 z] h.D.J h.D.ψ) := by
  have e : Ev (R r z < 1/2) := by rigrow [tiny_R g]
  filter_upwards [r_pos,e] with _ p e
  filter_upwards [((smooth_R (n:=0) p).continuous.continuousAt.eventually
    (gt_mem_nhds e))] with y hy
  have q : hike h.D.r y = 1 := hike_zero hy
  rw [Desk.normJ, q, mul_one]; rfl

lemma fitted_point :
    h.Caliber (R r z) (0:Hy ℝ) (fun _ => z) (fun _ => h.D.ψ z)
      (fun _ => h.D.normJ z) := by
  have c := h.caliber_ψ g (t:=(0:Hy ℝ)) (p:=fun _ => z) (by rigrow []) (.of_forall rfl)
    (by rijet [Ev.of_forall (rad_le_R r z)])
  exact { c with offset := c.offset.congr ((h.flatJ g).mono fun l => .of_forall fun _ =>
    congrArg (· - _) l.self_of_nhds) }

lemma fitted_frame :
    Pulse.Reg low r 1 h.D.helmet z ∧
    Pulse.Reg low r (h.D.v.L * R r z ^ 2) (fun y => h.D.ψ y - h.D.v.z y) z ∧
    Pulse.Reg low r (recoil (R r z))
      (fun y => Prism.compare h.D.v.L (h.D.helmet y) (jacmat h.D.ψ y) - 1) z ∧
    Pulse.Reg low r (h.D.v.L * R r z) (fun y => h.D.ψ y - h.D.v.x) z ∧
    Pulse.Reg low r h.D.v.L (jacmat h.D.ψ) z := by
  let F : Hy (V 4 → Mat 4 4) :=
    fun y => h.D.frame (h.D.ψ y) (h.D.J h.D.ψ y) (blend r bearing y)
  have e : Ev (h.D.helmet =ᶠ[𝓝 z] F) := (h.flatJ g).mono fun i => i.mono fun y j =>
    congrArg (fun J => h.D.frame (h.D.ψ y) J _) j
  let p : Hy (V 4 → V 4) := fun y => z + R r z • y
  have c := h.caliber_ψ g (p:=p) (t:=0) (by rigrow []) (.of_forall (by simp [p]))
    (reg_id low r_pos z).jet
  have w : AllJetAt low 1 (fun y => blend r bearing (p y)) 0 :=
    (axis_reg low (z:=z) r_pos).jet
  have b : Ev (rad (blend r bearing (p 0)) ≤ 1) := r_pos.mono blend_bearing
  have f : Pulse.Reg low r 1 F z := c.frame w b
  have j : Pulse.Reg low r 1 (h.D.J h.D.ψ) z := c.jac
  refine ⟨f.congr e,c.quadratic,?_,c.position,?_⟩
  · have k : Pulse.Reg low r (recoil (R r z))
        (fun y => (F y)⁻¹ * h.D.J h.D.ψ y - 1) z := c.compare w b
    apply k.congr
    exact e.mono fun i => i.mono fun _ l => by simp only [l,Desk.J,Prism.compare,mul_smul_comm]
  · have y : Pulse.Reg low r h.D.v.L (fun y => h.D.v.L • h.D.J h.D.ψ y) z := by
      pjet [j]
    apply y.congr
    exact h.vp.mono fun g => .of_forall fun _ => (smul_inv_smul₀ g.ne' _).symm

lemma fitted_near : h.Fitted z := by
  have c := h.fitted_point g
  have u : h.Gauge low (h.D.ψ z) (h.D.normJ z) (blend r bearing z) :=
    c.gauge (r_pos.mono blend_bearing)
  obtain ⟨m,_,_,f,j⟩ := h.fitted_frame g
  have t : tail r z ≐ 1 := by
    have y : Ev (R r z < 1/2) := by rigrow [tiny_R g]
    rigrow [hike_tick r z,y.mono hike_zero]
  refine ⟨⟨u.land,u.scale.trans low_subp,u.sound.mono low_subp,u.size,
      by rigrow [u.angle,low_subp]⟩,?_,?_,?_,?_,m.mono_budget low_subp⟩
  · rigrow [c.radius,t,low_light,light_mac]
  · rigrow [(h.near_ψ g).1,g,t,low_light,light_mac]
  · exact (f.mono_budget low_subp).mono (by rigrow [t])
  · exact (j.mono_budget low_subp).mono (by rigrow [t])

lemma close [Print] : Prism.Close d i z := by
  obtain ⟨_,f,m,_⟩ := h.fitted_frame g
  constructor
  · simp only [Prism.tensor,Print.chart_eq,Desk.patch]
    exact m.mono_budget (low_light.trans light_mac)
  · simp only [Print.chart_eq,Desk.patch]
    exact f.mono_budget (low_light.trans light_mac)

end Near

namespace Scope

variable {h} {k : Hy Half} (v : h.Scope k z)
include v

lemma blended_projection :
    Ev (blend r bearing z = bearing k z ∧
      h.D.Image h.D.ψ z (pin (s k z)) (blend r bearing z) v.q) := by
  filter_upwards [r_pos,v.cone,v.projection] with _ p c j
  rw [blend_cone p c]
  exact ⟨rfl,j⟩

variable (far : 1 ≲[light] ‖z‖)
include far

lemma jac_jet : AllJetAt subp (h.D.v.L * tail r z) (jacmat h.D.ψ) z := by
  refine matrix_jet fun i j => ?_
  simp only [jacmat_apply,pd]
  rijet [(v.ψ_jet far).fderiv]

omit [CurvatureAPI] in
lemma id_jet : AllJetAt subp (R r z) (fun y => y) z := by rijet [v.big far,v.sizes]

lemma normJ : AllJetAt subp 1 h.D.normJ z := by
  have u : AllJetAt subp (hike r z) (hike r) z :=
    (hike_reg r_pos (Ω_R v.mem)).plot (p:=fun y => y) r_pos (.of_forall rfl) (v.id_jet far)
  change AllJetAt subp 1 (fun y => (h.D.v.L * hike r y)⁻¹ • jacmat h.D.ψ y) z
  rijet [u,hike_tick r z,v.jac_jet far,h.length]

lemma sound_normJ : Sound subp (h.D.normJ z) := by
  refine .of_lower (v.normJ far).val fun u => ?_
  change ‖u‖ ≲[subp] ‖((h.D.v.L * hike r z)⁻¹ • jacmat h.D.ψ z) *ᵥ u‖
  simp only [smul_mulVec,jacmat_mulVec]
  rigrow [v.dψ far u,hike_tick r z,h.vp]

omit [CurvatureAPI] in
lemma to_reg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (V 4 → F)} {a : Hy ℝ} (j : AllJetAt subp a f z) :
    Pulse.Reg subp r a f z := by
  have y : Pulse.Reg subp r 1 (fun y => y) z :=
    (reg_id _ r_pos z).mono (by rigrow [v.big far])
  exact y.jet.comp_left (j.congr_point (.of_forall (by simp [disk])))

lemma fitted : h.Fitted z := by
  have g : h.Gauge subp (h.D.ψ z) (h.D.normJ z) (blend r bearing z) :=
    h.by_image (v.land.change v.value) (spare_low.trans low_subp) (v.sound_normJ far)
      v.blended_projection.right (.of_forall rfl) (.of_forall rfl)
  refine ⟨g,by rigrow [v.y_size,light_mac],?_,?_,v.to_reg far (v.jac_jet far),?_⟩
  · rigrow [v.displacement far,far,light_mac]
  · apply v.to_reg far
    rijet [v.ψ_jet far,v.big far,v.tail_eq,h.length,low_subp]
  · apply v.to_reg far
    exact g.jet ((v.ψ_jet far).mono (by rigrow [v.y_size,light_mac,mac_subp])) (v.normJ far)
      ((axis_reg _ r_pos).plot (p:=fun y => y) r_pos (.of_forall rfl) (v.id_jet far))

end Scope

variable (m : Ev (z ∈ Ω d i))
include m

lemma fitted : h.Fitted z := by
  by_cases g : ‖z‖ ≺[light] 1
  · exact h.fitted_near g
  · have f : 1 ≲[light] ‖z‖ := by rigrow [g]
    obtain ⟨_,v⟩ := h.far_scope m f
    exact v.fitted f

omit m in
lemma high : Ev (cap ≤ lat (h.D.ψ z) → 100*δ ≤ rad z) := by
  apply ev_imp.mpr
  intro p
  by_cases g : ‖z‖ ≺[light] 1
  · have w := (h.behind (h.fitted_point g).local_x).1
    exact (w.and p).mono fun p => (p.1.not_ge p.2).elim
  rigrow [margin_tick,g]

lemma deep :
    Ev (roof < 1 → 0 ≤ z 0 → 1-4*δ ≤ ρ z → protectMargin < lat (h.D.ψ z)) := by
  refine ev_imp.mpr fun c => ev_imp.mpr fun p => ev_imp.mpr fun g => ?_
  have f : 1 ≲[light] ‖z‖ := by rigrow [g,margin_tick,Ev.of_forall (ρ_le_rad z)]
  obtain ⟨k,v⟩ := h.far_scope m f
  have w : Ev (k=.future) := by
    filter_upwards [p,v.cone.mono OnCone.time] with _ p t
    revert t; cases k <;> simp [Half.sign,p]
  exact ((v.deep (c.and w) g).and v.value).mono fun p => p.2.symm ▸ p.1

lemma here [Print] : Prism.At d i z := by
  have v := h.fitted m
  constructor
  all_goals try unfold Prism.tensor
  all_goals simp only [Print.chart_eq,Desk.patch]
  · exact v.gauge.prism le_rfl (.of_forall rfl) (.of_forall rfl) v.radius
      (by rigrow [hike_tick r z])
  · exact v.displacement
  · exact v.ψ
  · exact v.jac
  · exact v.M
  · refine ev_forall.mpr fun k => ev_imp.mpr fun c => ?_
    filter_upwards [(h.scope m c).blended_projection,v.gauge.align,h.vp] with _ p a l
    rw [← p.1]
    exact a p.2 rfl (inv_pos.mpr (mul_pos l (hike_pos _ _))) rfl
  · exact h.high
  · exact h.deep m
  · exact v.gauge.land.clear

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
