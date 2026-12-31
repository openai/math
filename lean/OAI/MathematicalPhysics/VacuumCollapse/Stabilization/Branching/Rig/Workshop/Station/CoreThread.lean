module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CorePatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreRibbon
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Station

/-!
# The ray through a cone point, and local coverage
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

open scoped Vec

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable [CurvatureAPI]

lemma localHit {t q : Hy ℝ} {k : Hy Half} {w : Hy (V 3)}
    (ow : Ev (rad w = 1)) (dir : Ev (0 < k.sign * (q - h.D.v.x 0)))
    (near : q - h.D.v.x 0 ≺[mac] rad h.D.v.x)
    (early : t * rad h.D.v.x ≺[mac] q - h.D.v.x 0)
    (thin : r * rad h.D.v.x ≺[mac] q - h.D.v.x 0) :
    Ev (∃ z ∈ (tube d i 1).region, OnCone k r z ∧ s k z = t ∧
      bearing k z = w ∧ h.D.ψ z 0 = q) := by
  let b : Hy ℝ := k.sign * (q - h.D.birth t 0)
  have et : t ≺[mac] 1 := by rigrow [early,near]
  have l := low_light.trans light_mac
  have g : h.Token k t w := ⟨by rigrow [et,l],ow⟩
  have tick : Ev (0 < b) ∧ b ≐[mac] q - h.D.v.x 0 := by
    have e : Ev (b = k.sign * (q - h.D.v.x 0) - k.sign * (h.D.birth t - h.D.v.x) 0) :=
      .of_forall (by intro; unfold b; rw [Pi.sub_apply]; ring)
    rigrow [e,h.birth_near g.tiny,h.length,l,dir,early,sign_unit k]
  have start : Ev (b ≤ h.D.first k t w δ) := by
    rigrow [g.short (δ_pos.mono le_of_lt) (by rigrow [margin_tick,low_light]),
      tick,margin_tick,near,h.length,l]
  have hit : Ev (∃ a ∈ Icc 0 δ, h.D.first k t w a = b) := by
    filter_upwards [start,tick.1,δ_pos] with _ s p d
    exact intermediate_value_Icc d.le (fun _ _ =>
      (h.D.first_deriv k t w _).continuousAt.continuousWithinAt) ⟨by rw [Desk.first_zero]; exact p.le,s⟩
  obtain ⟨a,e⟩ := ev_exists.mp hit
  have fee := g.short e.left.left (by rigrow [e.left.left,e.left.right,margin_tick,low_light])
  have p : Ev (0 < a) ∧ a * rad h.D.v.x ≐[mac] q - h.D.v.x 0 ∧ a ≺[mac] 1 := by
    rigrow [e.left.left,fee,tick,e.right,h.length,l,near]
  have l0 : Ev (16 * soft r t < a ∧ rad (put k t a w) < 1*δ ∧ a < γ) := by
    unfold put
    rigrow [early,thin,p,et,ow,sign_unit k,Ev.of_forall (soft_le r t),margin_tick,γ_tick,light_mac]
  filter_upwards [e.right,ow,p.1,l0,r_pos,γ_tick.1] with _ e o p u rp gp
  have c : OnCone k r (put k t a w) := by
    rw [OnCone,ρ_put p.le o,s_put p.le o]; exact u.1
  refine ⟨_,Or.inl (Tube.center_of_rad u.2.1),c,s_put p.le o,bearing_put p o,?_⟩
  rw [h.D.cone rp c]
  change h.D.clockOn k (route k (put k t a w)) = q
  simp only [route,s_put p.le o, bearing_put p o,ρ_put p.le o,Desk.clockOn,Desk.clock,
    (h.D.early gp k t w u.2.2).1,e,b,← mul_assoc,← sq,sign_sq,one_mul,add_sub_cancel]

variable [Print]

lemma thread : Ribbon.Site d i := by
  constructor
  · simp only [Print.chart_eq,Desk.patch]
    exact .of_forall h.D.birth_zero
  · intro t ht
    simp only [Print.chart_eq,Desk.patch]
    change rad (h.D.birth t) ≐[mac] rad h.D.v.x ∧
      ‖h.D.birth t - h.D.v.x‖ ≲[mac] rad h.D.v.x * t ∧ _
    have k : t ≺[low] 1 := by rigrow [ht,margin_tick,low_light]
    refine ⟨?_,?_, ((h.birth_jet k).mono h.length.2.1).mono_budget (low_light.trans light_mac)⟩
    · rigrow [(h.birth_local k).rad_eq,low_light,light_mac]
    · rigrow [h.birth_near k,h.length,low_light,light_mac]
  · simp only [Print.chart_eq,Desk.patch]
    exact ev_forall.mpr fun _ => ev_imp.mpr (h.aim_zero)
  · intro t q k w o p near early thin
    simp only [Print.chart_eq,Desk.patch]
    exact h.localHit o p near early thin

variable {k : Hy Half} {z y : Hy (V 4)}

lemma sees (s : Ev (sees d i k z y)) :
    h.Scope k z ∧ Ev (h.D.ψ z = y) := by
  refine ⟨h.scope s.right.left s.right.right.left,?_⟩
  simpa only [Print.chart_eq,Desk.patch] using s.right.right.right

lemma sight (s : Ev (Bench.sees d i k z y)) :
    Ribbon.Ray d i k z y ((chart d i).emit k z) ((chart d i).shoot k z) := by
  obtain ⟨v,e⟩ := h.sees s
  simp only [ConePatch.emit,ConePatch.shoot,Print.chart_eq,Desk.patch]
  change Ribbon.Ray _ _ _ _ _ v.x v.p
  have t : Ev (y 0 = v.q) := (e.and v.projection).mono fun g => g.1 ▸ g.2.time
  constructor
  · exact v.unit
  · exact v.arc.congr (.of_forall rfl) (.of_forall rfl) (t.mono Eq.symm)
  · filter_upwards [t,e,v.value] with _ t e p
    rw [t]; exact p.symm.trans e
  · exact (t.and v.seg).mono fun g => g.1.symm ▸ g.2
  · rigrow [t,v.stride_specs]
  · have w : Ev (y 0 - v.x 0 = v.q - v.x 0) := t.mono (congrArg (· - _))
    rigrow [w,v.stride_specs,v.y_size,e.mono (congrArg rad),v.tail_eq,light_mac]
  · filter_upwards [t,v.projection] with _ t g
    rw [t,Print.chart_eq]
    exact ⟨_,g.pitch,g.pull⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Station
