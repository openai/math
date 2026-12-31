module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreBearing
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Optical region of the chart

At a point in the tube near the cone, the ray route is valid.
Here we establish the optical identities, and (at large radius)
the size, jet and invertibility estimates.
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

lemma Desk.cone_image (D : Desk) (p : 0 < D.r)
    {k : Half} {z : V 4} (c : OnCone k D.r z)
    (reach : Reach D.g (D.birth (s k z)) (D.aim (s k z) (bearing k z)) (D.clockOn k (route k z)))
    (view : D.View (pin (s k z)))
    (note : DifferentiableAt ℝ (fun t => D.note t.1 t.2) (pin (s k z),bearing k z))
    (dq : DifferentiableAt ℝ (D.clockOn k) (route k z))
    (pace : 0 < D.pace k (s k z) (bearing k z) (ρ z)) :
    D.Image D.ψ z (pin (s k z)) (bearing k z) (D.clockOn k (route k z)) := by
  have r (u) : HasTan z u (route k) _ := .of_diff (route_diff k c.pos)
  have y (u) := ((r u).fst.smul (.const _ _ e₀))
  simp only [smul_zero,add_zero] at y
  have q (u) := (r u).comp (.of_diff dq)
  refine image (y:=fun z => pin (s k z)) (q:=fun z => D.clockOn k (route k z))
    (c.eventually.mono fun _ g => D.cone p g) view c.unit reach note
    (y 0).diff (r 0).snd.fst.diff (q 0).diff ?_ ?_
  · intro u
    erw [(y u).eq,route_s k c.pos]
    simp [e₀,sp_smul]
  · erw [(y _).eq,(r _).snd.fst.eq,(q _).eq,route_ray k c.pos,D.radial _ _ _ _ dq]
    cases k <;> simpa using pace

namespace Station
open scoped Vec

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

structure Scope (k : Hy Half) (z : Hy (V 4)) : Prop
    extends Pass h k (s k z) (bearing k z) (ρ z) where
  mem : Ev (z ∈ Ω d i)
  cone : Ev (OnCone k r z)
  label : Ev (|s k z| < δ)
  side : Ev (rad z < 12*δ) ∨ toToken.Launch

variable {k : Hy Half} {z : Hy (V 4)}

lemma scope [CurvatureAPI] (m : Ev (z ∈ Ω d i)) (c : Ev (OnCone k r z)) :
    h.Scope k z := by
  have ℓ : Ev (|s k z| < δ) := by
    filter_upwards [Ω_label,m,c] with _ f m c using f _ _ _ m _ c
  have sz : Ev (ρ z ≤ rad z) := .of_forall (ρ_le_rad _)
  have t : h.Token k (s k z) (bearing k z) :=
    ⟨by rigrow [ℓ,margin_tick,low_light],c.mono OnCone.unit⟩
  have p := c.mono OnCone.pos
  have rng : ρ z ≲ T := by
    have l : Ev (ρ z ≤ 13*T) := by
      filter_upwards [Ω_bound,m] with _ b m using (ρ_le_R r z).trans (b _ _ _ m)
    rigrow [p,l]
  by_cases b : Ev (rad z < 12*δ)
  · have e : ρ z ≺[light] 1 := by rigrow [margin_tick,b,p,sz]
    have l : Ev (ρ z < 1) := by rigrow [e]
    exact ⟨⟨t,p,rng,l.mono (fun l _ => l),.inl e⟩,m,c,ℓ,.inl b⟩
  have j : Ev (z ∈ (tube d i 4).side k) := by
    filter_upwards [Ω_far,m,c,ev_not.mpr b] with _ f m c b
    obtain ⟨_,j,u⟩ := f _ _ _ m (not_lt.mp b)
    rwa [c.unique u]
  have l : t.Launch :=
    ⟨h.birth_local t.tiny,h.aim_launch t.one (j.mono fun g => g.2.2.2) t.tiny⟩
  refine ⟨⟨t,p,rng,?_,.inr l⟩,m,c,ℓ,.inr l⟩
  filter_upwards [j] with _ j f
  simpa [tube,Beam.tube,ite_eq_left f] using j.2.2.1

lemma far_scope [CurvatureAPI] (m : Ev (z ∈ Ω d i)) (g : 1 ≲[light] ‖z‖) :
    ∃ k : Hy Half, h.Scope k z := by
  obtain ⟨k,c⟩ := ev_exists.mp (Ω_far.mp ((m.and
    (show Ev (12*δ ≤ rad z) by rigrow [g,margin_tick])).mono fun g f => f _ _ _ g.1 g.2))
  exact ⟨k,h.scope m c.right⟩

namespace Scope

variable {h} (v : h.Scope k z)
include v

lemma proj : Ev (h.D.ψ =ᶠ[𝓝 z] h.D.full k) :=
  (r_pos.and v.cone).mono fun g => g.2.eventually.mono fun _ c => h.D.cone g.1 c

lemma value : Ev (h.D.ψ z = v.y) := v.proj.mono fun g => g.self_of_nhds

lemma narrow : s k z ≺[light] 1 := by rigrow [v.label,margin_tick]

lemma sizes : R r z ≐ ρ z ∧ ρ z ≐ ‖z‖ := by
  rigrow [cone_sizes r_pos v.cone,(show Ev (ρ z ≤ rad z) from .of_forall (ρ_le_rad _)),
    (show Ev (rad z ≤ R r z) from .of_forall (rad_le_R ..))]

lemma tail_eq : Ev (1 ≤ tail r z) ∧ tail r z ≐ Real.exp (ρ z) := by
  have d : Ev (|R r z / √2 - ρ z| ≤ |r| + |s k z|) := .of_forall (age_diff ..)
  have e : Ev (-1 ≤ R r z / √2 - ρ z ∧ R r z / √2 - ρ z ≤ 1) := by
    tempoR [d,v.narrow]
  refine ⟨.of_forall (one_le_tail ..),?_⟩
  have u := e.mono fun g => And.intro (Real.exp_le_exp.mpr g.1) (Real.exp_le_exp.mpr g.2)
  simp only [Real.exp_sub] at u
  unfold tail
  rigrow [u,Real.exp_pos (-1)]

variable [CurvatureAPI]

lemma projection :
    Ev (h.D.Image h.D.ψ z (pin (s k z)) (bearing k z) v.q) := by
  have a := pinned v.tiny
  filter_upwards [v.cone,r_pos,v.reach,h.view a,(h.note_jet a v.one 1).cd,
    v.diff_q,v.pace.1] with _ c p r g n d m using
      h.D.cone_image p c r g (n.differentiableAt (by simp)) d m

lemma y_size : rad (h.D.ψ z) ≐[light] h.D.v.L * tail r z := by
  rigrow [v.value.mono (congrArg rad),v.radius_eq,v.tail_eq]

lemma diff : Ev (DifferentiableAt ℝ h.D.ψ z) := v.projection.mono Desk.Image.diff

variable (far : 1 ≲[light] ‖z‖)
include far

omit [CurvatureAPI] in
lemma big : 1 ≲[light] ρ z ∧ R r z ≐[subp] 1 := by
  rigrow [v.sizes,far,Ω_R v.mem,light_mac,mac_subp]

lemma displacement :
    ‖h.D.ψ z - h.D.v.x‖ ≐[light] h.D.v.L * tail r z := by
  have n : ‖v.x-h.D.v.x‖ ≺[light] h.D.v.L := by
    rigrow [h.birth_near v.tiny,h.vp,v.narrow,low_light]
  have e : Ev (h.D.ψ z - h.D.v.x = v.y-v.x + (v.x-h.D.v.x)) :=
    v.value.mono fun g => by rw [g]; abel
  have l : Ev (‖v.y-v.x‖ ≤ ‖h.D.ψ z-h.D.v.x‖+‖v.x-h.D.v.x‖) :=
    v.value.mono fun g => by
      rw [g,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]; exact dist_triangle_right ..
  rigrow [n,e,l,v.motion,v.stride_specs,v.big far,v.tail_eq,low_light,v.pos_a]

lemma ψ_jet : AllJetAt subp (h.D.v.L * tail r z) h.D.ψ z := by
  have a := (route_reg subp r_pos v.cone (Ω_R v.mem)).plot (p:=fun z => z) r_pos
    (.of_forall rfl) (by rijet [v.big far,v.sizes])
  refine ((a.comp_left v.y_jet).congr v.proj).mono ?_
  rigrow [v.radius_eq,v.tail_eq,light_mac,mac_subp]

omit far in
lemma terminal_size : ‖terminal h.D.g v.x v.p v.q‖ * rad v.y ≐[subp] 1 :=
  v.arc.terminal_size (h.air.mono low_subp)

lemma dψ (u : Hy (V 4)) :
    h.D.v.L * tail r z * ‖u‖ ≲[subp] ‖fderiv ℝ h.D.ψ z u‖ := by
  let t : Hy Ticket := fderiv ℝ (route k) z u
  have y : Ev (fderiv ℝ h.D.ψ z u = v.dy' t) := by
    filter_upwards [v.proj,v.pos_a,v.diff_y] with _ e p d
    rw [e.fderiv_eq]
    exact ((HasTan.of_diff (route_diff k p)).comp (.of_diff d)).eq
  have r : Ev (terminal h.D.g v.x v.p v.q ⬝ᵥ fderiv ℝ h.D.ψ z u =
      h.D.pitch (pin (s k z)) (bearing k z) * t.1) :=
    (v.projection.and v.pos_a).mono fun g => by rw [route_s k g.2]; exact g.1.phase u
  have k0 : rad v.y * t.1 ≲[subp] ‖v.dy' t‖ := by
    rigrow [r,y,h.pitch (pinned v.tiny) v.one,low_subp,v.terminal_size]
  have l : rad v.y * ‖t‖ ≲[subp] ‖v.dy' t‖ :=
    v.toPass.lower (s:=t.1) (u:=t.2.1) (b:=t.2.2) (v.big far).1
      (v.pos_a.mono fun p => route_tangent k p u) k0
  have j : AllJetAt subp 1 (embark k) v.point := by
    unfold embark put; rijet [v.size,sign_unit k]
  have e : Ev (fderiv ℝ (embark k) v.point t = u) :=
    (v.pos_a.and (j 1).cd).mono fun g => route_lower k g.1 u (g.2.differentiableAt (by simp))
  rigrow [y,l,e,j.fderiv.val,v.radius_eq,v.tail_eq,light_mac,mac_subp]

end Scope
end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
