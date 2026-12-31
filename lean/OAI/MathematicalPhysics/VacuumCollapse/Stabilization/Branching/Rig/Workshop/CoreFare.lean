module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreHandling
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Lower bounds for the radial differential

We use the Lens estimate in ticket coordinates to show the
event map still has an inverse with subpower cost, even far out.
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
open scoped Vec

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

/-! ## The sky launch map -/

namespace Desk.View

variable {D : Desk} {z : V 4} (h : D.View z)
include h

lemma listen {w} (nw : w ≠ 0) :
    dir (D.hear z (D.note z w)) = dir w := by
  rw [h.hear nw,dir_smul (h.pos nw)]

lemma tangent {w} (nw : w ≠ 0) (d : DifferentiableAt ℝ (D.note z) w) (u) :
    D.note z w ⬝ᵥ fderiv ℝ (D.note z) w u = 0 := by
  have e : (fun x => D.note z x ⬝ᵥ D.note z x) =ᶠ[𝓝 w] fun _ => (rad (D.N z))⁻¹ ^ 2 := by
    filter_upwards [eventually_ne_nhds nw] with x nx
    rw [← rad_sq,eq_inv_of_mul_eq_one_left (h.unit nx)]
  have k : HasTan w u (D.note z) _ := .of_diff d
  have g := (k.dot k).eq
  rw [e.fderiv_eq,fderiv_const_apply,dotProduct_comm _ (D.note z w)] at g
  rw [_root_.zero_apply] at g
  linarith only [g]

end Desk.View

namespace Desk

def listener (D : Desk) (z : V 4) (p : V 3) := dir (D.hear z (D.v.L⁻¹ • p))

lemma View.returning {D : Desk} {z : V 4} (h : D.View z)
    {w} (ow : rad w = 1) (d : DifferentiableAt ℝ (D.note z) w)
    (dl : DifferentiableAt ℝ (D.listener z) (D.v.L • D.note z w))
    {u} (t : w ⬝ᵥ u = 0) :
    fderiv ℝ (D.listener z) (D.v.L • D.note z w)
      (D.v.L • fderiv ℝ (D.note z) w u) = u := by
  have n := rad_one_ne ow
  have e : (fun x => D.listener z (D.v.L • D.note z x)) =ᶠ[𝓝 w] dir := by
    filter_upwards [eventually_ne_nhds n] with _ nx
    rw [listener,inv_smul_smul₀ h.length.ne',h.listen nx]
  have f := (HasTan.const w u D.v.L).smul (.of_diff d)
  simp only [zero_smul,zero_add] at f
  have k := (f.comp (.of_diff dl)).eq
  rw [← k,e.fderiv_eq,fderiv_dir n]
  simp [dir,ow,t]

end Desk

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable [CurvatureAPI] {z : Hy (V 4)} (gz : ‖z‖ ≺[low] 1)
  {w : Hy (V 3)} (ow : Ev (rad w = 1))
include gz ow

lemma listen_jet :
    AllJetAt low 1 (h.D.listener z) (h.D.v.L • h.D.note z w) := by
  let p : Hy (V 3) := h.D.v.L • h.D.note z w
  let P : Hy (V 3 → V 3) := fun v => h.D.v.L⁻¹ • v
  have e : Ev (P p = h.D.note z w) := h.vp.mono fun l => inv_smul_smul₀ l.ne' _
  have k := (h.view gz).and (ow.mono rad_one_ne)
  have f := k.mono fun p => p.1.unit p.2
  have n : Ev (P p ≠ 0) := (k.and e).mono fun g => g.2.symm ▸ g.1.1.note_ne g.1.2
  have l : rad (h.D.N z) ≐[low] h.D.v.L := by rigrow [(h.N_local gz).rad_eq,h.length]
  have j := h.air.symbol le_rfl (X:=fun _ => h.D.N z) (z:=p) (h.N_local gz).right n l
    (b:=h.D.v.L⁻¹) (by rigrow [e,f,l]) (.const (by rigrow [l]))
    (by unfold P p; rijet [f,l])
  have u : AllJetAt low h.D.v.L⁻¹ (fun v => h.D.hear z (P v)) p := by
    unfold Desk.hear
    rijet [j.1,(h.JN_jet gz).val]
  have b : rad (h.D.hear z (P p)) ≐[low] h.D.v.L⁻¹ := by
    have g : Ev (h.D.hear z (P p) = h.D.factor z w • w) :=
      (k.and e).mono fun g => by rw [g.2,g.1.1.hear g.1.2]
    unfold Desk.factor at g
    rigrow [g,ow,l,h.key_size gz ow]
  exact jet_dir u (by rigrow [b,h.vp]) b.2

lemma sky_diff :
    Ev (DifferentiableAt ℝ (h.D.note z) w) := by
  have j : AllJetAt low h.D.v.L⁻¹ (h.D.note z) w :=
    .comp_left (f:=fun w => (z,w)) (g:=fun u => h.D.note u.1 u.2)
      (by rijet [ow,gz]) (h.note_jet gz ow)
  exact (j 1).cd.mono (fun d => d.differentiableAt (by simp))

lemma sky_lower {u : Hy (V 3)} (t : Ev (w ⬝ᵥ u = 0)) :
    ‖u‖ ≲[low] h.D.v.L * ‖fderiv ℝ (h.D.note z) w u‖ := by
  have j := h.listen_jet gz ow
  have e : Ev (fderiv ℝ (h.D.listener z) (h.D.v.L • h.D.note z w)
      (h.D.v.L • fderiv ℝ (h.D.note z) w u) = u) := by
    filter_upwards [h.view gz,ow,h.sky_diff gz ow,(j 1).cd,t] with _ v o d c t using
      v.returning o d (c.differentiableAt (by simp)) t
  rigrow [e,j.fderiv.val]

end Station

/-! ## Differential on an emission slice -/

namespace Desk

variable (D : Desk) (k : Half)

lemma radial (t : ℝ) (w : V 3) (a : ℝ)
    (d : DifferentiableAt ℝ (D.clockOn k) (t,w,a)) (b : ℝ) :
    fderiv ℝ (D.clockOn k) (t,w,a) (0,0,b) = k.sign * D.pace k t w a * b := by
  have k0 : HasDerivAt (fun x => (t,w,x)) (0,0,1) a :=
    (hasDerivAt_const ..).prodMk ((hasDerivAt_const ..).prodMk (hasDerivAt_id' _))
  have f : HasDerivAt (fun x => D.clockOn k (t,w,x))
      (fderiv ℝ (D.clockOn k) (t,w,a) (0,0,1)) a :=
    d.hasFDerivAt.comp_hasDerivAt (f:=fun x => (t,w,x)) a k0
  rw [← f.unique (D.clock_deriv k t w a),mul_comm,← smul_eq_mul,← map_smul]
  simp

lemma sky (t : ℝ) (w : V 3) (a : ℝ)
    (r : Reach D.g (D.birth t) (D.aim t w) (D.clock k t w a))
    (n : DifferentiableAt ℝ (D.aim t) w)
    (d : DifferentiableAt ℝ (D.clockOn k) (t,w,a))
    (y : DifferentiableAt ℝ (D.eventOn k) (t,w,a))
    (u : V 3) (b : ℝ) :
    fderiv ℝ (D.eventOn k) (t,w,a) (0,u,b) =
      offset D.g (D.birth t) (D.aim t w) (D.clock k t w a)
        0 (fderiv ℝ (D.aim t) w u) (fderiv ℝ (D.clockOn k) (t,w,a) (0,u,b)) := by
  have i := HasTan.id (w,a) (u,b)
  have c := (HasTan.const _ _ t).prod i
  rw [← (c.comp (.of_diff y)).eq]
  exact (pos_tan (X:=fun _ => D.birth t) (P:=fun s => D.aim t s.1)
    (Q:=fun s => D.clockOn k (t,s)) (z:=(w,a)) r (.const ..)
    (i.fst.comp (.of_diff n)) (c.comp (.of_diff d))).eq

end Desk

namespace Station.Pass

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} {h : Station d i}
variable {k : Hy Half} {t a : Hy ℝ} {w : Hy (V 3)} (v : h.Pass k t w a)
include v

variable [CurvatureAPI]

def dq (v : h.Pass k t w a) : Hy (Ticket →L[ℝ] ℝ) :=
  fderiv ℝ (h.D.clockOn k) v.point

def dy' (v : h.Pass k t w a) : Hy (Ticket →L[ℝ] V 4) :=
  fderiv ℝ (h.D.eventOn k) v.point

lemma dy'_norm : ‖v.dy'‖ ≲[subp] rad v.y := v.y_jet.fderiv.val
lemma dq_norm : ‖v.dq‖ ≲[subp] rad v.y := v.q_jet.fderiv.val

lemma diff_y : Ev (DifferentiableAt ℝ (h.D.eventOn k) v.point) :=
  (v.y_jet 1).cd.mono fun d => d.differentiableAt (by simp)

lemma diff_q : Ev (DifferentiableAt ℝ (h.D.clockOn k) v.point) :=
  (v.q_jet 1).cd.mono fun d => d.differentiableAt (by simp)

lemma time_dy' (u : Hy Ticket) : Ev (v.dy' u 0 = v.dq u) := by
  filter_upwards [v.diff_y] with _ d
  exact ((HasTan.of_diff d).eval 0).eq.symm

variable (far : 1 ≲[light] a)
include far

omit [CurvatureAPI] in
lemma lob : v.toToken.Launch := v.launch.resolve_left (by rigrow [far])

lemma old : Ev (0 ≤ age v.x v.q) ∧ 1 ≲[light] min 1 (age v.x v.q) := by
  have e := x_pos v.x_local.right
  have g : Ev (0 ≤ age v.x v.q ∧
      (|v.q-v.x 0|/rad v.x) / (1+|v.q-v.x 0|/rad v.x) ≤ age v.x v.q) := by
    filter_upwards [e] with _ p
    unfold age
    generalize hy : |v.q-v.x 0|/rad v.x = y
    have z : 0 ≤ y := by rw [← hy]; positivity
    rw [show y/(1+y) = 1-(1+y)⁻¹ by field_simp; ring]
    exact ⟨Real.log_nonneg (by linarith),Real.one_sub_inv_le_log_of_pos (by positivity)⟩
  rigrow [g,e,v.stride_specs,far,v.tick,v.nonneg,v.nonneg.mono Real.one_le_exp,low_light]

omit far in
lemma glide_size : ‖glide h.D.g v.x v.p v.q‖ ≲[spare] 1 := by
  have g := h.bank.model.speed v.land.loc (v:=glide h.D.g v.x v.p v.q)
    (v.reach.mono fun r => (tang_null r.reverse.regular.sliced r.reverse.nonzero).le)
  exact g.1

lemma sees {u : Hy (V 3)} (tu : Ev (w ⬝ᵥ u = 0)) (b : Hy ℝ) :
    rad v.y * ‖u‖ ≲[subp] ‖v.dy' (0,u,b)‖ := by
  let dp : Hy (V 3) := fderiv ℝ (h.D.aim t) w u
  let dx : Hy (V 3) := (phaseD (Bichar.ray h.D.g) (v.x 0) (sp v.x,v.p) v.q (0,dp)).1
  have p := pinned v.tiny
  have n := h.sky_diff p v.one
  have e : Ev (tx 0 dx = v.dy' (0,u,b) - v.dq (0,u,b) • glide h.D.g v.x v.p v.q) := by
    filter_upwards [v.diff_y,v.diff_q,v.reach,n] with _ y q r n
    exact eq_sub_of_add_eq ((h.D.sky k t w a r n q y u b).trans (offset_ang r _ _)).symm
  have sx : ‖dx‖ ≲[spare] ‖v.dy' (0,u,b)‖ := by
    have z : Ev (sp (tx 0 dx) = dx) := .of_forall (sp_tx ..)
    rigrow [z,e,v.glide_size,v.time_dy' (0,u,b),component (v.dy' (0,u,b)) 0]
  have us : ‖u‖ ≲[low] h.D.v.L * ‖dp‖ := h.sky_lower p v.one tu
  have l : Ev (rad v.x * ‖dp‖ * min 1 (age v.x v.q) ≤
      cost budget (rate S) v.x v.q * (‖dx‖ / rad v.y)) := by
    filter_upwards [n,(v.lob far).lens v.seg,h.view p,v.one] with _ n lens view o using
      lens _ (view.tangent (rad_one_ne o) n u)
  have c := cost_bound (B:=budget) (by rigrow [B_tick,low_subp]) (.refl _) v.age_cut
  rigrow [c,l,sx,us,v.old far,v.tick,spare_low,low_light,light_mac,mac_subp]

lemma climbs {u : Hy (V 3)} (tu : Ev (w ⬝ᵥ u = 0)) (b : Hy ℝ) :
    rad v.y * ‖((0,u,b) : Ticket)‖ ≲[subp] ‖v.dy' (0,u,b)‖ := by
  have e : Ev (k.sign * h.D.pace k t w a * b = v.dq (0,u,b) - v.dq (0,u,0)) :=
    v.diff_q.mono fun q => by
      rw [← map_sub,← h.D.radial k t w a q b]
      simp [dq,point]
  rigrow [e,v.time_dy' (0,u,b),component (v.dy' (0,u,b)) 0,
    v.pace,v.radius_eq,sign_unit k,light_mac,mac_subp,v.sees far tu b,v.dq_norm]

lemma lower {s : Hy ℝ} {u : Hy (V 3)} {b : Hy ℝ} (tu : Ev (w ⬝ᵥ u = 0))
    (c : rad v.y * s ≲[subp] ‖v.dy' (s,u,b)‖) :
    rad v.y * ‖(s,u,b)‖ ≲[subp] ‖v.dy' (s,u,b)‖ := by
  have e : Ev (v.dy' (0,u,b) = v.dy' (s,u,b)-v.dy' (s,0,0)) :=
    .of_forall (by intro; rw [← map_sub]; simp)
  rigrow [v.climbs far tu b,c,e,v.dy'_norm]

end Station.Pass

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
