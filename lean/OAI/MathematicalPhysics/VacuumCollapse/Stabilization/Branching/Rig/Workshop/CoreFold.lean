module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreZig
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreDoor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Near region of the chart

At short range the ray course in cone coordinates is also given by one
of the plane charts. In particular the near estimates for (i) the plane
and (ii) the cone chart both come from third order accuracy of the plane.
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

namespace Desk

variable (D : Desk) {k : Half} {z : V 4}

lemma screen_bearing (hz : 0 < ρ z) :
    screen (bearing k z) z = pin (s k z) := by
  let w := bearing k z
  let s := Pulse.s k z
  let a := ρ z
  change screen w z = pin s
  rw [← put_s k z]
  have u : rad w = 1 := rad_bearing k hz
  change screen w (put k s a w) = _
  rw [screen,put,sp_tx,dotProduct_smul,← rad_sq,u,one_pow,smul_eq_mul,mul_one,
    pin,e₀,← tx_smul,← tx_sub,← tx_smul]
  simp

lemma as_plane (hz : 0 < ρ z) (g : ρ z < D.γ) :
    D.full k z = D.page (bearing k z) z := by
  rw [page,dir,rad_bearing k hz,inv_one,one_smul,plane,screen_bearing hz]
  change D.project _ _ (D.clock k (s k z) (bearing k z) (ρ z)) = _
  rw [D.clock_early (hz.trans g) _ _ _ g,put_s]; rfl

end Desk

lemma one_bearing {w : V 3} (hw : rad w = 1) : w ∈ bearings :=
  show rad w ∈ Ioo _ _ from by rw [hw]; constructor <;> norm_num

section
variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind]
  {z : Hy (V 4)} (gz : ‖z‖ ≺[light] 1)
include gz

omit [Kind] in
lemma tiny_R :
    R r z ≺[light] 1 ∧ R r z ≺[low] 1 := by
  have w : Ev (0 < R r z ∧ R r z ≤ |r| + rad z) :=
    r_pos.mono fun p => ⟨R_pos p _,R_le ..⟩
  have g : rad z ≺[light] 1 := by rigrow [gz]
  tempoR [w,g,low_light,light_mac]

omit [Zoom] [Depth] [Early] [Slow] [Kind] in
lemma tiny_ρ : Ev (ρ z < γ) := by
  rigrow [(show Ev (ρ z ≤ rad z) from .of_forall (ρ_le_rad _)),gz,γ_tick]

end

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable [CurvatureAPI] {z : Hy (V 4)} (gz : ‖z‖ ≺[light] 1)
include gz

lemma full_error {k : Hy Half} (e : Ev (eye r k z)) :
    Pulse.Reg low r (h.D.v.L * R r z^3) (fun y => h.D.full k y - h.D.N y) z := by
  have p : Ev (0 < ρ z) := (r_pos.and e).mono fun g => (g.2.sees g.1).2.1
  have b := p.mono fun p => one_bearing (rad_bearing k p)
  have j : Pulse.Reg low r (h.D.v.L * R r z^3)
      (fun y => h.D.page (bearing k y) y - h.D.N y) z :=
    (h.page_third b (tiny_R gz).2 (by rigrow []) (.of_forall (by simp [disk]))
      (mask_reg _ r_pos e).2.jet (reg_id _ r_pos z).jet).mono (by rigrow [])
  exact j.congr ((p.and (tiny_ρ gz)).mono fun g =>
    (continuous_ρ.continuousAt.eventually (Ioo_mem_nhds g.1 g.2)).mono
      fun _ q => congrArg (· - _) (h.D.as_plane q.1 q.2))

lemma ψ_error :
    Pulse.Reg low r (h.D.v.L * R r z^3) (fun y => h.D.ψ y - h.D.N y) z := by
  simp only [Desk.ψ,add_sub_cancel_left]
  exact blend_reg low r_pos (fun _ => h.full_error gz)

lemma caliber_ψ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Hy E} {p : Hy (E → V 4)} (gt : ‖t‖ ≲[low] 1)
    (ep : Ev (p t = z)) (jp : AllJetAt low (R r z) p t) :
    h.Caliber (R r z) t p (fun u => h.D.ψ (p u)) (fun u => h.D.J h.D.ψ (p u)) :=
  h.caliber (f:=fun _ => h.D.ψ) (tiny_R gz).2
    (r_pos.mono fun g => (R_pos g z).ne') gt jp
    ((h.ψ_error gz).plot r_pos (by simpa using ep) (by rijet [jp,gt]))

lemma ψ_diff : Ev (DifferentiableAt ℝ h.D.ψ z) := by
  filter_upwards [(h.ψ_error gz).cd r_pos 1] with _ c
  simpa using! (c.differentiableAt (by simp)).fun_add
    (h.D.N_cd.contDiffAt.differentiableAt (by simp))

omit gz in
lemma head_ψ : h.Head light h.D.ψ := by
  intro z gz
  refine ⟨h.ψ_diff gz,(h.caliber_ψ gz (t:=(0:Hy ℝ)) (p:=fun _ => z)
    (by rigrow []) (.of_forall rfl) ?_).linear_error⟩
  rijet [(show Ev (rad z ≤ R r z) from .of_forall (rad_le_R ..))]

omit [CurvatureAPI] gz in
lemma ψ_zero : Ev (h.D.ψ 0 = h.D.v.x) :=
  r_pos.mono fun p => (h.D.off_zero p).self_of_nhds.trans h.D.N_zero

lemma near_ψ :
    ‖h.D.ψ z - h.D.v.x‖ ≐[low] h.D.v.L * ‖z‖ ∧ Local light h.D.v.x (h.D.ψ z) := by
  have f := h.head_ψ.chord gz (y:=0) (by rigrow [])
  simp only [sub_zero] at f
  have e : Ev (h.D.ψ z - h.D.ψ 0 = h.D.ψ z - h.D.v.x) := h.ψ_zero.mono fun g => by rw [g]
  exact ⟨by rigrow [f,e],⟨by rigrow [f,e,h.length,gz,low_light]⟩⟩

end Station

def Desk.leaf (D : Desk) (n : V 3) := D.locate n ∘ D.ψ

/-! ## Plane change of coordinates -/

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable {h} in
lemma Head.linear {β : Budget} {f : Hy (V 4 → V 4)} (g : h.Head β f)
    (e : Ev (f 0 = h.D.v.x)) {z : Hy (V 4)} (gz : ‖z‖ ≺[β] 1) :
    Ev (‖h.D.read (f z - h.D.v.x) - z‖ ≤ 0.0001 * ‖z‖) := by
  have s : Ev (∀ y ∈ segment ℝ z 0, DifferentiableAt ℝ f y ∧
      ‖h.D.read.comp (fderiv ℝ f y) - ContinuousLinearMap.id ℝ (V 4)‖ ≤ 0.0001) :=
    ev_forall.mpr fun y => ev_imp.mpr fun m =>
      (g (by rigrow [seg m,gz])).1.and (by rigrow [g.error (z:=y) (by rigrow [seg m,gz])])
  filter_upwards [s,e] with _ s e
  have w := (convex_segment z 0).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun _ m => ((Head.deriv (D:=h.D) (y:=h.D.v.x) (s _ m).1).sub (hasFDerivAt_id _)).hasFDerivWithinAt)
    (fun _ m => (s _ m).2) (right_mem_segment ..) (left_mem_segment ..)
  simpa [e] using w

variable [CurvatureAPI] {n : Hy (V 3)} {z : Hy (V 4)} (bn : Ev (n ∈ bearings))
  (gz : ‖z‖ ≺[light] 1)
include bn gz

lemma leaf : Ev (h.D.page n (h.D.leaf n z) = h.D.ψ z) ∧ ‖h.D.leaf n z‖ ≺[light] 1 :=
  h.locate bn (h.near_ψ gz).2

lemma leaf_near : Ev (rad (h.D.leaf n z-z) ≤ rad z / 100) := by
  obtain ⟨e,g⟩ := h.leaf bn gz
  have a := h.head_ψ.linear h.ψ_zero gz
  have b := (h.head_page bn).linear (.of_forall (by intro; exact h.D.plane_zero))
    (z:=h.D.leaf n z) (by rigrow [g,low_light])
  filter_upwards [a,b,e] with _ a b e
  rw [e] at b
  generalize h.D.leaf n z = y, h.D.read _ = x at *
  have w : ‖y-z‖ ≤ ‖x-z‖+‖x-y‖ := by simpa [sub_sub_sub_cancel_left] using norm_sub_le (x-z) (x-y)
  have v : ‖y‖ ≤ ‖y-z‖+‖z‖ := by simpa using norm_add_le (y-z) z
  have r := rad_le (y-z)
  norm_num at r
  rw [show √(4:ℝ)=2 by rw [Real.sqrt_eq_cases]; norm_num] at r
  linarith only [r,w,v,a,b,norm_le_rad z,norm_nonneg z]

lemma leaf_error :
    AllJetAt low (R r z ^ 3) (fun p : V 3 × V 4 =>
      h.D.leaf p.1 (z + R r z • p.2) - (z + R r z • p.2)) (n,0) := by
  let P : Hy (V 3 × V 4 → V 3) := Prod.fst
  let Y : Hy (V 3 × V 4 → V 4) := fun p => z + R r z • p.2
  let t : Hy (V 3 × V 4) := (n,0)
  have gt : ‖t‖ ≲[low] 1 := by unfold t; rigrow [(bearing_band bn).1]
  have ey : Ev (Y t = z) := .of_forall (by simp [Y,t])
  have jp : AllJetAt low 1 P t := by unfold P; rijet [gt]
  have jy : AllJetAt low (R r z) Y t := by
    unfold Y; rijet [gt,(show Ev (rad z ≤ R r z) from .of_forall (rad_le_R ..))]
  have tiny := tiny_R gz
  have a := h.caliber_ψ gz gt ey jy
  have b := h.caliber_page tiny.2 (r_pos.mono (fun g => (R_pos g z).ne')) gt jy (p:=P) bn jp
  have k := a.error.sub b.error
  simp only [sub_sub_sub_cancel_right] at k
  have j := h.locate_sub (p:=P) bn
    ⟨by rigrow [a.position.val,tiny,h.length,low_light]⟩
    ⟨by rigrow [b.position.val,tiny,h.length,low_light]⟩ jp a.jet b.jet k
  refine j.congr ?_
  filter_upwards [h.locate_page,bn,h.door (z:=Y t) (by rigrow [ey,gz])] with _ g b m
  have p : ContinuousAt P t := continuousAt_fst
  have y : ContinuousAt Y t := by unfold Y; fun_prop
  filter_upwards [p.eventually (bearings_open.eventually_mem b),
    y.eventually (Metric.isOpen_ball.eventually_mem m)] with _ b m
  exact congrArg (Sub.sub _) (g _ b m).symm

end Station

lemma Desk.Image.link {D : Desk} {f g a : V 4 → V 4} {z y w q}
    (hf : D.Image f z y w q) (hg : D.Image g z y w q)
    (e : a z = z) (d : DifferentiableAt ℝ a z) (l : g ∘ a =ᶠ[𝓝 z] f) :
    (jacmat a z)ᵀ *ᵥ tx 1 (-w) = tx 1 (-w) := by
  have k := fderiv_comp z (g:=g) (by rw [e]; exact hg.diff) d
  rw [l.fderiv_eq,e] at k
  have u (v) : ((jacmat a z)ᵀ *ᵥ tx 1 (-w)) ⬝ᵥ v = tx 1 (-w) ⬝ᵥ v := by
    rw [transpose_mulVec_dot,jacmat_mulVec]
    apply mul_left_cancel₀ hf.pitch.ne'
    rw [← hg.phase,← hf.phase,k]
    rfl
  funext i
  simpa using u (Pi.single i 1)

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable [CurvatureAPI] {n : Hy (V 3)} {k : Hy Half} {z : Hy (V 4)}
  (bn : Ev (n ∈ bearings)) (gz : ‖z‖ ≺[light] 1)
  (v : h.Scope k z) (en : Ev (dir n = bearing k z))
include bn gz v en

lemma leaf_station :
    Ev (h.D.leaf n z = z ∧
      (jacmat (h.D.leaf n) z)ᵀ *ᵥ tx 1 (-dir n) = tx 1 (-dir n)) := by
  have g := h.image (z:=z) (by rigrow [gz,low_light]) (bearing_band bn).2
  filter_upwards [v.projection,g,en,h.locate_page,bn,h.door gz,v.pos_a,tiny_ρ gz,
    h.locate_c1 bn (h.near_ψ gz).2] with _ f g e l b m p t d
  have w : v.q = h.D.N z 0 := (h.D.clock_early (p.trans t) _ _ _ t).trans (by rw [put_s])
  rw [w,← Desk.screen_bearing p,← e] at f
  have r : h.D.leaf n z = z := by
    rw [Desk.leaf,Function.comp_apply,f.value,← g.value]
    exact l _ b m
  exact ⟨r,f.link g r (d.1.comp _ f.diff) (f.diff.continuousAt.eventually d.2)⟩

end Station

lemma tiny_center [Zoom] [Depth] [Bench] [Brief] [Kind]
    {d : Hy Kit} {i : Hy Lift} {z : Hy (V 4)} (m : Ev (z ∈ center d i)) :
    ‖z‖ ≺[light] 1 := by rigrow [m.right,margin_tick]

lemma tiny_nook [Bench] [Brief] [Kind] {z : Hy (V 4)} (m : Ev (z ∈ nook)) :
    ‖z‖ ≺[light] 1 := by
  change Ev (rad z < 48 * δ) at m
  rigrow [m,margin_tick]

lemma center_open [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] :
    Ev (∀ d i, IsOpen (center d i)) :=
  Ω_open.mono fun o d i => (o d i).inter (isOpen_lt continuous_rad continuous_const)

namespace Station
open SmoothBranching.Extensions

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable [CurvatureAPI]

lemma nook_inj : Ev (∀ n ∈ bearings, InjOn (h.D.page n) nook) := by
  have e : Ev (nook ⊆ h.D.door) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun m => h.door (tiny_nook m)
  exact (h.door_inj.and e).mono fun p _ b => (p.1 _ b).mono p.2

variable (data : Ev ((chart d i).ψ = h.D.ψ ∧ (chart d i).plane = h.D.page))
include data

lemma into_leaf :
    Ev (∀ n ∈ bearings, ∀ z ∈ center d i, into d i n z = h.D.leaf n z ∧
      h.D.leaf n z ∈ nook) := by
  refine ev_forall.mpr fun n => ev_imp.mpr fun b => ev_forall.mpr fun z => ev_imp.mpr fun m => ?_
  have g := tiny_center m
  filter_upwards [data,h.nook_inj,b,m.right,(h.leaf b g).1,h.leaf_near b g] with _ e j b m l w
  have n' : h.D.leaf n z ∈ nook := by
    change rad _ < _
    have a := rad_add_le (h.D.leaf n z-z) z
    rw [sub_add_cancel] at a
    linarith only [a,w,m,rad_nonneg z]
  rw [into,e.1,e.2,Function.comp_apply,← l]
  exact ⟨(j _ b).leftInvOn_invFunOn n',n'⟩

lemma through {n : Hy (V 3)} {z : Hy (V 4)}
    (bn : Ev (n ∈ bearings)) (m : Ev (z ∈ center d i)) :
    Prism.Through d i n z := by
  have gz := tiny_center m
  have i0 := h.into_leaf data
  have j := (i0.and (bn.and m)).mono fun p => p.1 _ p.2.1 _ p.2.2
  refine ⟨j.mono fun p => p.1.symm ▸ p.2, ?_, ?_, ?_, ?_⟩
  · filter_upwards [data,j,(h.leaf bn gz).1] with _ e j l
    rw [j.1,e.1,e.2,l]
  · exact (j.and (h.leaf_near bn gz)).mono fun p => p.1.1.symm ▸ p.2
  · refine ((h.leaf_error bn gz).mono_budget (low_light.trans light_mac)).congr ?_
    filter_upwards [i0,bn,m,center_open] with _ i0 b m o
    have y : ContinuousAt (fun u : V 3 × V 4 => z+R r z • u.2) (n,0) := by fun_prop
    filter_upwards [continuousAt_fst.eventually (bearings_open.eventually_mem b),
      y.eventually ((o d i).eventually_mem (by simpa using m))] with _ b m
    exact congrArg (· - _) (i0 _ b _ m).1
  · refine ev_forall.mpr fun k => ev_imp.mpr fun c => ev_imp.mpr fun e => ?_
    filter_upwards [h.leaf_station bn gz (h.scope m.left c) e,i0,bn,m,center_open]
      with _ s i0 b m o
    have l : into d i n =ᶠ[𝓝 z] h.D.leaf n :=
      ((o d i).eventually_mem m).mono fun _ r => (i0 _ b _ r).1
    rwa [l.self_of_nhds,l.jacmat_eq]

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
