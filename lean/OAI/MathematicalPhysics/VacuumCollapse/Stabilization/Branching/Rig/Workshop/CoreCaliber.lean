module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CorePlane
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Tier
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Close to the normal coordinates

Suppose position and Jacobian match through the second jet. Here we
derive common consequences estimating the metric and pole field. We
work with plots: all jet errors estimated jointly in all variables of
the plot, at a scale where the coordinate plot has small jets.

Plane charts are the first example; later also the full cone charts
near the vertex.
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

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : Hy E} {z : Hy (E → V 4)} {σ : Hy ℝ}

lemma jet_total {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β : Budget} {a b : Hy ℝ} {x y : Hy (E → F)}
    (e : AllJetAt β a (fun u => x u - y u) t) (j : AllJetAt β b y t) (h : a ≲[β] b) :
    AllJetAt β b x t := by
  simpa only [sub_add_cancel] using (e.mono h).add j

lemma jet_triangle {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β : Budget} {a : Hy ℝ} {x y z : Hy (E → F)}
    (e : AllJetAt β a (fun u => x u - y u) t) (f : AllJetAt β a (fun u => y u - z u) t) :
    AllJetAt β a (fun u => x u - z u) t := by
  simpa only [sub_add_sub_cancel] using e.add f

lemma Mild.jet_sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Hy (V 4 → F)} (h : Mild f)
    {β : Budget} (c : spare ≤ β) {x y : Hy (E → V 4)}
    {r : Hy ℝ} (hx : Ev (x t ∈ X))
    (j : AllJetAt β (rad (x t)) x t)
    (tiny : r ≺[β] 1) (e : AllJetAt β (rad (x t) * r) (fun u => y u - x u) t) :
    AllJetAt β r (fun u => f (y u) - f (x u)) t := by
  let a : Hy ℝ := rad (x t)
  let p : Hy (E → V 4) := fun u => a⁻¹ • x u
  let q : Hy (E → V 4) := fun u => a⁻¹ • y u
  let g : Hy (V 4 → F) := fun v => f (a • v)
  have ha : Ev (0 < a) := x_pos hx
  have k : AllJetAt β 1 p t := by unfold p a; rijet [j]
  have d : AllJetAt β r (fun u => q u - p u) t := by
    simp only [q,p,← smul_sub,a]; rijet [e]
  have b (z : Hy (V 4)) (m : Ev (z ∈ segment ℝ (q t) (p t))) : AllJetAt β 1 g z := by
    have w : Ev (‖z - p t‖ ≤ ‖q t - p t‖) := by
      filter_upwards [m] with _ m
      rw [← dist_eq_norm_sub,← dist_eq_norm_sub]
      exact (convex_closedBall ..).segment_subset (by simp [Metric.mem_closedBall]) (by simp [Metric.mem_closedBall]) m
    have near : Local β (x t) (a • z) := by
      have i : Ev (a • (z - p t) = a • z - x t) :=
        ha.mono fun ha => by unfold p; rw [smul_sub,smul_inv_smul₀ ha.ne']
      exact ⟨by change _ ≺[β] a; rigrow [ha,i,w,d.val,tiny]⟩
    have ar : rad (a • z) ≐[β] a := near.rad_eq
    exact h.plot c near.right (by rijet [ar,ha])
  have l := d.comp_sub (jet_total d k (by rigrow [tiny])) k b
  simp only [one_mul] at l
  refine l.congr ?_
  filter_upwards [ha] with _ ha using .of_forall fun _ => by simp [g,p,q,smul_inv_smul₀ ha.ne']

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift}

namespace Station

/-- Near chart data at a plot of scale `σ`.
`J` is already divided by the vertex length. -/
structure Caliber (h : Station d i) (σ : Hy ℝ) (t : Hy E) (z x : Hy (E → V 4))
    (J : Hy (E → Mat 4 4)) : Prop where
  tiny : σ ≺[low] 1
  start : ‖t‖ ≲[low] 1
  plot : AllJetAt low σ z t
  error : AllJetAt low (h.D.v.L * σ^3) (fun u => x u - h.D.N (z u)) t
  offset : AllJetAt low (σ^2) (fun u => J u - h.D.J h.D.N (z u)) t

namespace Caliber
open scoped SmoothBranching.TangentTactic

variable {h : Station d i} {x : Hy (E → V 4)} {J : Hy (E → Mat 4 4)}
variable (j : h.Caliber σ t z x J)
include j

lemma near : ‖z t‖ ≺[low] 1 := by rigrow [j.plot.val,j.tiny]

lemma localN : Local low h.D.v.x (h.D.N (z t)) := h.N_local j.near

lemma local_x : Local low h.D.v.x (x t) :=
  j.localN.trans ⟨by rigrow [j.error.val,j.tiny,h.length,j.localN.rad_eq]⟩

lemma land : Land d i (x t) := h.near_land j.local_x

lemma radius : rad (x t) ≐[low] h.D.v.L := by rigrow [j.local_x.rad_eq,h.length]

lemma plot_one : AllJetAt low 1 z t := j.plot.mono (by rigrow [j.tiny])

lemma N_jet : AllJetAt low h.D.v.L (fun u => h.D.N (z u)) t :=
  j.plot_one.comp_left (h.N_jet (by rigrow [j.near]))

lemma jet : AllJetAt low h.D.v.L x t :=
  jet_total j.error j.N_jet (by rigrow [j.tiny])

lemma jacN : AllJetAt low 1 (fun u => h.D.J h.D.N (z u)) t :=
  j.plot_one.comp_left (h.JN_jet j.near)

lemma jac : AllJetAt low 1 J t := jet_total j.offset j.jacN (by rigrow [j.tiny])

lemma g_jet : AllJetAt low 1 (fun u => h.D.g (x u)) t :=
  h.mild.plot spare_low j.land.loc (j.jet.mono j.radius.2)

lemma composed {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Hy (V 4 → F)} (s : Mild f) :
    AllJetAt low (σ^3) (fun u => f (x u) - f (h.D.N (z u))) t :=
  s.jet_sub spare_low j.localN.right
    (j.N_jet.mono (by rigrow [j.localN.rad_eq,h.length]))
    (by rigrow [j.tiny])
    (j.error.mono (by rigrow [j.localN.rad_eq,h.length]))

variable [CurvatureAPI]

lemma quadratic :
    AllJetAt low (h.D.v.L * σ^2) (fun u => x u - h.D.v.z (z u)) t := by
  refine jet_triangle (j.error.mono (by rigrow [j.tiny])) ?_
  refine (Tier.second (a:=h.D.v.L) (f:=fun v => h.D.N v - h.D.v.z v)
    (by rigrow [j.tiny]) ?_ ?_ ?_ j.start j.plot).mono ?_
  · intro y gy
    unfold Vertex.z
    rijet [h.N_jet (z:=y) (by rigrow [gy,j.tiny]),h.length,h.sound.bound,gy,j.tiny]
  · exact .of_forall (by intro; simp [Desk.N_zero,Vertex.z])
  · filter_upwards [h.m0] with _ m
    apply ContinuousLinearMap.ext; intro u
    unfold Vertex.z
    tangent_deriv [Desk.N_tan]
    · simp [Coord.christApply_zero_left]
    · exact m
  · rigrow []

lemma position :
    AllJetAt low (h.D.v.L * σ) (fun u => x u - h.D.v.x) t := by
  refine jet_triangle (j.quadratic.mono (by rigrow [j.tiny])) ?_
  simp only [Vertex.z,add_sub_cancel_left]
  rijet [j.plot,h.sound.bound]

lemma linear_error : ‖J t - h.D.v.E‖ ≺[low] 1 := by
  have e : Ev (J t - h.D.v.E =
      (J t - h.D.J h.D.N (z t)) + (h.D.J h.D.N (z t) - h.D.v.E)) :=
    .of_forall (sub_add_sub_cancel ..).symm
  rigrow [e,j.offset.val,j.tiny,h.JN_near j.near]

lemma sound : Sound low (J t) :=
  h.sound.perturb j.linear_error

lemma metric_error :
    AllJetAt low (σ^2) (fun u => pull (h.D.g (x u)) (J u) - eta 4) t := by
  refine jet_triangle (y:=fun u => h.D.H h.D.N (z u)) ?_ ?_
  · have e (P Q g k : Mat 4 4) :
        pull g P - pull k Q =
        (P-Q)ᵀ * g * P + Qᵀ * (g-k) * P + Qᵀ * k * (P-Q) := by
      simp only [pull,transpose_sub,sub_mul,mul_sub]
      abel
    simp only [Desk.H,e]
    rijet [j.offset,j.jac,j.jacN,j.g_jet,j.composed h.mild,j.tiny,
      j.plot_one.comp_left (h.gN_jet j.near)]
  · refine (Tier.second (a:=1) (f:=fun v => h.D.H h.D.N v - eta 4)
      (by rigrow [j.tiny]) ?_ ?_ ?_ j.start j.plot).mono (by rigrow [])
    · intro y gy
      exact (h.HN_jet (by rigrow [gy,j.tiny])).sub (.const (by rigrow []))
    · exact h.HN_zero.mono fun e => sub_eq_zero.mpr e
    · simpa [fderiv_sub_const] using! h.m0.mono (Desk.N_H_flat (D:=h.D))

omit j

lemma pole_flat (h : Station d i) (w : weak = true) :
    Ev (fderiv ℝ (fun v => h.D.pole (h.D.N v) - h.D.J h.D.N v *ᵥ e₀) 0 = 0) := by
  filter_upwards [h.m0,h.vgood,h.has.mp ((h.germ w).all i),
    h.same_met (y:=h.D.v.x) ⟨by simp only [sub_self,norm_zero]; rigrow [h.length]⟩]
    with _ m v g e
  refine Desk.N_pole_flat (D:=h.D) m v (g.trans ?_)
  exact e.mono fun y ey => by dsimp only; rw [← ey]

include j

omit [CurvatureAPI] in
lemma recoil_rate : σ^2 ≲[low] recoil σ ∧ recoil σ ≺[low] 1 := by
  unfold Bench.recoil
  cases weak <;> simp <;> rigrow [j.tiny]

lemma pole_error :
    AllJetAt low (recoil σ) (fun u => h.D.pole (x u) - J u *ᵥ e₀) t := by
  let f : Hy (V 4 → V 4) := fun v => h.D.pole (h.D.N v) - h.D.J h.D.N v *ᵥ e₀
  have s {v : Hy (V 4)} (gv : ‖v‖ ≺[low] 1) : AllJetAt low 1 f v :=
    (h.bank.pole_mild.plot spare_low (h.N_local gv).right
      ((h.N_jet (by rigrow [gv])).mono (by rigrow [h.length,(h.N_local gv).rad_eq]))).sub
      (by rijet [h.JN_jet gv])
  have e : Ev (f 0 = 0) := by
    unfold f
    simp only [Desk.N_zero]
    exact (h.JN_zero.and h.pole_vertex).mono fun p => sub_eq_zero.mpr (by rw [p.1]; exact p.2)
  have k : AllJetAt low (recoil σ) (fun u => f (z u)) t := by
    by_cases w : weak = true
    · exact (Tier.second (by rigrow [j.tiny]) (fun hv => s (by rigrow [j.tiny,hv])) e
        (pole_flat h w) j.start j.plot).mono (by rigrow [j.recoil_rate])
    · simp only [recoil,ite_eq_right w]
      have m := AllJetAt.comp_sub (g:=fun _ => 0) (A:=σ) (by simpa using j.plot)
        j.plot_one (by rijet []) (fun _ m => s (by rigrow [seg m,j.near]))
      simp only [one_mul] at m
      exact m.congr (e.mono fun e => .of_forall fun _ => by dsimp only; rw [e,sub_zero])
  have g : AllJetAt low (recoil σ)
      (fun u => (J u - h.D.J h.D.N (z u)) *ᵥ e₀) t := by rijet [j.offset,j.recoil_rate]
  refine ((jet_triangle ((j.composed h.bank.pole_mild).mono
    (by rigrow [j.recoil_rate,j.tiny])) k).sub g).congr ?_
  exact .of_forall (.of_forall fun _ => by dsimp only; rw [sub_mulVec]; abel)

end Caliber

/-! ## Caliber estimates on the plane charts -/

variable (h : Station d i) [CurvatureAPI]
include h
variable {n : Hy (V 3)} (bn : Ev (n ∈ bearings)) (tiny : σ ≺[low] 1)
include bn tiny

lemma page_third :
    Tier.Hold low (h.D.v.L * σ * σ * σ) σ n
      (fun q v => h.D.page q v - h.D.N v) := by
  have j : Tier.Full low h.D.v.L σ n (fun q v => h.D.page q v - h.D.N v) := by
    intro v gv
    exact (h.page_jet (by rigrow [tiny,gv]) bn).sub
      ((AllJetAt.comp_left (f:=Prod.snd) (by rijet [tiny,gv,(bearing_band bn).1])
        (h.N_jet (by rigrow [tiny,gv]))))
  have m : Ev (∀ᶠ q in 𝓝 n, h.D.Mounted (dir q)) := by
    have g : Ev (∀ q, q ∈ bearings → h.D.Mounted (dir q)) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun b => h.mounted (bearing_band b).2
    have op : IsOpen bearings := isOpen_Ioo.preimage continuous_rad
    exact (g.and bn).mono fun p => (op.eventually_mem p.2).mono p.1
  apply j.third (by rigrow [tiny])
  · exact .of_forall (.of_forall fun _ => by simp [Desk.page,Desk.plane_zero,Desk.N_zero])
  · refine m.mono fun m => m.mono fun _ k => ?_
    rw [Desk.page, fderiv_fun_sub k.image.diff
      (h.D.N_cd.contDiffAt.differentiableAt (by decide)), k.first, sub_self]
  · refine m.mono fun m => m.mono fun _ k => ?_
    rw [Desk.page,EventuallyEq.fderiv_eq (k.nearby.mono fun _ i =>
      fderiv_fun_sub i.diff (h.D.N_cd.contDiffAt.differentiableAt (by decide))),
      fderiv_fun_sub ((k.smooth.fderiv_right (m:=1) le_rfl).differentiableAt_one)
        ((h.D.N_cd.contDiffAt.fderiv_right (m:=1) le_rfl).differentiableAt_one),
      k.second,sub_self]

end Station

section
omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]

lemma entry_offset (D : Desk) (f : V 4 → V 4) (z : V 4) {s : ℝ} (ns : s ≠ 0)
    (diff : DifferentiableAt ℝ (fun u => f (z + s • u) - D.N (z + s • u)) 0) (k l) :
    (D.J f z - D.J D.N z) k l =
      D.v.L⁻¹ * (s⁻¹ * fderiv ℝ (fun u => f (z + s • u) - D.N (z + s • u))
        0 (Pi.single l 1) k) := by
  have n : DifferentiableAt ℝ (fun u => D.N (z + s • u)) 0 :=
    (D.N_cd.contDiffAt.differentiableAt (by decide)).comp (f:=fun u => z + s • u) _ (by fun_prop)
  have d : DifferentiableAt ℝ (fun u => f (z + s • u)) 0 := by
    simpa only [sub_add_cancel] using diff.fun_add n
  rw [fderiv_fun_sub d n, fderiv_comp_smul (f:=fun y => f (z + y)),
    fderiv_comp_smul (f:=fun y => D.N (z + y)), fderiv_comp_add_left,fderiv_comp_add_left,
    smul_zero,add_zero,← smul_sub]
  simp [Desk.J,jacmat_apply,pd,inv_mul_cancel_left₀ ns,mul_sub]

end

namespace Station

variable (h : Station d i)
include h
variable (tiny : σ ≺[low] 1) (ne : Ev (σ ≠ 0)) (gt : ‖t‖ ≲[low] 1)
    (jz : AllJetAt low σ z t)
include tiny ne gt jz

lemma caliber {f : Hy (E → V 4 → V 4)}
    (e : AllJetAt low (h.D.v.L * σ^3) (fun w : E × V 4 =>
      f w.1 (z w.1 + σ • w.2) - h.D.N (z w.1 + σ • w.2)) (t,0)) :
    h.Caliber σ t z (fun u => f u (z u)) (fun u => h.D.J (f u) (z u)) := by
  let F : Hy (E → V 4 → V 4) := fun u v => f u (z u + σ • v) - h.D.N (z u + σ • v)
  have k : AllJetAt low 1 (fun u => (u,(0 : V 4))) t := by rijet [gt]
  refine ⟨tiny,gt,jz,?_,matrix_jet (fun a b => ?_)⟩
  · simpa only [smul_zero,add_zero] using! k.comp_left e
  · have d := k.comp_left (Tier.right_diff (f:=F) e)
    have s : AllJetAt low (σ^2)
        (fun u => h.D.v.L⁻¹ * (σ⁻¹ * fderiv ℝ (F u) 0 (Pi.single b 1) a)) t := by
      rijet [d]
    apply s.congr
    filter_upwards [ne,(e 1).cd] with _ n g
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (g.eventually (by simp))]
      with u gu
    refine entry_offset h.D _ _ n ?_ _ _
    exact (gu.differentiableAt (by simp)).comp (f:=fun v => (u,v)) _ (by fun_prop)

lemma caliber_page [CurvatureAPI] {p : Hy (E → V 3)}
    (bp : Ev (p t ∈ bearings)) (jp : AllJetAt low 1 p t) :
    h.Caliber σ t z (fun u => h.D.page (p u) (z u))
      (fun u => h.D.J (h.D.page (p u)) (z u)) := by
  refine h.caliber tiny ne gt jz (f:=fun u => h.D.page (p u)) ?_
  exact (h.page_third bp tiny
    (z:=(t,0)) (u:=fun w => p w.1) (v:=fun w => z w.1 + σ • w.2) (by rigrow [gt])
    (.of_forall rfl) (by rijet [jp,gt]) (by rijet [jz,gt])).mono (by rigrow [])

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
