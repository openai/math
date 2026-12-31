module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreProject
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Plane charts

Use the normal coordinates on a transverse screen; extend along rays,
with the same target time as in normal coordinates. Show matching
of the full 2-jet using optical identities.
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

namespace Desk
open scoped SmoothBranching.TangentTactic

def screen (w : V 3) (z : V 4) := z - (w ⬝ᵥ sp z) • tx 1 w

variable (D : Desk)

/-- Plane chart for a unit bearing. -/
def plane (w : V 3) (z : V 4) :=
  D.project (screen w z) w (D.N z 0)

variable {w : V 3} {z : V 4}

lemma plane_time : D.plane w z 0 = D.N z 0 := rfl

lemma plane_mem (m : w ⬝ᵥ sp z = 0) : D.plane w z = D.N z := by
  rw [plane,screen,m,zero_smul,sub_zero,project,Flight.pos_start]

lemma plane_zero : D.plane w 0 = D.v.x := (D.plane_mem (by simp)).trans D.N_zero

variable {D}

lemma screen_tan (z u) : HasTan z u (screen w) (screen w u) := by
  unfold screen; tangent_deriv; simp

lemma screen_mem (hw : rad w = 1) (z) : w ⬝ᵥ sp (screen w z) = 0 := by
  simp [screen,sp_sub,sp_smul,dotProduct_sub,dotProduct_smul,rad_eq_one.mp hw]

lemma null (hw : rad w = 1) : tx 1 (-w) ⬝ᵥ tx 1 w = 0 := by
  simp [dot_tx,neg_dotProduct,rad_eq_one.mp hw]

lemma plane_image
    (view : D.View (screen w z)) (hw : rad w = 1)
    (reach : Flight.Reach D.g (D.N (screen w z)) (D.note (screen w z) w) (D.N z 0))
    (note : DifferentiableAt ℝ (fun y => D.note y.1 y.2) (screen w z,w))
    (pos : 0 < fderiv ℝ D.N z (tx 1 w) 0) :
    D.Image (D.plane w) z (screen w z) w (D.N z 0) := by
  have t := ((HasTan.of_diff (D.N_cd.contDiffAt.differentiableAt (by decide))).eval
    (x:=z) (v:=tx 1 w) 0)
  refine image (w:=fun _ => w) (q:=fun y => D.N y 0) (.refl ..) view hw reach note
    (screen_tan _ 0).diff (differentiableAt_const _) t.diff (fun u => ?_) ?_
  · rw [(screen_tan ..).eq]
    refine ⟨screen_mem hw _,?_⟩
    rw [← tx_sp u]
    simp only [screen,dot_tx,sp_tx,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    simp [neg_dotProduct,sub_eq_add_neg]
  · rw [(screen_tan ..).eq,t.eq]
    refine ⟨?_,by simp,pos⟩
    simp [screen,rad_eq_one.mp hw]

lemma plane_dt (diff : DifferentiableAt ℝ (D.plane w) z) (u) :
    fderiv ℝ (D.plane w) z u 0 = fderiv ℝ D.N z u 0 :=
  ((HasTan.of_diff diff).eval 0).eq.symm.trans
    (((HasTan.of_diff (D.N_cd.contDiffAt.differentiableAt (by decide))).eval 0).eq)

/-- Differentiating an identity restricted to the screen. -/
lemma on_screen {f g : V 4 → V 4}
    (e : ∀ᶠ y in 𝓝 z, w ⬝ᵥ sp y = 0 → f y = g y)
    (m : w ⬝ᵥ sp z = 0) {u a b} (mu : w ⬝ᵥ sp u = 0)
    (df : HasTan z u f a) (dg : HasTan z u g b) : a = b := by
  revert df dg e m
  let z' := z
  rw [show z = z' + (0:ℝ) • u by simp [z']]
  intro e m df dg
  have p : HasDerivAt (fun t : ℝ => z' + t • u) u 0 := by
    simpa only [one_smul,zero_add] using!
      (hasDerivAt_const (0:ℝ) z').add ((hasDerivAt_id' 0).smul_const u)
  rw [← df.eq,← dg.eq]
  refine (df.diff.hasFDerivAt.comp_hasDerivAt 0 p).unique
    ((dg.diff.hasFDerivAt.comp_hasDerivAt 0 p).congr_of_eventuallyEq ?_)
  simp at m
  exact (p.continuousAt.eventually e).mono fun t et =>
    et (by simp [sp_add,sp_smul,dotProduct_add,dotProduct_smul,m,mu])

lemma plane_screen (diff : DifferentiableAt ℝ (D.plane w) z)
    (m : w ⬝ᵥ sp z = 0) {u} (mu : w ⬝ᵥ sp u = 0) :
    fderiv ℝ (D.plane w) z u = fderiv ℝ D.N z u :=
  on_screen (.of_forall fun _ => D.plane_mem) m mu (.of_diff diff)
    (.of_diff (D.N_cd.contDiffAt.differentiableAt (by decide)))

open SmoothBranching.Coord

structure Mounted (D : Desk) (w : V 3) : Prop where
  nearby : ∀ᶠ z in 𝓝 0, D.Image (D.plane w) z (screen w z) w (D.N z 0)
  good : D.v.Good D.g
  metric : IsMetricAt 1 D.g D.v.x
  smooth : ContDiffAt ℝ 2 (D.plane w) 0

namespace Mounted

variable (h : D.Mounted w)
include h

lemma image : D.Image (D.plane w) 0 0 w (D.N 0 0) := by
  simpa [screen] using h.nearby.self_of_nhds

lemma sliced : Sliced (D.g (D.N 0)) := h.image.view.frame.target

variable [CurvatureAPI]

lemma pairs (u) :
    bil (D.g (D.N 0)) (fderiv ℝ D.N 0 (tx 1 w)) (fderiv ℝ D.N 0 u) = 0 ↔
      tx 1 (-w) ⬝ᵥ u = 0 := by
  rw [← mul_eq_zero_iff_left (pow_ne_zero 2 (inv_ne_zero h.good.pos.ne')),
    ← D.H_bil,N_H h.metric h.good,bil_eta,← tx_sp u,dot_tx]
  simp [neg_dotProduct]
  constructor <;> intro e <;> linear_combination -e

lemma along : fderiv ℝ (D.plane w) 0 (tx 1 w) = fderiv ℝ D.N 0 (tx 1 w) := by
  obtain ⟨a,_,e⟩ := h.image.along
  rw [glide,Flight.pos_start,Flight.mom_start] at e
  have hw := h.image.unit
  have nw := rad_one_ne hw
  have ne := h.image.view.note_ne nw
  have k := h.image.view.pair nw (tx 1 w)
  rw [N_H h.metric h.good,WaveFrame.wav_eta,rad_neg,hw,null hw,mul_zero,mul_zero,
    wav_dot h.sliced ne, mul_eq_zero_iff_left (aff_neg h.sliced ne).ne] at k
  refine sub_eq_zero.mp (h.sliced.spacelikeTime _ ?_ ?_)
  · rw [e,bil_sub_left,bil_sub_right,bil_sub_right,(h.pairs _).mpr (null hw)]
    simp only [bil_smul_left,bil_smul_right,k,tang_null h.sliced ne]
    rw [bil_comm h.sliced.isSymm,k]
    simp
  · rw [Pi.sub_apply,plane_dt h.image.diff,sub_self]

lemma first : fderiv ℝ (D.plane w) 0 = fderiv ℝ D.N 0 := by
  apply ContinuousLinearMap.ext; intro u
  have e := plane_screen h.image.diff (by simp) (screen_mem h.image.unit u)
  simpa only [screen,map_sub,map_smul,h.along,sub_left_inj] using e

end Mounted

/-- Hessian mismatch to show zero. -/
def mismatch (D : Desk) (w : V 3) : V 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  fderiv ℝ (fderiv ℝ (D.plane w)) 0 - fderiv ℝ (fderiv ℝ D.N) 0

namespace Mounted

variable (h : D.Mounted w)
include h

lemma symm (u v) : D.mismatch w u v = D.mismatch w v u :=
  congrArg₂ (· - ·)
    (h.smooth.isSymmSndFDerivAt (by simp) u v)
    (D.N_cd.contDiffAt.isSymmSndFDerivAt (by simp) u v)

lemma cross {u v} (mu : w ⬝ᵥ sp u = 0) (mv : w ⬝ᵥ sp v = 0) :
    D.mismatch w u v = 0 :=
  sub_eq_zero.mpr (on_screen (h.nearby.mono fun _ i m => plane_screen i.diff m mv)
    (by simp) mu (df_tan h.smooth _ _) (df_tan D.N_cd.contDiffAt _ _))

lemma time (u v) : D.mismatch w u v 0 = 0 :=
  sub_eq_zero.mpr
    (((df_tan h.smooth u v).eval 0).eq.symm.trans
      ((DFunLike.congr_fun (EventuallyEq.fderiv_eq (h.nearby.mono fun _ i => plane_dt i.diff v)) u).trans
        ((df_tan D.N_cd.contDiffAt u v).eval 0).eq))

variable [CurvatureAPI]

lemma acceleration_eq (u v) :
    acceleration D.g (D.plane w) u v = D.mismatch w u v := by
  have k := N_acc h.metric u v
  rw [acceleration,N_zero,add_eq_zero_iff_eq_neg] at k
  rw [acceleration,plane_zero,h.first]
  simp [mismatch,k]

/-- Differentiate the optical identities in direction `u`. -/
lemma identity (u) {v} (mv : tx 1 (-w) ⬝ᵥ v = 0) :
    bil (D.g (D.N 0)) (D.mismatch w u v) (fderiv ℝ D.N 0 (tx 1 w)) +
      bil (D.g (D.N 0)) (fderiv ℝ D.N 0 v) (D.mismatch w u (tx 1 w)) = 0 := by
  have e := (metric_tan h.smooth (by rw [plane_zero]; exact h.metric) u v (tx 1 w)).eq
  rw [h.acceleration_eq,h.acceleration_eq,h.first,plane_zero,← D.N_zero,
    EventuallyEq.fderiv_eq (h.nearby.mono fun _ i => i.zero mv)] at e
  exact (mul_eq_zero_iff_left (pow_ne_zero 2 (inv_ne_zero h.good.pos.ne'))).mp
    (by simpa using e.symm)

lemma onto (x) : ∃ v, fderiv ℝ D.N 0 v = x := by
  refine ⟨D.v.E⁻¹ *ᵥ (D.v.L⁻¹ • x),?_⟩
  rw [N_start h.metric,mulVec_mulVec,mul_nonsing_inv _ (frame_unit h.good.pull),one_mulVec,
    smul_inv_smul₀ h.good.pos.ne']

/-- If mismatch vanishes between `u` and the screen, it also vanishes
between `u` and the ray. Indeed such a mismatch would lie in the ray,
by orthogonality, but has zero time component in physical coordinates. -/
lemma step {u} (e : ∀ {v}, w ⬝ᵥ sp v = 0 → D.mismatch w u v = 0)
    (v) : D.mismatch w u v = 0 := by
  let r := tx 1 w
  have s (v) : D.mismatch w u v = (w ⬝ᵥ sp v) • D.mismatch w u r := by
    simpa only [screen,map_sub,map_smul,sub_eq_zero] using e (screen_mem h.image.unit v)
  have a : bil (D.g (D.N 0)) (D.mismatch w u r) (fderiv ℝ D.N 0 r) = 0 := by
    have k := h.identity u (null h.image.unit)
    rw [bil_comm h.sliced.isSymm (fderiv ℝ D.N 0 _)] at k
    exact self_eq_neg.mp (add_eq_zero_iff_eq_neg.mp k)
  obtain ⟨j,hj⟩ := h.onto (D.mismatch w u r)
  have k := h.identity u ((h.pairs j).mp (by rw [hj,bil_comm h.sliced.isSymm,a]))
  rw [s j,bil_smul_left,a,mul_zero,zero_add,hj] at k
  rw [s v,h.sliced.spacelikeTime _ k.le (h.time ..),smul_zero]

lemma second : fderiv ℝ (fderiv ℝ (D.plane w)) 0 = fderiv ℝ (fderiv ℝ D.N) 0 := by
  apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
  apply sub_eq_zero.mp
  exact h.step (fun m => (h.symm ..).trans (h.step (fun l => h.cross m l) _)) _

end Mounted

def page (D : Desk) (n : V 3) := D.plane (dir n)

end Desk

lemma bearing_band {n : Hy (V 3)} (hn : Ev (n ∈ bearings)) :
    rad n ≐ 1 ∧ Ev (rad (dir n) = 1) := by
  change Ev (1 / 2 < rad n ∧ rad n < 2) at hn
  refine ⟨by rigrow [hn],?_⟩
  exact (show Ev (0 < rad n) from by rigrow [hn]).mono fun h => rad_dir (rad_pos_iff.mp h)

open Desk

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable [CurvatureAPI] {y z : Hy (V 4)} {w : Hy (V 3)}

lemma note_band (gy : ‖y‖ ≺[low] 1) (ow : Ev (rad w = 1)) :
    rad (h.D.N y) * rad (h.D.note y w) ≐[low] 1 := by
  rigrow [((h.view gy).and (ow.mono rad_one_ne)).mono fun p => p.1.unit p.2]

lemma project_plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Hy E} {y : Hy (E → V 4)} {w : Hy (E → V 3)} {q : Hy (E → ℝ)}
    {β : Budget} (b : low ≤ β)
    (hop : Flight.Hop β h.D.g (h.D.N (y t)) (h.D.note (y t) (w t)) (q t))
    (gy : ‖y t‖ ≺[low] 1) (ow : Ev (rad (w t) = 1))
    (jy : AllJetAt β 1 y t) (jw : AllJetAt β 1 w t)
    (jq : AllJetAt β (rad (h.D.project (y t) (w t) (q t))) q t) :
    AllJetAt β (rad (h.D.project (y t) (w t) (q t)))
      (fun u => h.D.project (y u) (w u) (q u)) t := by
  refine (hop.plot (X:=fun u => h.D.N (y u)) (P:=fun u => h.D.note (y u) (w u))
    (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) ?_ ?_ jq).1
  · rijet [h.N_jet (z:=y t) (by rigrow [gy]),jy,h.length,(h.N_local gy).rad_eq,b]
  · rijet [(jy.prodMk jw).comp_left ((h.note_jet gy ow).mono_budget b),h.length,(h.N_local gy).rad_eq,b]

lemma short {q : Hy ℝ} (gy : ‖y‖ ≺[low] 1) (ow : Ev (rad w = 1))
    (gq : q - h.D.N y 0 ≺[low] h.D.v.L) :
    Flight.Trail low h.D.g (h.D.N y) (h.D.note y w) q ∧
      Local low h.D.v.x (h.D.project y w q) := by
  have l := h.N_local gy
  have m := h.air.atStart (h.note_band gy ow)
  have k : q - h.D.N y 0 ≺[low] rad (h.D.N y) := by rigrow [gq,l.rad_eq,h.length]
  refine ⟨m.short k,l.trans ⟨?_⟩⟩
  simpa only [Flight.pos_start,Flight.radius_start] using!
    (m.follow_near (x':=h.D.N y) (p':=h.D.note y w) (q':=q)
      (by simp only [sub_self,norm_zero]; rigrow [k])
      (by simp only [sub_self,norm_zero]; rigrow [k])
      (by simpa only [Flight.radius_start])).1

variable (gz : ‖z‖ ≺[low] 1) (ow : Ev (rad w = 1))
include gz ow

omit h [Zoom] [Depth] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory] [CurvatureAPI] in
lemma screen_near : ‖screen w z‖ ≺[low] 1 := by unfold Desk.screen; rigrow [ow,gz]

lemma hop_plane :
    Flight.Hop low h.D.g (h.D.N (screen w z)) (h.D.note (screen w z) w) (h.D.N z 0) ∧
      Local low h.D.v.x (h.D.plane w z) := by
  have gy := screen_near gz ow
  have l := (h.N_local gy).symm.trans (h.N_local gz)
  obtain ⟨m,n⟩ := h.short (q:=h.D.N z 0) gy ow
    (by change (h.D.N z - h.D.N (screen w z)) 0 ≺[low] _
        rigrow [l.tiny,(h.N_local gy).rad_eq,h.length,
          component (h.D.N z - h.D.N (screen w z)) 0])
  exact ⟨m.toHop,n⟩

lemma lift_dir :
    Ev (0 < fderiv ℝ h.D.N z (tx 1 w) 0) ∧
      fderiv ℝ h.D.N z (tx 1 w) 0 ≐[low] h.D.v.L :=
  h.rising gz (.of_forall rfl)
    (ow.mono fun hw => (sliced_eta _).causal_iff.mpr
      (by simp [bil_eta,rad_eq_one.mp hw]))

lemma image :
    Ev (h.D.Image (h.D.plane w) z (screen w z) w (h.D.N z 0)) := by
  have gy := screen_near gz ow
  filter_upwards [h.view gy,ow,(h.hop_plane gz ow).1.reach,(h.lift_dir gz ow).1,
    (h.note_jet gy ow 1).cd] with _ v o r l n
  exact plane_image v o r (n.differentiableAt (by simp)) l

lemma plane_jet :
    AllJetAt low h.D.v.L (fun t : V 3 × V 4 => h.D.plane t.1 t.2) (w,z) := by
  obtain ⟨m,n⟩ := h.hop_plane gz ow
  have e : rad (h.D.project (screen w z) w (h.D.N z 0)) ≐[low] h.D.v.L :=
    by change rad (h.D.plane w z) ≐[low] _; rigrow [n.rad_eq,h.length]
  refine (h.project_plot (t:=(w,z)) (y:=fun t => screen t.1 t.2) (w:=Prod.fst)
    (q:=fun t => h.D.N t.2 0) le_rfl m (screen_near gz ow) ow ?_ ?_ ?_).mono e.1
  · unfold Desk.screen; rijet [ow,gz]
  · rijet [ow,gz]
  · rijet [h.N_jet (z:=z) (by rigrow [gz]),ow,gz,e]

omit gz in
lemma mounted : Ev (h.D.Mounted w) := by
  have j : AllJetAt low h.D.v.L (h.D.plane w) 0 :=
    .comp_left (f:=fun y => (w,y)) (by rijet [ow]) (h.plane_jet (by rigrow []) ow)
  have n : Ev (∀ᶠ z in 𝓝 0, h.D.Image (h.D.plane w) z (screen w z) w (h.D.N z 0)) := by
    have k : Ev (∀ z, ‖z‖ < γ → h.D.Image (h.D.plane w) z (screen w z) w (h.D.N z 0)) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun ez => h.image (by rigrow [ez,γ_tick]) ow
    filter_upwards [k,γ_tick.1] with _ k p using
      (continuousAt_id.norm.eventually_lt_const (by simpa using p)).mono fun z => k z
  filter_upwards [n,h.vgood,h.m0,(j 2).cd] with _ n v m c using ⟨n,v,m,c⟩

omit ow
lemma page_jet {n : Hy (V 3)} (bn : Ev (n ∈ bearings)) :
    AllJetAt low h.D.v.L (fun t : V 3 × V 4 => h.D.page t.1 t.2) (n,z) := by
  obtain ⟨b,o⟩ := bearing_band bn
  have j : AllJetAt low 1 (fun t : V 3 × V 4 => (dir t.1,t.2)) (n,z) := by
    refine .prodMk (jet_dir (A:=1) ?_ ?_ ?_) ?_
    all_goals first | rijet [b,gz] | rigrow [b]
  exact j.comp_left (h.plane_jet gz o)

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
