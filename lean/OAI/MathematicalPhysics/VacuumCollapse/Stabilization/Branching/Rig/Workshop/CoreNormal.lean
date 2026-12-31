module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Quadratic normal coordinates

We use a common 2-jet for the pulse chart, the ray-plane charts,
and this polynomial chart. Equations on the 2-jet imply also the
matching needed with the pole through the 1-jet.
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

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar SmoothBranching.Coord

namespace Desk
open SmoothBranching.Extensions
open scoped SmoothBranching.SmoothAt SmoothBranching.TangentTactic

variable (D : Desk)

/-- Normal map; source coordinates dimensionless, target physical. -/
def N (z : V 4) : V 4 :=
  let u := D.v.L • (D.v.E *ᵥ z)
  D.v.z z - (2⁻¹:ℝ) • christApply D.g D.v.x u u

def J (f : V 4 → V 4) (z : V 4) : Mat 4 4 :=
  D.v.L⁻¹ • jacmat f z

def H (f : V 4 → V 4) (z : V 4) : Mat 4 4 :=
  pull (D.g (f z)) (D.J f z)

lemma N_zero : D.N 0 = D.v.x := by simp [N,Vertex.z,christApply_zero_left]

lemma J_apply (f : V 4 → V 4) (z u) :
    D.J f z *ᵥ u = D.v.L⁻¹ • fderiv ℝ f z u := by
  rw [J,smul_mulVec,jacmat_mulVec]

lemma H_bil (f : V 4 → V 4) (z u v) :
    bil (D.H f z) u v = (D.v.L⁻¹)^2 *
      bil (D.g (f z)) (fderiv ℝ f z u) (fderiv ℝ f z v) := by
  rw [H,bil_pull,J_apply,J_apply,bil_smul_left,bil_smul_right,sq,mul_assoc]

variable {D}

def gamma (g : Met) (x : V 4) : V 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (christApply g x) (fun _ _ _ => christApply_add_left ..)
      (fun _ _ _ => christApply_smul_left ..)
      (fun _ _ _ => christApply_add_right ..) (fun _ _ _ => christApply_smul_right ..))).toContinuousLinearMap

section
variable {g : Met} {x y v : V 4} {p q : V 4 → V 4} {a b : V 4}

lemma gamma_tan (g : Met) (x : V 4)
    (hp : HasTan y v p a) (hq : HasTan y v q b) :
    HasTan y v (fun z => christApply g x (p z) (q z))
      (christApply g x a (q y) + christApply g x (p y) b) :=
  .bilinear (gamma g x).isBoundedBilinearMap hp hq

lemma bil_tan [CurvatureAPI] {f : V 4 → V 4} {u}
    (hg : IsMetricAt 1 g (f y)) (hf : HasTan y v f u)
    (hp : HasTan y v p a) (hq : HasTan y v q b) :
    HasTan y v (fun z => bil (g (f z)) (p z) (q z))
      (bil (g (f y)) (a + christApply g (f y) u (p y)) (q y) +
       bil (g (f y)) (p y) (b + christApply g (f y) u (q y))) := by
  have h := hp.dot ((hf.comp (.of_diff hg.contDiffAt.differentiableAt_one)).mulVec hq)
  rw [dotProduct_add,← Vec.form,← Vec.form,← Vec.form,hg.bil_fderiv] at h
  rw [bil_add_left,bil_add_right]
  exact ⟨h.diff,h.eq.trans (by ring)⟩

lemma parallel_tan {w : Vertex} (g : Met) (hp : HasTan y v p a) :
    HasTan y v (fun z => parallel g w (p z)) (-christApply g w.x a (poleVec w)) := by
  unfold parallel
  tangent_deriv [gamma_tan, hp]
  simp [christApply_zero_right]

end

def acceleration (g : Met) (f : V 4 → V 4) (u v : V 4) :=
  fderiv ℝ (fderiv ℝ f) 0 u v +
    christApply g (f 0) (fderiv ℝ f 0 u) (fderiv ℝ f 0 v)

variable [CurvatureAPI]

lemma N_tan (hg : IsMetricAt 1 D.g D.v.x) (y u) :
    HasTan y u D.N
      (D.v.L • (D.v.E *ᵥ u) - christApply D.g D.v.x
        (D.v.L • (D.v.E *ᵥ y)) (D.v.L • (D.v.E *ᵥ u))) := by
  unfold N Vertex.z
  dsimp only
  tangent_deriv [gamma_tan]
  simp
  rw [hg.christApply_symm]
  module

lemma N_start (hg : IsMetricAt 1 D.g D.v.x) (u) :
    fderiv ℝ D.N 0 u = D.v.L • (D.v.E *ᵥ u) := by
  simpa [christApply_zero_left] using (N_tan hg 0 u).eq

omit [CurvatureAPI] in
lemma N_cd (D) : ContDiff ℝ 2 (N D) := by
  unfold N Vertex.z
  change ContDiff ℝ 2 (fun z =>
    D.v.x + D.v.L • (D.v.E *ᵥ z) - (2⁻¹:ℝ) •
      gamma D.g D.v.x (D.v.L • (D.v.E *ᵥ z)) (D.v.L • (D.v.E *ᵥ z)))
  rw [contDiff_iff_contDiffAt]; intro x; smooth_at

variable {f : V 4 → V 4}

omit [CurvatureAPI] in
lemma df_tan (h : ContDiffAt ℝ 2 f 0) (u v : V 4) :
    HasTan (0 : V 4) u (fun z => fderiv ℝ f z v) (fderiv ℝ (fderiv ℝ f) 0 u v) := by
  tangent_deriv
  · simp
  · exact (h.fderiv_right (m:=1) le_rfl).differentiableAt_one

lemma N_acc (hg : IsMetricAt 1 D.g D.v.x) (u v) :
    acceleration D.g D.N u v = 0 := by
  rw [acceleration,D.N_zero,N_start hg,N_start hg]
  rw [← (df_tan D.N_cd.contDiffAt u v).eq,
    funext (fun z => (N_tan hg z v).eq)]
  rw [add_eq_zero_iff_eq_neg]
  tangent_deriv [gamma_tan]
  simp [christApply_zero_right]

lemma metric_tan (h : ContDiffAt ℝ 2 f 0)
    (hg : IsMetricAt 1 D.g (f 0)) (u v w : V 4) :
    HasTan (0 : V 4) u (fun z => bil (D.H f z) v w)
      (D.v.L⁻¹^2 *
        (bil (D.g (f 0)) (acceleration D.g f u v) (fderiv ℝ f 0 w) +
         bil (D.g (f 0)) (fderiv ℝ f 0 v) (acceleration D.g f u w))) := by
  simp only [H_bil]
  have k := bil_tan hg (.of_diff (h.differentiableAt (by decide))) (df_tan h u v) (df_tan h u w)
  simpa only [acceleration,zero_mul,zero_add] using (HasTan.const _ _ (D.v.L⁻¹^2)).mul k

variable (hg : IsMetricAt 1 D.g D.v.x) (hv : D.v.Good D.g)
include hg

lemma N_H_flat : fderiv ℝ (D.H D.N) 0 = 0 := by
  have g : IsMetricAt 1 D.g (D.N 0) := by rwa [N_zero]
  have d : ContDiffAt ℝ 1 (D.H D.N) 0 :=
    (g.contDiffAt.comp _ (D.N_cd.contDiffAt.of_le (by decide))).pull
      (contDiffAt_const.fun_smul (D.N_cd.contDiffAt.jacmat le_rfl))
  ext u i j
  have e := (metric_tan D.N_cd.contDiffAt g u (Pi.single i 1) (Pi.single j 1)).eq
  simp [bil_single,N_acc hg,bil_zero_left,bil_zero_right] at e
  change _ = 0
  refine Eq.trans ?_ e
  symm
  tangent_deriv
  · rfl
  · exact d.differentiableAt_one

include hv

lemma N_J : D.J D.N 0 = D.v.E :=
  mulVec_injective <| funext fun u => by rw [J_apply,N_start hg,inv_smul_smul₀ hv.pos.ne']

lemma N_H : D.H D.N 0 = eta 4 := by rw [H,N_zero,N_J hg hv,hv.pull]

lemma N_pole_flat (hp : D.pole =ᶠ[𝓝 D.v.x] (fun z =>
    normalized (D.g z) (parallel D.g D.v z))) :
    fderiv ℝ (fun z => D.pole (D.N z) - D.J D.N z *ᵥ e₀) 0 = 0 := by
  have g : IsMetricAt 1 D.g (D.N 0) := by rwa [N_zero]
  rw [← D.N_zero] at hp
  refine ((hp.comp_tendsto D.N_cd.contDiffAt.continuousAt).sub
    (.refl _ (fun z => D.J D.N z *ᵥ e₀))).fderiv_eq.trans ?_
  apply ContinuousLinearMap.ext
  intro u
  have t : HasTan (0 : V 4) u D.N (fderiv ℝ D.N 0 u) :=
    .of_diff (D.N_cd.contDiffAt.differentiableAt (by decide))
  have p := parallel_tan (w:=D.v) D.g t
  have b := (bil_tan g t p p).neg
  have e := (poleVec_unit hv).1
  have s := b.sqrt (by simp [N_zero,parallel_at,e])
  have a := (s.inv (by simp [N_zero,parallel_at,e])).smul p
  have r := a.sub ((HasTan.const _ _ D.v.L⁻¹).smul (df_tan D.N_cd.contDiffAt u e₀))
  have z := D.N_acc hg u e₀
  rw [acceleration,N_zero,N_start hg e₀,christApply_smul_right,add_eq_zero_iff_eq_neg] at z
  simp [N_zero,parallel_at,e,bil_zero_left,bil_zero_right,z,inv_smul_smul₀ hv.pos.ne'] at r
  simp only [Function.comp_def,J_apply]
  exact r.eq.trans (neg_add_cancel _)

end Desk

lemma sum_bound {β : Budget} {ι : Type} [Fintype ι] {p : Hy (ι → ℝ)} {a : Hy ℝ}
    (h : ∀ i, p i ≲[β] a) : (∑ i, p i) ≲[β] a := by
  have j : AllJetAt β a (fun _ : ℝ => ∑ i, p i) 0 :=
    .sum fun i _ => .const (by rigrow [h i])
  rigrow [j.val]

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

lemma m0 : Ev (IsMetricAt 1 h.D.g h.D.v.x) := by
  filter_upwards [h.vx,(h.mild.raw h.vx).cd h.vx (.of_forall one_ne_zero) 1,h.bank.model.good]
    with _ hx cd g using
    ⟨cd,(isOpen_X.eventually_mem hx).mono (fun _ hy => (g _ hy).isSymm),(g _ hx).det_ne⟩

lemma christ_bound (i₁ j k) :
    christ h.D.g h.D.v.x i₁ j k ≲[low] h.D.v.L⁻¹ := by
  have b := (h.mild.jet h.vx).fderiv.val
  have e (f : Met) (x) : fderiv ℝ (fun z => f (x + rad x • z)) 0 =
      rad x • fderiv ℝ f x := by
    simpa only [smul_zero,fderiv_comp_add_left,add_zero] using
      (fderiv_comp_smul (f:=fun y => f (x+y)) (x:=0) (rad x))
  simp only [e] at b
  have p (a b' c) : pd a h.D.g h.D.v.x b' c ≲[low] h.D.v.L⁻¹ := by
    have g : ‖pd a h.D.g h.D.v.x‖ ≲[low] h.D.v.L⁻¹ := by
      unfold pd; rigrow [b,h.length,spare_low]
    rigrow [g,show Ev (‖pd a h.D.g h.D.v.x b' c‖ ≤ ‖pd a h.D.g h.D.v.x‖)
      from .of_forall (norm_entry_le_entrywise_sup_norm _)]
  simp only [christ,Finset.mul_sum]
  refine sum_bound fun l => ?_
  rigrow [(h.bank.model.sound h.vx).inv_bound,spare_low,p j k l,p k j l,p l j k,
    show Ev (‖(h.D.g h.D.v.x)⁻¹ i₁ l‖ ≤ ‖(h.D.g h.D.v.x)⁻¹‖)
      from .of_forall (norm_entry_le_entrywise_sup_norm _)]

lemma N_jet {z : Hy (V 4)} (g : ‖z‖ ≲[low] 1) :
    AllJetAt low h.D.v.L h.D.N z := by
  let p : Hy (V 4 → V 4) := fun u => h.D.v.L • (h.D.v.E *ᵥ u)
  have j : AllJetAt low h.D.v.L p z := by unfold p; rijet [g,h.sound.bound]
  have k : AllJetAt low h.D.v.L (fun u => christApply h.D.g h.D.v.x (p u) (p u)) z := by
    unfold christApply
    refine .pi fun a => .sum fun b _ => .sum fun c _ => ?_
    rijet [j,h.christ_bound a b c]
  change AllJetAt _ _ (fun u => h.D.v.x + p u - (2⁻¹:ℝ) • _) _
  rijet [j,k,h.length]

end Station

section Tools
variable {β : Budget} {a : Hy ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x y z : Hy E}

lemma seg (m : Ev (z ∈ segment ℝ x y)) : Ev (‖z‖ ≤ max ‖x‖ ‖y‖) := by
  filter_upwards [m] with _ m
  have b : z ∈ Metric.closedBall 0 (max ‖x‖ ‖y‖) :=
    (convex_closedBall ..).segment_subset (by simp) (by simp) m
  simpa using b

lemma lips [CompleteSpace F] {f : Hy (E → F)}
    (j : ∀ {z : Hy E}, Ev (z ∈ segment ℝ x y) → AllJetAt β a f z) :
    ‖f x - f y‖ ≲[β] a * ‖x-y‖ :=
  (AllJetAt.comp_sub_centered (f:=fun _ => x) (g:=fun _ => y) (x:=(0:Hy ℝ))
    (.const (.refl _)) (by simp only [sub_self]; rijet []) (by simp only [sub_self]; rijet [])
    (fun _ => j)).val

lemma jac_jet {m n} {p : Hy (V m → V n)} {u : Hy (V m)}
    (h : AllJetAt β a p u) : AllJetAt β a (jacmat p) u := by
  refine matrix_jet fun i j => ?_
  simp only [jacmat_apply,pd]
  rijet [h.fderiv]

end Tools

namespace Station
open scoped SmoothBranching.Ultra.Grow

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable {z : Hy (V 4)} (gz : ‖z‖ ≺[low] 1)
include gz

lemma N_local : Local low h.D.v.x (h.D.N z) := by
  have k := lips (x:=z) (y:=0) (fun m => h.N_jet (by rigrow [gz,seg m]))
  simp only [Desk.N_zero,sub_zero] at k
  exact ⟨by rigrow [k,gz,h.length]⟩

lemma JN_jet : AllJetAt low 1 (h.D.J h.D.N) z := by
  unfold Desk.J
  rijet [jac_jet (h.N_jet (z:=z) (by ugrow [gz]))]

lemma gN_jet : AllJetAt low 1 (fun y => h.D.g (h.D.N y)) z := by
  refine h.mild.plot spare_low (h.N_local gz).right ?_
  rijet [h.N_jet (z:=z) (by ugrow [gz]),(h.N_local gz).rad_eq,h.length]

lemma HN_jet : AllJetAt low 1 (h.D.H h.D.N) z := by
  unfold Desk.H pull
  rijet [h.gN_jet gz,h.JN_jet gz]

variable [CurvatureAPI]
omit gz

lemma JN_zero : Ev (h.D.J h.D.N 0 = h.D.v.E) :=
  (h.m0.and h.vgood).mono fun k => Desk.N_J k.1 k.2

lemma HN_zero : Ev (h.D.H h.D.N 0 = eta 4) :=
  (h.m0.and h.vgood).mono fun k => Desk.N_H k.1 k.2

include gz

lemma JN_near : ‖h.D.J h.D.N z - h.D.v.E‖ ≺[low] 1 := by
  have k := lips (x:=z) (y:=0) (fun m => h.JN_jet (by rigrow [gz,seg m]))
  rigrow [k,gz,h.JN_zero.mono (congrArg (fun v => h.D.J h.D.N z - v))]

lemma HN_near : ‖h.D.H h.D.N z - eta 4‖ ≺[low] 1 := by
  have k := lips (x:=z) (y:=0) (fun m => h.HN_jet (by rigrow [gz,seg m]))
  rigrow [k,gz,h.HN_zero.mono (congrArg (fun v => h.D.H h.D.N z - v))]

lemma JN_sound : Sound low (h.D.J h.D.N z) :=
  h.sound.perturb (h.JN_near gz)

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
