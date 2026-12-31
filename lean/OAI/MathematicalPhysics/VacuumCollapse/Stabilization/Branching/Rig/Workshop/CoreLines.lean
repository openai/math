module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreMatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Emitter world lines

The moving vertices use the time axes of the normal coordinates.
Here we build the curve and its sky launch map, and check for launches
in the slightly enlarged sectors used throughout the cones.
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

def pin (t : ℝ) : V 4 := t • e₀

namespace Desk

def birth (D : Desk) (t : ℝ) := D.N (pin t)

def aim (D : Desk) (t : ℝ) := D.note (pin t)

lemma birth_zero (D : Desk) : D.birth 0 = D.v.x := by rw [birth,pin,zero_smul,N_zero]

lemma birth_deriv (D : Desk) (t : ℝ) :
    HasDerivAt D.birth (fderiv ℝ D.N (pin t) e₀) t :=
  (D.N_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (by unfold pin; simpa using (hasDerivAt_id' t).smul_const e₀)

end Desk

section
variable [Bench]

lemma pinned {t : Hy ℝ} (ht : t ≺[low] 1) : ‖pin t‖ ≺[low] 1 := by
  unfold pin; rigrow [ht]

end

namespace Station
open scoped SmoothBranching.Ultra.Grow

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable {t : Hy ℝ} (ht : t ≺[low] 1)
include ht

lemma birth_jet : AllJetAt low h.D.v.L h.D.birth t := by
  have j := h.N_jet (z:=pin t) (by rigrow [pinned ht])
  unfold Desk.birth
  exact .comp_left (f:=pin) (by unfold pin; rijet [ht]) j

lemma birth_near :
    ‖h.D.birth t - h.D.v.x‖ ≲[low] h.D.v.L * t := by
  have e := lips (x:=t) (y:=0) fun m => h.birth_jet (by rigrow [ht,seg m])
  simp only [Desk.birth_zero,sub_zero] at e
  rigrow [e]

lemma birth_local : Local low h.D.v.x (h.D.birth t) := h.N_local (pinned ht)

variable [CurvatureAPI]

lemma birth_chron [Lor.PathTheory] {t' : Hy ℝ} (ht' : t' ≺[low] 1) (o : Ev (t < t')) :
    Ev ((Lor.ofSlice h.D.g).Chron X (h.D.birth t) (h.D.birth t')) := by
  have k : Ev (∀ s ∈ Icc t t', h.D.View (pin s)) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs => h.view (pinned (by ugrow [ht,ht',hs.left,hs.right]))
  filter_upwards [k,o] with _ k o
  refine Lor.TimelikeOn.chron (.of_vel ?_ ?_) o fun _ hs => (k _ hs).loc
  · intro s hs
    rw [cdAt_iff_contDiffAt]
    exact (h.D.N_cd.comp (f:=pin) (by unfold pin; fun_prop)).contDiffAt.of_le (by simp)
  · intro s hs
    rw [vel_eq_deriv,h.D.birth_deriv s |>.deriv]
    exact (k s hs).time

variable {w : Hy (V 3)} (ow : Ev (rad w = 1))
include ow

lemma aim_unit : Ev (rad (h.D.aim t w) * rad (h.D.birth t) = 1) :=
  ((h.view (pinned ht)).and ow).mono fun g => g.1.unit (rad_one_ne g.2)

omit ht in
lemma key_zero : Ev (h.D.key 0 w = h.D.v.k w) := by
  filter_upwards [h.JN_zero,h.HN_zero,ow] with _ j a o
  rw [Desk.key,j,a,WaveFrame.wav_eta,rad_neg,o,Vertex.k]

omit ht in
lemma aim_zero : Ev (∃ c : ℝ, 0 < c ∧ h.D.aim 0 w = c • sp (h.D.v.k w)) := by
  filter_upwards [h.key_zero ow, h.view (z:=0) (by rigrow []),ow] with _ k v o
  rw [Desk.aim,pin,zero_smul,Desk.note_eq,k]
  exact ⟨_,v.pos (rad_one_ne o),rfl⟩

lemma key_near :
    ‖h.D.key (pin t) w - h.D.v.k w‖ ≺[low] 1 := by
  have g := lips (x:=pin t) (y:=0) (f:=fun z => h.D.key z w)
    (β:=low) (a:=1) fun {z} m =>
      have gz : ‖z‖ ≺[low] 1 := by rigrow [pinned ht,seg m]
      .comp_left (f:=fun z => (z,w)) (g:=fun p => h.D.key p.1 p.2)
        (by rijet [ow,gz]) (h.key_jet gz ow)
  simp only [sub_zero] at g
  have e : Ev (h.D.key (pin t) w - h.D.v.k w = h.D.key (pin t) w - h.D.key 0 w) :=
    (h.key_zero ow).mono fun h => congrArg _ h.symm
  rigrow [e,g,pinned ht]

end Station

lemma dir_near {x y : Hy (V 3)} {β}
    (g : ‖x-y‖ ≺[β] rad x) : ‖dir x-dir y‖ ≺[β] 1 := by
  have e : Ev (rad x • (dir x - dir y) = x-y - (rad x-rad y) • dir y) :=
    .of_forall (by intro; rw [smul_sub,sub_smul,rad_smul_dir,rad_smul_dir]; abel)
  have l : Ev (|rad x-rad y| ≤ rad (x-y)) := .of_forall (abs_rad_sub_rad_le ..)
  have n : Ev (0 < rad y) := by rigrow [l,g]
  rigrow [e,g,l,n.mono (fun p => rad_dir (rad_pos_iff.mp p))]

/-! ## Retracting the caps

Even if the requested beam aperture gets close to 2 or close to zero,
points of the enlarged cap can be returned to the original cap with
a power modulus. Use angular cosine in a meridian.
-/

namespace Meridian

lemma fallback (c : V 3) : ∃ q : V 3, rad q = 1 ∧ c ⬝ᵥ q = 0 := by
  obtain ⟨x,e,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=dotProductBilin ℝ ℝ c) (by simp))
  have e : c ⬝ᵥ x = 0 := e
  exact ⟨dir x,rad_dir n,by simp [dir,e]⟩

variable {c w : V 3} (oc : rad c = 1)
include oc

lemma dif (ow : rad w = 1) : rad (w-c)^2 = 2 - 2 * (c ⬝ᵥ w) := by
  rw [rad_sq,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    ← rad_sq c,oc,← rad_sq w,ow,dotProduct_comm w]
  ring

lemma decompose (ow : rad w = 1) {d} (de : c ⬝ᵥ w = d) :
    ∃ q t, rad q = 1 ∧ c ⬝ᵥ q = 0 ∧ 0 ≤ t ∧ d^2+t^2=1 ∧ w = d • c + t • q := by
  have e : c ⬝ᵥ (w - d • c) = 0 := by simp [← rad_sq,oc,de]
  have k : d^2+rad (w - d • c)^2 = 1 := by
    rw [rad_sq,sub_dotProduct,smul_dotProduct,e,dotProduct_sub,dotProduct_smul]
    simp [← rad_sq,ow,dotProduct_comm w c,de]
    ring
  by_cases h : w - d • c = 0
  · obtain ⟨q,o,f⟩ := fallback c
    exact ⟨q,_,o,f,rad_nonneg _,k,by rw [h,rad_zero,zero_smul,add_zero,sub_eq_zero.mp h]⟩
  · exact ⟨_,_,rad_dir h,by rw [dir,dotProduct_smul,e,smul_zero],rad_nonneg _,k,
      by rw [rad_smul_dir,add_sub_cancel]⟩

lemma sq {q} (oq : rad q = 1) (e : c ⬝ᵥ q = 0) (x y : ℝ) :
    rad (x • c + y • q) ^ 2 = x^2+y^2 := by
  rw [rad_sq]
  simp [dotProduct_comm q c,e,← rad_sq,oc,oq,pow_two]

omit oc in
lemma close {d d' t t' : ℝ} (t0 : 0 ≤ t) (t0' : 0 ≤ t')
    (h : d^2+t^2=1) (h' : d'^2+t'^2=1) (le : d ≤ d') :
    (d-d')^2+(t-t')^2 ≤ 4*(d'-d) := by
  have ld : -1 ≤ d := by nlinarith only [h,sq_nonneg (1+d)]
  have rd : d' ≤ 1 := by nlinarith only [h',sq_nonneg (1-d')]
  have z := sub_nonneg.mpr le
  rcases le_total t t' with l|l
  · linear_combination 2 * (d'-d) * ld + h' - h + 2 * t * l + 2 * le
  · linear_combination 2 * (d'-d) * rd + h - h' + 2 * t' * l + 2 * le

lemma step (ow : rad w = 1) {d' : ℝ} (le : c ⬝ᵥ w ≤ d') (up : d' ≤ 1) :
    ∃ n, rad n = 1 ∧ c ⬝ᵥ n = d' ∧ rad (w-n)^2 ≤ 4*(d' - c ⬝ᵥ w) := by
  generalize de : c ⬝ᵥ w = d at *
  obtain ⟨q,t,oq,e,t0,g,k⟩ := decompose oc ow de
  have l : -1 ≤ d := by nlinarith only [g,sq_nonneg (1+d)]
  let t' := Real.sqrt (1-d'^2)
  have g' : d'^2+t'^2 = 1 :=
    (add_comm ..).trans (eq_sub_iff_add_eq.mp (Real.sq_sqrt (by nlinarith only [up,l.trans le])))
  let n := d' • c + t' • q
  refine ⟨n,?_,?_,?_⟩
  · have h : rad n ^ 2 = 1 := (sq oc oq e _ _).trans g'
    nlinarith only [h,rad_nonneg n]
  · simp [n,e,← rad_sq,oc]
  · rw [show w-n = (d-d') • c + (t-t') • q by rw [sub_smul,sub_smul,k]; unfold n; abel,
      sq oc oq e]
    exact close t0 (Real.sqrt_nonneg _) g g' le

lemma move (ow : rad w = 1) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (m : rad (w-c) ≤ a+r) :
    ∃ n, rad n = 1 ∧ rad (n-c) ≤ a ∧ rad (w-n)^2 ≤ 8*r := by
  rcases le_or_gt (rad (w-c)) a with l|l
  · exact ⟨w,ow,l,by simp; positivity⟩
  have f := dif oc ow
  have l2 : rad (w-c) ≤ 2 := by linarith only [rad_sub_le w c,ow,oc]
  obtain ⟨n,on,e,g⟩ := step oc ow (d':=1-a^2/2) (by nlinarith only [f,l,ha]) (by nlinarith)
  refine ⟨n,on,by nlinarith only [e,dif oc on,ha],?_⟩
  have l4 : rad (w-c)+a ≤ 4 := by linarith
  have z := rad_nonneg (w-c)
  linear_combination g - 2*f + 2*(rad (w-c)+a)*m + 2*r*l4

end Meridian

lemma retract {b : Beam} (g : b.Good) {w} (ow : rad w = 1) {r} (hr : 0 ≤ r)
    (m : w ∈ b.sector r) :
    ∃ n, rad n = 1 ∧ n ∈ b.area ∧ rad (w-n)^2 ≤ 8*r := by
  simp only [Beam.sector,mem_ofPred_eq] at m
  rcases min_lt_iff.mp m with l|l
  · obtain ⟨n,o,h,e⟩ := Meridian.move g.c1 ow g.aperture hr l.le
    exact ⟨n,o,min_le_of_left_le h,e⟩
  · obtain ⟨n,o,h,e⟩ := Meridian.move g.c2 ow g.aperture hr l.le
    exact ⟨n,o,min_le_of_right_le h,e⟩

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable {w : Hy (V 3)} (ow : Ev (rad w = 1))
    {k : Hy Half} (mw : Ev (w ∈ (tube d i 4).sector k))
include ow mw

lemma extends_sector : ∃ n : Hy (V 3), Ev (rad n = 1 ∧ n ∈ sky d i.1 k) ∧
    ‖w-n‖ ≺[low] 1 := by
  simp only [tube,Beam.tube,Beam.wing] at mw
  cases e : weak
  · refine ⟨w,ow.and ?_, by simp only [sub_self,norm_zero]; rigrow []⟩
    simp only [sky,e,Bool.false_eq_true,↓reduceIte] at mw ⊢
    filter_upwards [mw,δ_lt] with _ mw l
    revert mw
    cases k
    · exact id
    · simp only [Beam.sector,Beam.both,Kit.sectors,mem_ofPred_eq,sub_neg_eq_add]
      intro h; linarith only [h,l]
  · simp only [e,↓reduceIte] at mw
    have g : Ev (∃ n, rad n = 1 ∧ n ∈ sky d i.1 k ∧ rad (w-n)^2 ≤ 8*(4*δ)) := by
      filter_upwards [h.beam,h.has,δ_pos,ow,mw] with _ g hi p o m
      rw [sky,e,ite_eq_left rfl]
      exact retract (g _ hi).1 o (by positivity) m
    obtain ⟨n,gn⟩ := ev_exists.mp g
    exact ⟨n,gn.left.and gn.right.left, by rigrow [gn.right.right,margin_tick,low_light]⟩

variable [CurvatureAPI] {t : Hy ℝ} (ht : t ≺[low] 1)
include ht

lemma aim_launch : Ev (launch d i k (h.D.birth t) (h.D.aim t w)) := by
  obtain ⟨n,g,wn⟩ := h.extends_sector ow mw
  let a : Hy (V 4) := h.D.key (pin t) w
  have e : Ev (a - h.D.v.k n = a - h.D.v.k w +
      (h.D.v.E⁻¹)ᵀ *ᵥ tx 0 (-(w-n))) :=
    .of_forall (by
      intro
      unfold Vertex.k
      rw [show tx 0 (-(w-n)) = tx 1 (-w) - tx 1 (-n) by rw [← tx_sub,sub_self]; congr 1; abel,
        mulVec_sub]; abel)
  have d0 : ‖dir (sp a) - dir (sp (h.D.v.k n))‖ ≺[low] 1 := by
    apply dir_near
    simp only [← sp_sub]
    rigrow [wn,e,h.key_near ht ow,h.key_size (pinned ht) ow,h.sound.inv.trans.bound]
  have dist : Ev (‖dir (sp a) - dir (sp (h.D.v.k n))‖ ≤ budget⁻¹) := by rigrow [d0,B_tick]
  have near : Ev (‖h.D.birth t-h.D.v.x‖ ≤ rad h.D.v.x / budget) := by
    rigrow [(h.birth_local ht).tiny,B_tick]
  filter_upwards [h.aim_unit ht ow,h.has,h.view (pinned ht),ow,g,dist,near] with
    _ u hi v o g dist near
  refine ⟨hi,u,near,_,g.2,g.1,?_⟩
  rw [Desk.aim,Desk.note_eq,dir_smul (v.pos (rad_one_ne o))]
  exact dist

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
