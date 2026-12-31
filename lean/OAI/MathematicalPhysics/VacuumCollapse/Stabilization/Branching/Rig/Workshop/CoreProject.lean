module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreMatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Projecting to ray endpoints

Common optical identities for the plane and cone charts.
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

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar

/-! ## Differential on a plot -/

open Branching.Rig.Flight SmoothBranching.Rig.Flight

section
variable {g : Met} {x : V 4} {p : V 3} {q : ℝ}

def offset (g : Met) (x : V 4) (p : V 3) (q : ℝ)
    (dx : V 4) (dp : V 3) (dq : ℝ) : V 4 :=
  fderiv ℝ (inputs (event g)) (x 0, (sp x,p), q) (dx 0, (sp dx,dp), dq)

lemma pos_tan {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {z u : A} {X : A → V 4} {P : A → V 3} {Q : A → ℝ} {dx dp dq}
    (r : Reach g (X z) (P z) (Q z))
    (hx : HasTan z u X dx) (hp : HasTan z u P dp) (hq : HasTan z u Q dq) :
    HasTan z u (fun a => pos g (X a) (P a) (Q a)) (offset g (X z) (P z) (Q z) dx dp dq) :=
  ((hx.eval 0).prod ((hx.sp.prod hp).prod hq)).comp
    (.of_diff r.lives.cd1_event.differentiableAt_one)

lemma offset_dot (r : Reach g x p q) (dx dp dq) :
    terminal g x p q ⬝ᵥ offset g x p q dx dp dq = wav (g x) p ⬝ᵥ dx := by
  simpa only [cov,tx_sp] using! r.lives.contact (dx 0) (sp dx,dp) dq

def glide (g : Met) (x : V 4) (p : V 3) (q : ℝ) :=
  tang (g (pos g x p q)) (Flight.mom g x p q)

lemma offset_ang (r : Reach g x p q) (dp dq) :
    offset g x p q 0 dp dq =
      tx 0 (phaseD (Bichar.ray g) (x 0) (sp x,p) q (0,dp)).1 +
        dq • glide g x p q := by
  have k : HasTan (x 0,(sp x,p),q) (0,(0,dp),dq) (inputs (Bichar.ray g)) _ :=
    .of_diff r.lives.cd1.differentiableAt_one
  have e := ((HasTan.id _ _).snd.snd.tx k.fst).eq
  rw [r.lives.fderiv_ray,zero_smul,sub_zero,Prod.fst_add,Prod.smul_fst] at e
  rw [offset,Pi.zero_apply,sp_zero]
  refine e.trans ?_
  rw [glide,tang,← tx_smul,← tx_add,zero_add,mul_one]
  rfl

lemma offset_time (r : Reach g x p q) (dq) :
    offset g x p q 0 0 dq = dq • glide g x p q := by
  simp [offset_ang r, Prod.mk_zero_zero]

end

namespace Desk

variable (D : Desk)

/-- Ray endpoint projected to coordinates `z`. The launch is at normal
coordinate `y` on a screen, bearing `w`, final time `q`.
The two optical identities: pullback of the phase gradient is flat
up to pitch; derivative along bearing follows the ray. -/
structure Image (f : V 4 → V 4) (z y : V 4) (w : V 3) (q : ℝ) : Prop where
  view : D.View y
  unit : rad w = 1
  reach : Reach D.g (D.N y) (D.note y w) q
  value : f z = pos D.g (D.N y) (D.note y w) q
  diff : DifferentiableAt ℝ f z
  phase (u) :
    terminal D.g (D.N y) (D.note y w) q ⬝ᵥ fderiv ℝ f z u =
      D.pitch y w * (tx 1 (-w) ⬝ᵥ u)
  along : ∃ a : ℝ, 0 < a ∧ fderiv ℝ f z (tx 1 w) =
      a • glide D.g (D.N y) (D.note y w) q

def project (y : V 4) (w : V 3) (q : ℝ) := pos D.g (D.N y) (D.note y w) q

variable {D}

lemma image {y : V 4 → V 4} {w : V 4 → V 3} {q : V 4 → ℝ}
    {f : V 4 → V 4} {z}
    (e : f =ᶠ[𝓝 z] (fun u => D.project (y u) (w u) (q u)))
    (view : D.View (y z)) (unit : rad (w z) = 1)
    (reach : Reach D.g (D.N (y z)) (D.note (y z) (w z)) (q z))
    (note : DifferentiableAt ℝ (fun t => D.note t.1 t.2) (y z,w z))
    (dy : DifferentiableAt ℝ y z)
    (dw : DifferentiableAt ℝ w z)
    (dq : DifferentiableAt ℝ q z)
    (screen : ∀ u,
      w z ⬝ᵥ sp (fderiv ℝ y z u) = 0 ∧
      (fderiv ℝ y z u) 0 = tx 1 (-w z) ⬝ᵥ u)
    (along :
      fderiv ℝ y z (tx 1 (w z)) = 0 ∧
      fderiv ℝ w z (tx 1 (w z)) = 0 ∧
      0 < fderiv ℝ q z (tx 1 (w z))) :
    D.Image f z (y z) (w z) (q z) := by
  have tan (u) := pos_tan (z:=z) (u:=u) reach
    ((HasTan.of_diff dy).comp (.of_diff (D.N_cd.contDiffAt.differentiableAt (by decide))))
    (((HasTan.of_diff dy).prod (.of_diff dw)).comp (.of_diff note)) (.of_diff dq)
  unfold project at e
  refine ⟨view,unit,reach,e.self_of_nhds,(tan 0).diff.congr_of_eventuallyEq e,
    fun u => ?_,_,along.2.2,?_⟩
  · rw [e.fderiv_eq,(tan u).eq,offset_dot reach,
      view.screen (rad_one_ne unit) _ (screen u).1,(screen u).2]
  · rw [e.fderiv_eq,(tan _).eq,along.1,along.2.1,Prod.mk_zero_zero,map_zero,map_zero,offset_time reach]

namespace Image

variable {f : V 4 → V 4} {z y : V 4} {w : V 3} {q : ℝ}
variable (h : D.Image f z y w q)
include h

lemma pitch : 0 < D.pitch y w :=
  h.view.pitch_pos (rad_one_ne h.unit)

lemma time : f z 0 = q := by rw [h.value]; rfl

lemma finish : Sliced (D.g (f z)) ∧ Flight.mom D.g (D.N y) (D.note y w) q ≠ 0 := by
  rw [h.value]; exact ⟨h.reach.reverse.regular.sliced,h.reach.reverse.nonzero⟩

lemma pull : (jacmat f z)ᵀ *ᵥ terminal D.g (D.N y) (D.note y w) q =
    D.pitch y w • tx 1 (-w) := by
  have e (u) :
      ((jacmat f z)ᵀ *ᵥ terminal D.g (D.N y) (D.note y w) q) ⬝ᵥ u =
        (D.pitch y w • tx 1 (-w)) ⬝ᵥ u := by
    rw [transpose_mulVec_dot,jacmat_mulVec,h.phase,smul_dotProduct,smul_eq_mul]
  funext i
  simpa using e (Pi.single i 1)

lemma timelike {u} (ht : (SmoothBranching.Cone.ofSlice (D.g (f z))).time (fderiv ℝ f z u)) :
    0 < tx 1 (-w) ⬝ᵥ u := by
  refine pos_of_mul_pos_right ?_ h.pitch.le
  rw [← h.phase,terminal,← h.value]
  exact wav_pos h.finish.1 h.finish.2 ht

lemma alignment {r : ℝ} (pr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧
      SmoothBranching.pull (D.g (f z)) (r • jacmat f z) *ᵥ tx 1 w = -c • tx 1 (-w) := by
  obtain ⟨a,pa,ea⟩ := h.along
  rw [glide,← h.value] at ea
  have neg := aff_neg h.finish.1 h.finish.2
  have l : D.g (f z) *ᵥ tang (D.g (f z)) (Flight.mom D.g (D.N y) (D.note y w) q)
      = (aff (D.g (f z)) (Flight.mom D.g (D.N y) (D.note y w) q))⁻¹ • terminal D.g (D.N y) (D.note y w) q := by
    rw [terminal,← h.value,lower_tang h.finish.1 h.finish.2,inv_smul_smul₀ neg.ne]
  simp only [SmoothBranching.pull,← mulVec_mulVec,transpose_smul,smul_mulVec,mulVec_smul,jacmat_mulVec,ea,l,h.pull]
  simp only [smul_smul]
  refine ⟨-_, neg_pos.mpr ?_, by rw [neg_neg]⟩
  exact mul_neg_of_pos_of_neg pr (mul_neg_of_pos_of_neg pa
    (mul_neg_of_neg_of_pos (inv_neg''.mpr neg) (mul_pos pr h.pitch)))

lemma zero {u} (e : tx 1 (-w) ⬝ᵥ u = 0) : bil (D.H f z) u (tx 1 w) = 0 := by
  obtain ⟨_,_,l⟩ := h.alignment (inv_pos.mpr h.view.length)
  rw [Vec.form,H,J,l,dotProduct_smul,dotProduct_comm,e,smul_zero]

end Image
end Desk
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
