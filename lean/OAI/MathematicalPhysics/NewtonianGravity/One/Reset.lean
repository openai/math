module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Seat
public import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge
public import OAI.MathematicalPhysics.NewtonianGravity.RotationCalculus
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus

/-!
# Removing a group similarity

Exact relations of the `reset` operations near the diagonal. These act
by a *fixed* rotation and velocity similarity; useful for resetting
both ends of the same flight at once, so resetting more than just
the base point itself. Locally the spinor lift multiplies correctly.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One
open Three (Dim)
open Set Filter
open scoped Topology FastNormed FastRotation FastBox

set_option maxSynthPendingDepth 3

variable {p d : ℕ} (hd : d = 2 ∨ d = 3)

namespace Gr

variable {g h : Gr d}

/-- Chart margin for resetting h by g. -/
structure Ready (g h : Gr d) : Prop where
  pos : 0 < g.sigma
  right : 0 < h.sigma
  den : cayleyDen (g.R * h.Q) ≠ 0
  dot : 0 < Spinor.dot (Spinor.cayley g.rot) (Spinor.cayley h.rot)

lemma isRot_R (g : Gr d) (hd : d = 2 ∨ d = 3) : IsRot g.R :=
  (g.isRot_Q hd).vadj

lemma R_mul_Q (g : Gr d) (hd : d = 2 ∨ d = 3) : g.R * g.Q = 1 :=
  (g.isRot_Q hd).isOrth.vadj_mul

lemma Ready.refl (hd : d = 2 ∨ d = 3) (hg : 0 < g.sigma) : g.Ready g :=
  ⟨hg, hg, by rw [R_mul_Q _ hd, cayleyDen_one]; norm_num,
    (Spinor.dot_cayley hd _).symm ▸ zero_lt_one⟩

private lemma analyticQ (g : Gr d) : AnalyticAt ℝ Q g :=
  (analyticAt_cayleyRot _).fun_comp analyticAt_fst

lemma analyticAt_R (g : Gr d) : AnalyticAt ℝ R g :=
  AnalyticAt.ngClm (analyticQ g) vadj

private lemma analyticSigma (g : Gr d) : AnalyticAt ℝ sigma g :=
  analyticAt_fst.fun_comp analyticAt_snd

private lemma analyticRQ (x : Gr d × Gr d) :
    AnalyticAt ℝ (fun x => x.1.R * x.2.Q) x :=
  ((analyticAt_R _).fun_comp analyticAt_fst).fun_mul
    ((analyticQ _).fun_comp analyticAt_snd)

include hd

lemma isOpen_ready : IsOpen {x : Gr d × Gr d | x.1.Ready x.2} := by
  apply isOpen_iff_mem_nhds.2
  intro x hx
  change Ready _ _ at hx
  have hlift (g : Gr d) : AnalyticAt ℝ (fun g => Spinor.cayley g.rot) g :=
    (Spinor.analyticAt_cayley hd _).fun_comp analyticAt_fst
  have hdot := AnalyticAt.ngBilinear (hf := ((hlift x.1).fun_comp (analyticAt_fst (p := x)))) Spinor.dot
    ((hlift _).fun_comp analyticAt_snd)
  have hl := (analyticSigma _).fun_comp (analyticAt_fst (p := x))
  have hr := (analyticSigma _).fun_comp (analyticAt_snd (p := x))
  have hden := (analyticAt_cayleyDen _).fun_comp (analyticRQ x)
  filter_upwards [hl.continuousAt.eventually (lt_mem_nhds hx.pos),
    hr.continuousAt.eventually (lt_mem_nhds hx.right),
    hden.continuousAt.eventually_ne hx.den,
    hdot.continuousAt.eventually (lt_mem_nhds hx.dot)] with y h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

lemma Ready.reset_Q (r : g.Ready h) : (g.reset h).Q = g.R * h.Q :=
  left_Q hd (g.isRot_R hd) r.den _ _

omit hd

lemma reset_sigma (g h : Gr d) : (g.reset h).sigma = g.sigma⁻¹ * h.sigma := rfl

lemma reset_zeta (g h : Gr d) : (g.reset h).zeta = h.zeta := one_mul _

lemma Ready.sigma_pos (r : g.Ready h) : 0 < (g.reset h).sigma :=
  mul_pos (inv_pos.mpr r.pos) r.right

lemma analyticAt_reset {x : Gr d × Gr d} (r : x.1.Ready x.2) :
    AnalyticAt ℝ (fun x => x.1.reset x.2) x :=
  ((analyticAt_cayleyInv r.den).fun_comp_of_eq (analyticRQ x) rfl).prod
    ((((analyticSigma _).fun_inv r.pos.ne').fun_comp analyticAt_fst).fun_mul
      ((analyticSigma _).fun_comp analyticAt_snd) |>.prod
      (analyticAt_const.fun_mul (AnalyticAt.ngSnd (AnalyticAt.ngSnd analyticAt_snd))))

include hd

lemma reset_self (hg : 0 < g.sigma) : g.reset g = atZeta d g.zeta :=
  Prod.ext (show cayleyInv (g.R * g.Q) = 0 by rw [R_mul_Q _ hd, cayleyInv_one])
    (Prod.ext (inv_mul_cancel₀ hg.ne') (g.reset_zeta _))

lemma resetSeat_rep (c : Seat p d) (hc : 0 < c.gr.sigma) :
    c.gr.resetSeat c = c.rep :=
  Prod.ext (Prod.ext (reset_self hd hc) rfl) rfl

lemma Ready.R_comp (r : g.Ready h) : (g.reset h).R * g.R = h.R := by
  change vadj (g.reset h).Q * _ = _
  rw [r.reset_Q hd, vadj_mul_V, mul_assoc, (g.isRot_R hd).isOrth.vadj_mul, mul_one]; rfl

lemma Ready.ang_comp (r : g.Ready h) (a : Biv d) :
    (g.reset h).resetAng (g.resetAng a) = h.resetAng a := by
  change (g.sigma⁻¹ * h.sigma) • wedgeMap _ (g.sigma • wedgeMap _ a) = _
  rw [map_smul, smul_smul, mul_comm (_⁻¹) _, mul_assoc,
    inv_mul_cancel₀ r.pos.ne', mul_one, ← mul_apply_eq_comp, ← wedgeMap_mul, r.R_comp hd]
  rfl

omit hd in
lemma Ready.energy_comp (r : g.Ready h) (e : ℝ) :
    (g.reset h).resetEnergy (g.resetEnergy e) = h.resetEnergy e := by
  unfold resetEnergy
  rw [reset_sigma, div_div, ← mul_pow, ← mul_assoc, mul_inv_cancel₀ r.pos.ne', one_mul]

open Spinor in
private lemma bar_cayley (a : Biv d) :
    bar (cayley a) = cayley (-a) := by
  have e : bar (one d) = one d := by
    rw [bar_apply, re_one hd, mul_one, two_smul ℝ, add_sub_cancel_right]
  rw [cayley, cayley, map_smul, map_add, bar_imag hd, e, norm_neg, map_neg]

omit hd in
lemma R_eq (g : Gr d) : g.R = cayleyRot (-g.rot) := vadj_cayleyRot _

open Spinor in
lemma frame_neg_lift (g : Gr d) : frame (cayley (-g.rot)) = g.R := by
  rw [frame_cayley hd, R_eq]

open Spinor in
lemma unlift (g : Gr d) (v : Spinor d) :
    mul (cayley (-g.rot)) (mul (cayley g.rot) v) = v := by
  rw [← bar_cayley hd, ← Spinor.mul_assoc hd, bar_mul_self hd,
    dot_cayley hd, one_smul, Spinor.one_mul hd]

open Spinor in
lemma Ready.lift (r : g.Ready h) :
    cayley (g.reset h).rot = mul (cayley (-g.rot)) (cayley h.rot) := by
  apply eq_of_pos hd (re_cayley_pos hd _)
  · change 0 < re _
    rw [← bar_cayley hd, re_bar_mul hd]
    exact r.dot
  · rw [frame_cayley hd, frame_mul hd, frame_neg_lift hd, frame_cayley hd]
    exact r.reset_Q hd
  · rw [I_mul hd, dot_cayley hd, _root_.one_mul, I, I, dot_cayley hd, dot_cayley hd]

lemma resetSpinor_J (hg : 0 < g.sigma) (v : Spinor d) :
    (g.resetSpinor v).J = g.resetAng v.J := by
  rw [resetSpinor, smul_apply, Spinor.J_smul hd, Real.sq_sqrt hg.le,
    Spinor.J_mul hd, Spinor.dot_cayley hd, one_smul, frame_neg_lift hd]
  rfl

lemma Ready.reset_makeY (r : g.Ready h) (y₀ : Y (Fin p) d) (ξ : Shape p d) (a : Biv d) :
    makeY y₀ ξ (g.reset h) (g.resetAng a) = g.resetY (makeY y₀ ξ h a) := by
  simpa only [one_div, inv_pow, inv_inv] using!
    makeY_left hd (isRot_R g hd) r.den (inv_pos.mpr r.pos).ne' one_ne_zero y₀ ξ a

end Gr

namespace Enc

variable {D : Dim} (r : Enc D) {g : Gr D.d} {c : Seat D.p D.d}

lemma reset_w (h : g.Ready c.gr) :
    r.w (g.resetSeat c) = g.resetSpinor (r.w c) := by
  let v := r.w₀ + c.beta
  change (Real.sqrt (g.sigma⁻¹ * c.gr.sigma))⁻¹ •
    Spinor.mul (Spinor.cayley (g.reset c.gr).rot) v =
    Real.sqrt g.sigma • Spinor.mul (Spinor.cayley (-g.rot))
      ((Real.sqrt c.gr.sigma)⁻¹ • Spinor.mul _ v)
  rw [Real.sqrt_mul (inv_pos.mpr h.pos).le, Real.sqrt_inv, mul_inv, inv_inv,
    h.lift D.hd, Spinor.mul_assoc D.hd, map_smul, smul_smul]

lemma reset_extAng (h : g.Ready c.gr) (a : Biv D.d) :
    r.extAng (g.resetAng a) (g.resetSeat c) = g.resetAng (r.extAng a c) := by
  rw [extAng, reset_w r h, Gr.resetSpinor_J D.hd h.pos, extAng, map_sub, map_smul]

lemma reset_y (h : g.Ready c.gr) (a : Biv D.d) :
    r.y (g.resetAng a) (g.resetSeat c) = g.resetY (r.y a c) := by
  rw [y, reset_extAng r h]
  exact h.reset_makeY D.hd _ _ _

lemma reset_base (h : g.Ready c.gr) (a : Biv D.d) :
    r.base (g.resetAng a) (g.resetSeat c) = g.resetBase (r.base a c) :=
  Prod.ext ((congrArg (r.sign • ·) (r.reset_y h a)).trans (map_smul g.resetY _ _).symm)
    (r.reset_w h)

lemma resetSpinor_w (hc : 0 < c.gr.sigma) :
    c.gr.resetSpinor (r.w c) = r.w₀ + c.beta := by
  rw [Gr.resetSpinor, smul_apply, w, map_smul, Gr.unlift D.hd]
  exact smul_inv_smul₀ (Real.sqrt_pos_of_pos hc).ne' _

end Enc

namespace Gr

open Three.Dim

lemma symmetry (D : Dim) {g : Gr D.d} (hg : 0 < g.sigma) :
    ∃ F : D.Symmetry, F.Diag ∧ F.action = g.sigma ∧ F.extR = g.R ∧
      (∀ e, F.energy * e = g.resetEnergy e) ∧ F.base = g.resetBase := by
  let F : D.Symmetry :=
    ⟨_, Real.sqrt_pos_of_pos hg, _, g.isRot_R D.hd, _, Spinor.dot_cayley D.hd (-g.rot)⟩
  have he : F.action = g.sigma := Real.sq_sqrt hg.le
  refine ⟨F, (g.frame_neg_lift D.hd).symm, he, rfl, ?_, ?_⟩
  · intro e
    rw [Symmetry.energy, Symmetry.length, he, mul_comm]
    exact (div_eq_mul_inv ..).symm
  · have h : F.stick = g.resetY := by
      rw [Symmetry.stick, Symmetry.length, Symmetry.speed, he]
      exact ContinuousLinearMap.ext (fun y => (Y.act_scale g.R _ _ y).symm)
    rw [Symmetry.base, h]
    rfl

lemma analyticAt_resetAng (g : Gr d) : AnalyticAt ℝ resetAng g :=
  (analyticSigma g).fun_smul ((analyticAt_wedgeMap _).fun_comp (analyticAt_R _))

lemma analyticAt_resetSeat {x : Gr d × Seat p d} (r : x.1.Ready x.2.gr) :
    AnalyticAt ℝ (fun x => x.1.resetSeat x.2) x :=
  (((analyticAt_reset (x := (x.1, x.2.gr)) r).fun_comp_of_eq
    (analyticAt_fst.prod (AnalyticAt.ngFst (AnalyticAt.ngFst analyticAt_snd))) rfl).prod
    (AnalyticAt.ngSnd (AnalyticAt.ngFst analyticAt_snd))).prod (AnalyticAt.ngSnd analyticAt_snd)

lemma analyticAt_resetFull {x : Gr d × Biv d × Seat p d} (r : x.1.Ready x.2.2.gr) :
    AnalyticAt ℝ (fun x => x.1.resetFull x.2) x := by
  change AnalyticAt ℝ (fun x => (x.1.resetAng x.2.1, x.1.resetSeat x.2.2)) x
  refine AnalyticAt.prod ?_ ?_
  · exact AnalyticAt.ngClmApply ((analyticAt_resetAng _).fun_comp (analyticAt_fst (p := x))) (AnalyticAt.ngFst analyticAt_snd)
  · have t := (analyticAt_resetSeat (x := (x.1, x.2.2)) r).fun_comp_of_eq
      ((analyticAt_fst (p := x)).prod (AnalyticAt.ngSnd analyticAt_snd)) rfl
    exact t

end Gr
end OAI.MathematicalPhysics.NewtonianGravity.One
