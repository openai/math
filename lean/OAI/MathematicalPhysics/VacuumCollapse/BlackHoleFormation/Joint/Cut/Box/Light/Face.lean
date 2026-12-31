module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.CutOptic

/-!
# Null ray labels on the face

At a face point, in coordinates `q = (t,a)`, we record a covector's
weight and slope. With nonzero weight its pullback equals

`weight • (dt − slope · da)`.

Conversely a slope specifies the tangential momentum after weight-one
normalization, and thus the transverse null phase point of that weight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise unitInterval
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open Optic

@[expose] public section
open SmoothBranching

variable (B : Box) (b : Bool)

/-- Data at a starting point of a ray, over which we can vary all labels. -/
structure Start (B : Box) (b : Bool) (q : Face) : Prop where
  reg : B.Regular
  lt : q.1 < B.last

def weight (q : Face) (π : V 4) : ℝ :=
  π ⬝ᵥ fderiv ℝ (B.pos b) q (1,0)

def grade (q : Face) (π : V 4) : V 2 :=
  -(weight B b q π)⁻¹ •
    (fun i => π ⬝ᵥ fderiv ℝ (B.pos b) q (0, Pi.single i 1))

private def J (q : Face) : Face →L[ℝ] V 3 :=
  fderiv ℝ (fun q => sp (B.pos b q)) q

/-- Weight-one tangential momentum. -/
@[no_expose] def head (q : Face) (s : V 2) : V 3 := fun i =>
  let d := (J B b q).inverse (Pi.single i 1)
  d.1 - s ⬝ᵥ d.2

variable {B b} {q : Face} {π : V 4}

lemma read {k : ℝ} (hk : k ≠ 0) {s : V 2}
    (h : ∀ d, π ⬝ᵥ fderiv ℝ (B.pos b) q d = k * (d.1 - s ⬝ᵥ d.2)) :
    weight B b q π = k ∧ grade B b q π = s := by
  have hw : weight B b q π = k := by simp [weight, h]
  refine ⟨hw, funext fun i => ?_⟩
  simp [grade, h, hw, ← mul_assoc, hk]

private lemma dual {n : ℕ} (L : V n →L[ℝ] ℝ) (v) :
    L v = (fun i => L (Pi.single i 1)) ⬝ᵥ v := by
  rw [dotProduct_comm]
  exact clm_apply_eq_sum L v

private lemma write (h : weight B b q π ≠ 0) (d : Face) :
    π ⬝ᵥ fderiv ℝ (B.pos b) q d =
      weight B b q π * (d.1 - grade B b q π ⬝ᵥ d.2) := by
  let L := dotProductB π ∘L fderiv ℝ (B.pos b) q
  have : L d = d.1 * L (1,0) + L (0,d.2) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  change L d = _
  rw [this, grade, smul_dotProduct, smul_eq_mul, neg_mul, sub_neg_eq_add,
    mul_add, mul_inv_cancel_left₀ h, mul_comm d.1]
  exact congrArg (_ + ·) (dual (L ∘L .inr ..) d.2)

namespace Start
open SmoothBranching.Extensions

variable (a : Start B b q)
include a

lemma eventually : ∀ᶠ q' in 𝓝 q, Start B b q' :=
  (continuousAt_fst.eventually (eventually_lt_nhds a.lt)).mono fun _ h => ⟨a.reg, h⟩

lemma info :
    B.pos b q ∈ B.core ∧ B.pos b q 0 = 0 ∧ Far.t (B.pos b q) = q.1 :=
  (a.reg.charts _ a.lt.le).mapsTo (mem_univ _)

lemma dom : B.pos b q ∈ B.domain := a.reg.through a.info.1

private lemma cd2 : ContDiffAt ℝ 2 (B.pos b) q := a.reg.pos_cd _ _ a.lt.le

lemma cd : ContDiffAt ℝ 1 (B.pos b) q := a.cd2.of_le (by decide)

lemma tan (d : Face) :
    HasTan q d (B.pos b) (fderiv ℝ (B.pos b) q d) :=
  .of_diff (a.cd.differentiableAt one_ne_zero)

lemma cd_grade (hw : weight B b q π ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (grade B b)) (q,π) := by
  have h (d : Face) :
      ContDiffAt ℝ 1 (fun z => z.2 ⬝ᵥ fderiv ℝ (B.pos b) z.1 d) (q,π) :=
    contDiffAt_snd.dotProduct (((a.cd2.fderiv_right le_rfl).comp _ contDiffAt_fst).clm_apply
      contDiffAt_const)
  exact ((h (1,0)).inv hw).neg.smul (contDiffAt_pi.mpr fun _ => h _)

lemma gen : ∃ c > 0, ∀ π,
    weight B b q π = c * sharp B (B.pos b q) π 0 := by
  obtain ⟨c, cp, hc⟩ := a.reg.gen b q a.lt.le
  refine ⟨c,cp,fun π => ?_⟩
  rw [← hc, (Light.reg a.dom).dn.bil_comm, bil_sharp a.dom]
  rfl

lemma d_zero (d : Face) : fderiv ℝ (B.pos b) q d 0 = 0 :=
  tangent_eq ((a.tan d).eval 0) (HasTan.const ..) (EventuallyEq.refl _ _)

private lemma jac (d : Face) : J B b q d = sp (fderiv ℝ (B.pos b) q d) :=
  (a.tan d).sp.eq

private lemma inv : (J B b q).IsInvertible := by
  refine invertible (txCLE 2).finrank_eq fun d hd => a.reg.pos_rank b q a.lt.le ?_
  rw [map_zero, ← tx_sp (fderiv ℝ (B.pos b) q d), ← a.jac, hd, a.d_zero]
  exact tx_sp 0

private lemma pair (π d) :
    π ⬝ᵥ fderiv ℝ (B.pos b) q d = sp π ⬝ᵥ J B b q d := by
  conv_lhs => rw [← tx_sp π, dot_tx, a.d_zero, mul_zero, zero_add, ← a.jac]

lemma cd_head (s) : ContDiffAt ℝ 1 (Function.uncurry (head B b)) (q,s) := by
  have cd : ContDiffAt ℝ 1 (J B b) q := a.cd2.sp.fderiv_right le_rfl
  refine contDiffAt_pi.mpr fun i => ?_
  have hd : ContDiffAt ℝ 1 (fun z => (J B b z.1).inverse (Pi.single i 1)) (q,s) :=
    ((a.inv.contDiffAt_map_inverse.comp q cd).comp (q,s) contDiffAt_fst).clm_apply contDiffAt_const
  exact hd.fst.sub (contDiffAt_snd.dotProduct hd.snd)

lemma contact {s} (hp : sp π = head B b q s) (d) :
    π ⬝ᵥ fderiv ℝ (B.pos b) q d = d.1 - s ⬝ᵥ d.2 := by
  let L : Face →L[ℝ] ℝ := .fst .. - dotProductB s ∘L .snd ..
  rw [a.pair, hp, ← show L ((J B b q).inverse (J B b q d)) = d.1 - s ⬝ᵥ d.2 by
    rw [a.inv.inverse_apply_self]; rfl]
  exact (dual (L ∘L (J B b q).inverse) _).symm

lemma normalized (hw : weight B b q π ≠ 0) :
    sp ((weight B b q π)⁻¹ • π) = head B b q (grade B b q π) := by
  funext i
  unfold head; dsimp only
  rw [← dotProduct_single_one (sp _) i, ← inv_mul_cancel_left₀ hw (_ - _),
    ← write hw, ← smul_eq_mul, ← smul_dotProduct, a.pair, a.inv.self_apply_inverse]

lemma allowed (s) : Allowed B (B.pos b q) (head B b q s) := by
  obtain ⟨c, cp, hc⟩ := a.gen
  refine allowed_of_const a.dom (inv_pos.mpr cp) fun r => mul_left_cancel₀ cp.ne' ?_
  rw [← hc, weight, a.contact (sp_tx r (head B b q s)), mul_inv_cancel₀ cp.ne']
  simp

end Start

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light
