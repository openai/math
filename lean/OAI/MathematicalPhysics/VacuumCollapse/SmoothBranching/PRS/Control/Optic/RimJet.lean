module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticDeck

/-!
# Cylindrical jets of profile derivatives

Convenience lemmas for the `CJ` and `CJfast` conventions of
`Optic.Deck`. In particular relative-coordinate bounds are preserved
by radius jets and angle derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false

public section
noncomputable section

open scoped Ultra.Grow

open Cyl Filter Ultra WJ
open Render (rj1)
open scoped ContDiff Topology FastInstances FastInstances.Normed

local notation "X4" => V 4

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Budget} {A : Hy ℝ} {f : Hy (X4 → E)} {g : Hy (X4 × ℝ → E)}
  {x : Hy X4} {t : Hy ℝ}

private lemma dir_bound : ‖dir x‖ ≲[B] 1 := by
  refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro i
  by_cases hx : x = 0
  · rw [hx, dir_zero, norm_zero]; exact zero_le_one
  · exact (norm_le_rad _).trans_eq (rad_dir hx)

private lemma fst_smooth : SmoothJetAt B 1 Prod.fst (dir x, t) :=
  .of_clm (L := ContinuousLinearMap.fst ℝ X4 ℝ) (by ugrow []) dir_bound

lemma CJ.fast (h : CJ B A f x) (t : Hy ℝ) :
    CJfast B A (fun z => f z.1) x t :=
  fst_smooth.comp_left h

lemma CJfast.slice (h : CJfast B A g x t) : CJ B A (fun y => g (y, t)) x := by
  refine h.comp_centered (f := fun y => (y, t)) ?_
  exact ((JAt.id dir_bound).sub (.const dir_bound)).prodMk
    (.const (c := t - t) (by simp only [sub_self, norm_zero]; ugrow []))

lemma rj1_rescale {a : ℝ} (ha : 0 ≤ a) (f : X4 → E) (x : X4) :
    rj1 (fun y => f (a • y)) x = rj1 f (a • x) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change rad x • pd i _ x = rad (a • x) • pd i f (a • x)
  rw [pd, fderiv_comp_smul, rad_smul, abs_of_nonneg ha, mul_comm a, mul_smul]
  rfl

lemma rj1_slice {f : X4 × ℝ → E} {y : X4} {θ : ℝ}
    (h : DifferentiableAt ℝ f (y, θ)) :
    rj1 (fun u => f (u, θ)) y =
      (f (y, θ), rad y • fun i => fderiv ℝ f (y, θ) (Pi.single i 1, 0)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  have hd := h.hasFDerivAt.comp (f := fun x => (x, θ)) y
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const θ y))
  exact congrArg (rad y • ·) (DFunLike.congr_fun hd.fderiv (Pi.single i 1))

private lemma rad_smooth (hx : Ev (x ≠ 0)) : SmoothJetAt B 1 rad (dir x) :=
  .of_compact (isCompact_rad_eq 1) (fun _ h =>
    contDiffAt_rad (rad_pos_iff.mp (zero_lt_one.trans_eq h.symm))) (hx.mono fun h => rad_dir h)

private lemma jfast_smooth (hx : Ev (x ≠ 0)) (h : SmoothJetAt B A g (dir x, t)) :
    SmoothJetAt B A (fun z => rj1 (fun y => g (y, z.2)) z.1) (dir x, t) := by
  have hg (i : Fin 4) : SmoothJetAt B A (fun z => fderiv ℝ g z (Pi.single i 1, 0)) (dir x, t) :=
    h.fderiv.map (ContinuousLinearMap.apply ℝ E _)
  refine (h.prodMk (((fst_smooth.comp_left (rad_smooth hx)).smul
    (JAt.pi hg)).mono (by ugrow []))).congr ?_
  exact h.sm.mono fun h =>
    ((h.of_le (m := 1) (by decide)).eventually (by decide)).mono fun _ h' =>
      rj1_slice (h'.differentiableAt (by decide))

lemma CJfast.rj1 (h : CJfast B A g x t) (hx : Ev (x ≠ 0)) :
    CJfast B A (fun z => rj1 (fun y => g (y, z.2)) z.1) x t :=
  (jfast_smooth hx h).congr (.of_forall (.of_forall fun z =>
    (rj1_rescale (rad_nonneg x) (fun y => g (y, z.2)) z.1).symm))

lemma CJ.rj1 (h : CJ B A f x) (hx : Ev (x ≠ 0)) : CJ B A (rj1 f) x :=
  ((h.fast 0).rj1 hx).slice

lemma dTheta_rescale {a : ℝ} (ha : a ≠ 0) (g : X4 × ℝ → E) (z : X4 × ℝ) :
    dTheta (fun u => g (a • u.1, u.2)) z = dTheta g (a • z.1, z.2) := by
  let e := (LinearEquiv.smulOfNeZero ℝ X4 a ha).toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)
  change fderiv ℝ (g ∘ e) z (0, 1) = fderiv ℝ g (e z) (0, 1)
  rw [e.comp_right_fderiv]
  exact congrArg (fderiv ℝ g (e z)) (show e (0, 1) = (0, 1) from Prod.ext (smul_zero a) rfl)

lemma CJfast.dTheta (h : CJfast B A g x t) (hx : Ev (x ≠ 0)) :
    CJfast B A (dTheta g) x t :=
  (h.fderiv.map (ContinuousLinearMap.apply ℝ E (0, 1))).congr
    (hx.mono fun h => .of_forall fun _ => (dTheta_rescale (rad_pos_iff.mpr h).ne' ..).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
