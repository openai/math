module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc

/-!
# Curvature parameter rescaling

In PEC one may adjust the curvature parameter c, permitting
resolution of small curvature. See `scale_sol`, `scale_full`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PolyFamily

open CEFE
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Multiply the spin variables only. -/
def scaleSpin (r : ℝ) : State →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ Tr Spin).prod (r • ContinuousLinearMap.snd ℝ Tr Spin)

variable {r c c' : ℝ} {d : Drum} {P : Problem} {w : V 4 → State} {p : V 4}

lemma scale_tr (s : State) : (scaleSpin r s).tr = s.tr := rfl
lemma scale_spin (s : State) : (scaleSpin r s).spin = r • s.spin := rfl
lemma scale_cof (s : State) (a : TAlg) : (scaleSpin r s).cof a = s.cof a := rfl

lemma scale_r (h : c' * r = c) (a : TAlg) (s : State) :
    (scaleSpin r s).r c' a = s.r c a := by
  have hl : IsLinearMap ℝ (curvature (s.cof a)) := by poly_fam
  rw [State.r, scale_cof, scale_spin, hl.map_smul, smul_smul, h, State.r]

set_option backward.isDefEq.respectTransparency.types false in
lemma scale_raw (h : c' * r = c) (a : TAlg) (s : State) :
    (scaleSpin r s).raw c' a = s.raw c a := by
  simp only [State.raw, scale_r h, State.I, State.A, scale_tr]

lemma scale_principal (m : Mat 4 4) (dw : Frm State) :
    principal m (scaleSpin r ∘ dw) = scaleSpin r (principal m dw) := by
  have hl : IsLinearMap ℝ (fun v => dirac (pull₁ m⁻¹ v)) := by poly_fam
  exact Prod.ext rfl (hl.map_smul r (fun i => (dw i).spin))

lemma scale_lower (h : c' * r = c) (a : TAlg) (da : Frm TAlg) (s : State) :
    lower c' a da (scaleSpin r s) = scaleSpin r (lower c a da s) := by
  have hl (B) : IsLinearMap ℝ (lowerSpin B) := by poly_fam
  have ht : lowerTr c' a da (scaleSpin r s) = lowerTr c a da s := by
    unfold lowerTr
    rw [scale_r h]; rfl
  exact Prod.ext ht ((hl _).map_smul r s.spin)

lemma scale_resid (h : c' * r = P.c) (hw : DifferentiableAt ℝ w p)
    (hs : P.source w p = 0) :
    ({P with c := c'}).resid (scaleSpin r ∘ w) p = scaleSpin r (P.resid w p) := by
  have hd : slowParts P.α (scaleSpin r ∘ w) p = scaleSpin r ∘ slowParts P.α w p := by
    funext i
    rw [Function.comp_apply, slowParts, slowParts, map_smul]
    exact congrArg (_ • ·) (pd_clm_comp (scaleSpin r) hw)
  unfold Problem.resid
  change principal (P.cof w p) (slowParts P.α _ p) +
    lower c' _ _ (scaleSpin r (w p)) - P.source w p = _
  rw [hs, sub_zero, sub_zero, hd, scale_principal, scale_lower h, map_add]

lemma scale_gap :
    ({P with c := c'}).gap d (scaleSpin r ∘ w) p = scaleSpin r (P.gap d w p) := by
  have hl : IsLinearMap ℝ (oddSpin (P.shadow p).normal) := by poly_fam
  exact Prod.ext rfl (hl.map_smul r (w p).spin)

lemma scale_valid (h : P.Valid d p) : ({P with c := c'}).Valid d p where
  allows := h.allows
  cd_a := h.cd_a
  cd_force := h.cd_force
  cd_shadow := h.cd_shadow
  wallLaw hp := ⟨(h.wallLaw hp).law, (h.wallLaw hp).time, (h.wallLaw hp).tang_zero⟩

lemma scale_sol (h : c' * r = P.c) (hs : P.source w p = 0) (hw : P.Sol d w p) :
    ({P with c := c'}).Sol d (scaleSpin r ∘ w) p where
  valid := scale_valid hw.valid
  cd := (scaleSpin r).contDiff.contDiffAt.comp _ hw.cd
  thread := hw.thread
  eqn := by
    rw [scale_resid h (hw.cd.differentiableAt (by decide)) hs, hw.eqn, map_zero]
  bc hp := by rw [scale_gap, hw.bc hp, map_zero]

lemma scale_full (h : c' * r = P.c) {κ : ℝ} (hw : P.Full w κ p) :
    ({P with c := c'}).Full (scaleSpin r ∘ w) κ p := by
  have he : ({P with c := c'}).raw (scaleSpin r ∘ w) = P.raw w :=
    funext fun _ => scale_raw h _ _
  refine ⟨he.symm ▸ hw.1, ?_⟩
  change r • (w p).ψ = 0
  rw [hw.2, smul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
