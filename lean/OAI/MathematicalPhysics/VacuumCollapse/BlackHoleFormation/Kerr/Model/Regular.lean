module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Metric

/-!
# Regularity and stationarity of the model Cartan fields
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open SmoothBranching.CEFE
open scoped Matrix _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {p z : V 4}

lemma f_far (hp : ‖p‖ < 1/100) {r : ℝ} (hr : r ∈ band) (hx : r ≤ 1/5) :
    f p r = 1 := by
  rw [f, div_eq_one_iff_eq (b_pos hp hr).ne', s_far p hx, b_far p hx]
  ring

lemma k_far (p : V 4) (hx : x z ≤ 1/5) :
    k p z = x z ^ 2 * d p z := by
  rw [k, s_far p hx, d, P]; ring

lemma shift_far (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (hx : x z ≤ 1/5) :
    shift p z = (x z * (d p z - 1/2)) • L z := by
  rw [shift, f_far hp hz hx, k_far p hx, sub_self, zero_div, zero_smul, zero_add]
  congr 1
  rcases eq_or_ne (x z) 0 with h|h
  · simp [h]
  · rw [div_eq_iff h]; ring

/-! ## Stationarity -/

section
variable {w : V 4} (p : V 4)

set_option backward.isDefEq.respectTransparency.types false in
lemma I_eq_of_sp_eq (h : sp z = sp w) : I z = I w := by
  simp only [I, N, L, x_eq h, ang_eq h]

lemma shift_eq_of_sp_eq (h : sp z = sp w) : shift p z = shift p w := by
  simp only [shift, k, N, L, q, c, μ, x_eq h, ang_eq h]

set_option backward.isDefEq.respectTransparency.types false in
lemma raw_eq_of_sp_eq (he : sp z = sp w) : raw p z = raw p w := by
  simp only [raw, I_eq_of_sp_eq he, conn, schouten, gamma, lam, rForm, curvature,
    shift_eq_of_sp_eq p he, fderiv_eq_of_sp_eq (shift_eq_of_sp_eq p) he,
    gammaLC, schoutenLC, psi, psiRe, psiIm, quad, B, S, d', d, h, τ, X, Y,
    E, Uplus, Uminus, k', tStar, α, β, γ, J, k, δ, θ, q, c, μ, v, N, L,
    x_eq he, ang_eq he, fderiv_eq_of_sp_eq x_eq he, fderiv_eq_of_sp_eq ang_eq he]

end

/-! ## Some CEFE operations -/

lemma dot_eq (a b : V 3) : dot a b = a ⬝ᵥ b := by
  rw [dotProduct, Fin.sum_univ_three]; rfl

lemma cross_eq (a b : V 3) : cross a b = a ⨯₃ b := by
  ext i; fin_cases i <;> rfl

lemma join_eq (t : ℝ) (a : V 3) : CEFE.join t a = tx t a := by
  ext i; fin_cases i <;> rfl

lemma mdot_eq (a b : V 4) : mdot a b = -(a 0 * b 0) + sp a ⬝ᵥ sp b := by
  rw [mdot, dot_eq]; rfl

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {y : F}

private lemma cd_skew {a b : F → V 4} (ha : ContDiffAt ℝ ∞ a y)
    (hb : ContDiffAt ℝ ∞ b y) :
    ContDiffAt ℝ ∞ (fun i => skew (a i) (b i)) y := by
  simp only [skew, cross_eq]
  have A := contDiff_sp.comp_contDiffAt y ha
  have B := contDiff_sp.comp_contDiffAt y hb
  exact (((contDiffAt_pi.mp ha 0).smul B).sub ((contDiffAt_pi.mp hb 0).smul A)).prodMk
    (cd_cross B A)

private lemma cd_mdot {a b : F → V 4} (ha : ContDiffAt ℝ ∞ a y)
    (hb : ContDiffAt ℝ ∞ b y) :
    ContDiffAt ℝ ∞ (fun i => mdot (a i) (b i)) y := by
  simp only [mdot_eq]
  exact (((contDiffAt_pi.mp ha 0).mul (contDiffAt_pi.mp hb 0)).neg).add
    (cd_dot (contDiff_sp.comp_contDiffAt y ha) (contDiff_sp.comp_contDiffAt y hb))

private lemma cd_dual {a : F → LorAlg} (ha : ContDiffAt ℝ ∞ a y) :
    ContDiffAt ℝ ∞ (fun i => (a i).dual) y := by
  unfold LorAlg at a ha
  exact ha.snd.neg.prodMk ha.fst

private lemma cd_act {a : F → LorAlg} {b : F → V 4}
    (ha : ContDiffAt ℝ ∞ a y) (hb : ContDiffAt ℝ ∞ b y) :
    ContDiffAt ℝ ∞ (fun i => (a i).act (b i)) y := by
  simp only [LorAlg.act, dot_eq, cross_eq, join_eq]
  unfold LorAlg at a ha
  have B := contDiff_sp.comp_contDiffAt y hb
  exact (cd_dot ha.fst B).tx (((contDiffAt_pi.mp hb 0).smul ha.fst).add (cd_cross ha.snd B))

private lemma cd_two {a : F → Fin 4 → Fin 4 → LorAlg}
    (ha : ∀ j k, ContDiffAt ℝ ∞ (fun i => a i j k) y) :
    ContDiffAt ℝ ∞ (fun i => two (a i)) y := by
  unfold two
  apply ContDiffAt.prodMk
  · exact contDiffAt_pi.mpr fun j => ha 0 j.succ
  · apply contDiffAt_pi.mpr
    intro j
    fin_cases j
    · exact ha 2 3
    · exact ha 3 1
    · exact ha 1 2

end

/-! ## Regularity -/

lemma contDiffAt_I (hz : x z < 2) : ContDiffAt ℝ ∞ I z := by
  have X := contDiffAt_x (k := ∞) hz
  have n := contDiffAt_ang (k := ∞) hz
  have l : ContDiffAt ℝ ∞ L z := contDiffAt_const.tx n
  have m : ContDiffAt ℝ ∞ N z :=
    (contDiffAt_const (c := (2:ℝ)⁻¹)).smul (contDiffAt_const.tx n.neg)
  exact X.prodMk ((m.sub (((X.pow 2).div_const _).smul l)).prodMk (X.neg.div_const _))

lemma contDiffAt_f_joint {r : ℝ} (hp : ‖p‖ < 1/100) (hr : r ∈ band) :
    ContDiffAt ℝ ∞ (Function.uncurry f) (p,r) :=
  (contDiffAt_const.add contDiff_s_joint.contDiffAt).div (contDiffAt_b_joint hp _) (b_pos hp hr).ne'

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {y : F}

/-- Smooth families based inside the model parameter range. -/
structure Safe (p z : F → V 4) (y : F) : Prop extends Family p z y where
  hp : ‖p y‖ < 1/100
  band_mem : x (z y) ∈ band

private lemma via_deriv {p : F → V 4} {r : F → ℝ} {g : V 4 → ℝ → ℝ}
    (hp : ContDiffAt ℝ ∞ p y) (hr : ContDiffAt ℝ ∞ r y)
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) (p y, r y)) :
    ContDiffAt ℝ ∞ (fun i => deriv (g (p i)) (r i)) y := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun i => g (p i))) (y, r y) :=
    Family.via_joint (hp.comp _ contDiffAt_fst) contDiffAt_snd hg
  exact (h.fderiv hr (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))

namespace Safe

lemma joint (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    Safe Prod.fst Prod.snd (p,z) :=
  ⟨⟨contDiffAt_fst, contDiffAt_snd, band_lt hz⟩, hp, hz⟩

lemma fixed (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    Safe (fun _ => p) id z :=
  ⟨⟨contDiffAt_const, contDiffAt_id, band_lt hz⟩, hp, hz⟩

variable {p z : F → V 4} (H : Safe p z y)
include H

lemma cf : ContDiffAt ℝ ∞ (fun i => f (p i) (x (z i))) y :=
  Family.via_joint H.cp H.cx (contDiffAt_f_joint H.hp H.band_mem)

lemma cf' : ContDiffAt ℝ ∞ (fun i => deriv (f (p i)) (x (z i))) y :=
  via_deriv H.cp H.cx (contDiffAt_f_joint H.hp H.band_mem)

lemma cs' : ContDiffAt ℝ ∞ (fun i => deriv (s (p i)) (x (z i))) y :=
  via_deriv H.cp H.cx contDiff_s_joint.contDiffAt

lemma ck : ContDiffAt ℝ ∞ (fun i => k (p i) (z i)) y :=
  (contDiffAt_const.sub H.cs).div (contDiffAt_const.mul H.cq)
    (mul_ne_zero (by norm_num) (q_pos ..).ne')

lemma cd : ContDiffAt ℝ ∞ (fun i => d (p i) (z i)) y :=
  H.cD.div (contDiffAt_const.mul H.cq) (mul_ne_zero (by norm_num) (q_pos ..).ne')

lemma cN : ContDiffAt ℝ ∞ (fun i => N (z i)) y :=
  (contDiffAt_const (c := (2:ℝ)⁻¹)).smul (contDiffAt_const.tx H.cn.neg)

lemma cL : ContDiffAt ℝ ∞ (fun i => L (z i)) y :=
  contDiffAt_const.tx H.cn

lemma cα (u : V 4) : ContDiffAt ℝ ∞ (fun i => α (p i) (z i) u) y :=
  (H.cf.mul (H.cθ u)).add (H.cq.mul (H.cdx.clm_apply contDiffAt_const))

lemma cβ (u : V 4) : ContDiffAt ℝ ∞ (fun i => β (p i) (z i) u) y :=
  (H.ck.mul (H.cθ u)).sub (((H.cb H.hp).div_const _).mul (H.cdx.clm_apply contDiffAt_const))

lemma cγ (u : V 4) : ContDiffAt ℝ ∞ (fun i => γ (p i) (z i) u) y :=
  (H.cδ u).add (H.cc.smul (cd_cross H.cn (H.cδ u)))

lemma cE (u : V 4) : ContDiffAt ℝ ∞ (fun i => E (p i) (z i) u) y :=
  (((H.cα u).smul H.cN).add ((H.cβ u).smul H.cL)).add (contDiffAt_const.tx (H.cγ u))

lemma cpsiRe : ContDiffAt ℝ ∞ (fun i => psiRe (p i) (z i)) y :=
  (H.cmass.div (H.cq.pow 3) (pow_ne_zero _ (q_pos ..).ne')).mul
    (contDiffAt_const.sub (contDiffAt_const.mul (H.cc.pow 2)))

lemma cpsiIm : ContDiffAt ℝ ∞ (fun i => psiIm (p i) (z i)) y :=
  (H.cmass.div (H.cq.pow 3) (pow_ne_zero _ (q_pos ..).ne')).mul
    ((H.cc.pow 3).sub (contDiffAt_const.mul H.cc))

lemma cpsi {a : F → LorAlg} (ha : ContDiffAt ℝ ∞ a y) :
    ContDiffAt ℝ ∞ (fun i => psi (p i) (z i) (a i)) y := by
  have hq {b : F → V 3} (hb : ContDiffAt ℝ ∞ b y) :
      ContDiffAt ℝ ∞ (fun i => quad (z i) (b i)) y :=
    ((contDiffAt_const.mul (cd_dot H.cn hb)).smul H.cn).sub hb
  let M (i : F) : LorAlg := (quad (z i) (a i).1, quad (z i) (a i).2)
  have hm : ContDiffAt ℝ ∞ M y := by
    unfold LorAlg at a ha
    exact (hq ha.fst).prodMk (hq ha.snd)
  exact (H.cpsiRe.smul hm).add (H.cpsiIm.smul (cd_dual hm))

lemma ccurvature (u w : V 4) : ContDiffAt ℝ ∞ (fun i => curvature (p i) (z i) u w) y :=
  H.cpsi (cd_skew (H.cE u) (H.cE w))

lemma crForm : ContDiffAt ℝ ∞ (fun i => rForm (p i) (z i)) y :=
  cd_two (fun _ _ => H.ccurvature _ _)

lemma cUminus : ContDiffAt ℝ ∞ (fun i => Uminus (p i) (z i)) y :=
  (H.cq.inv (q_pos ..).ne').smul H.cv

lemma ctStar : ContDiffAt ℝ ∞ (fun i => tStar (p i) (z i)) y :=
  H.cμ.div H.cq (q_pos ..).ne'

lemma cUplus : ContDiffAt ℝ ∞ (fun i => Uplus (p i) (z i)) y :=
  (((contDiffAt_const.sub (H.cc.pow 2)).div H.cq (q_pos ..).ne').smul H.cUminus).add
    (((contDiffAt_const.mul H.cc).div H.cq (q_pos ..).ne').smul (cd_cross H.cn H.cUminus))

lemma ck' : ContDiffAt ℝ ∞ (fun i => k' (p i) (z i)) y :=
  (H.cs'.div (contDiffAt_const.mul H.cq)
      (mul_ne_zero (by norm_num) (q_pos ..).ne')).neg.sub
    (((contDiffAt_const.mul H.cc).mul H.ctStar).mul H.ck)

lemma cd' : ContDiffAt ℝ ∞ (fun i => d' (p i) (z i)) y :=
  (((H.cx.mul (contDiff_spinSq.comp_contDiffAt y H.cp)).sub H.cmass).div
      H.cq (q_pos ..).ne').sub (((contDiffAt_const.mul H.cc).mul H.ctStar).mul H.cd)

lemma ch (u : V 4) : ContDiffAt ℝ ∞ (fun i => h (p i) (z i) u) y :=
  ((H.ck'.neg.mul (H.cα u)).sub (H.cf'.mul (H.cβ u))).sub
    (H.cx.mul (cd_dot H.cUminus (H.cγ u)))

lemma cτ (u : V 4) : ContDiffAt ℝ ∞ (fun i => τ (p i) (z i) u) y :=
  ((((contDiffAt_const.mul H.cf).mul H.ctStar).mul (H.cβ u)).sub
    (H.cx.mul (cd_dot (cd_cross H.cn H.cUplus) (H.cγ u)))).sub
    (((H.cx.pow 2).mul H.ctStar).mul (H.cθ u))

lemma cX (u : V 4) : ContDiffAt ℝ ∞ (fun i => X (p i) (z i) u) y :=
  ((H.ck.mul H.ctStar).smul
    ((H.cc.smul (H.cγ u)).add (cd_cross H.cn (H.cγ u)))).sub
      ((H.cx.mul (H.cβ u)).smul H.cUminus)

lemma cY (u : V 4) : ContDiffAt ℝ ∞ (fun i => Y (p i) (z i) u) y :=
  ((H.cf.mul H.ctStar).smul
    ((H.cc.neg.smul (H.cγ u)).add (cd_cross H.cn (H.cγ u)))).add
      ((H.cx.mul (H.cα u)).smul H.cUplus)

lemma cB : ContDiffAt ℝ ∞ (fun i => B (p i) (z i)) y :=
  H.cd.add (H.cx.mul H.cd')

lemma cS : ContDiffAt ℝ ∞ (fun i => S (p i) (z i)) y :=
  (H.cd.mul (contDiffAt_const.sub (H.cc.pow 2))).div H.cq (q_pos ..).ne'

lemma cgammaLC (u : V 4) : ContDiffAt ℝ ∞ (fun i => gammaLC (p i) (z i) u) y := by
  unfold gammaLC
  apply ContDiffAt.add
  · exact (((H.ch u).smul (cd_skew H.cN H.cL)).add
      (cd_skew H.cL (contDiffAt_const.tx (H.cX u)))).add
      (cd_skew H.cN (contDiffAt_const.tx (H.cY u)))
  · exact contDiffAt_const.prodMk (((H.cτ u).smul H.cn).sub
      (cd_cross H.cn (H.cdn.clm_apply contDiffAt_const)))

lemma cschoutenLC (u : V 4) : ContDiffAt ℝ ∞ (fun i => schoutenLC (p i) (z i) u) y := by
  have h₁ := (H.cB.neg.mul (H.cα u)).sub (H.cf.mul (cd_dot H.cUminus (H.cγ u)))
  have h₂ := (H.cB.neg.mul (H.cβ u)).sub (H.ck.mul (cd_dot H.cUplus (H.cγ u)))
  have h₃ := ((H.cS.smul (H.cγ u)).add ((H.cf.mul (H.cβ u)).smul H.cUminus)).add
    ((H.ck.mul (H.cα u)).smul H.cUplus)
  exact ((h₁.smul H.cN).add (h₂.smul H.cL)).add (contDiffAt_const.tx h₃)

lemma cconnLC (u : V 4) : ContDiffAt ℝ ∞ (fun i => connLC (p i) (z i) u) y :=
  contDiffAt_const.prodMk ((H.cE u).prodMk ((H.cschoutenLC u).prodMk (H.cgammaLC u)))

lemma cILC : ContDiffAt ℝ ∞ (fun i => ILC (p i) (z i)) y :=
  H.cx.prodMk (((H.cf.smul H.cN).sub (H.ck.smul H.cL)).prodMk (H.cx.mul H.cd).neg)

lemma crawLC : ContDiffAt ℝ ∞ (fun i => rawLC (p i) (z i)) y :=
  H.cILC.prodMk ((contDiffAt_pi.mpr fun _ => H.cconnLC _).prodMk H.crForm)

lemma cshift : ContDiffAt ℝ ∞ (fun i => shift (p i) (z i)) y := by
  by_cases hx : x (z y) = 0
  · refine ((H.cx.mul (H.cd.sub (contDiffAt_const (c := 1/2)))).smul H.cL).congr_of_eventuallyEq ?_
    filter_upwards [H.cp.continuousAt.norm.eventually (gt_mem_nhds H.hp),
      H.cx.continuousAt.eventually (isOpen_band.mem_nhds H.band_mem),
      H.cx.continuousAt.eventually (ge_mem_nhds (show x (z y) < 1/5 by rw [hx]; norm_num))]
      with i h₁ h₂ h₃
    exact shift_far h₁ h₂ h₃
  · exact (((contDiffAt_const.sub H.cf).div H.cx hx).smul H.cN).add
      (((H.ck.sub ((H.cx.pow 2).div_const _)).div H.cx hx).smul H.cL)

lemma cshiftDer : ContDiffAt ℝ ∞ (fun i => fderiv ℝ (shift (p i)) (z i)) y := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun i => shift (p i))) (y,z y) := by
    have hs : Safe (fun j => p j.1) Prod.snd (y,z y) :=
      ⟨⟨H.cp.comp _ contDiffAt_fst, contDiffAt_snd, H.hz⟩, H.hp, H.band_mem⟩
    exact hs.cshift
  exact h.fderiv H.cz (by simp)

lemma clam (u : V 4) : ContDiffAt ℝ ∞ (fun i => lam (p i) (z i) u) y :=
  cd_mdot (H.cE u) H.cshift

lemma cgamma (u : V 4) : ContDiffAt ℝ ∞ (fun i => gamma (p i) (z i) u) y :=
  (H.cgammaLC u).add (cd_skew (H.cE u) H.cshift)

lemma cschouten (u : V 4) : ContDiffAt ℝ ∞ (fun i => schouten (p i) (z i) u) y :=
  ((((H.cschoutenLC u).sub (H.cshiftDer.clm_apply contDiffAt_const)).sub
    (cd_act (H.cgammaLC u) H.cshift)).add ((H.clam u).smul H.cshift)).sub
    (((cd_mdot H.cshift H.cshift).div_const _).smul (H.cE u))

lemma cconn (u : V 4) : ContDiffAt ℝ ∞ (fun i => conn (p i) (z i) u) y :=
  (H.clam u).prodMk ((H.cE u).prodMk ((H.cschouten u).prodMk (H.cgamma u)))

lemma craw : ContDiffAt ℝ ∞ (fun i => raw (p i) (z i)) y :=
  ((contDiffAt_I H.hz).comp y H.cz).prodMk
    ((contDiffAt_pi.mpr fun _ => H.cconn _).prodMk H.crForm)

end Safe
end

lemma contDiffAt_raw_joint (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    ContDiffAt ℝ ∞ (Function.uncurry raw) (p,z) := (Safe.joint hp hz).craw

lemma contDiffAt_raw (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    ContDiffAt ℝ ∞ (raw p) z := (Safe.fixed hp hz).craw

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
