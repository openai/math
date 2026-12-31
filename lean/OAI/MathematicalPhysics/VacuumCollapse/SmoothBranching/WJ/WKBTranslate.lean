module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.QForm

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Translation mode and singular potential

Identities used for the spectral parametrices with one fast phase (Hm and V.L3, V.M3).

For a wave of amplitude `p • v` at phase `p⁻¹ • φ`, consider the translation mode
`dTheta v`. We have:

* the potential (`c` coefficient) of the linearization has only one term with an explicit
  inverse wavelength. It has rank at most one, given by the angle derivative of that mode
  times a covector `acoustic`;
* on the mode we can read the residual of the linearization straight from the angle
  derivative of `QForm.del` and the slow eikonal error (`dTheta_del_eval`).

Both apply at any angle, i.e. allowing a constant phase shift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "Z" => X × ℝ

variable {I P : Type*} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "U" => (I → ℝ)

namespace Form

/-! ## Rank one -/

open Classical

/-- Acoustic variation covector: differentiate the principal coefficient, pair with
two copies of the phase differential. -/
@[expose] public def acoustic (F : Form P I) (z : P × U) (ξ : X) : U :=
  fun i => symb (fderiv ℝ F.a z (0, Pi.single i 1)) ξ

public theorem smoothAt.acoustic {F : Form P I} {z : P × U} (h : F.smoothAt z)
    (ξ : X) : ContDiffAt ℝ ∞ (fun w => F.acoustic w.1 w.2) (z, ξ) := by
  have ha := (h.1.fderiv_right (m := ∞) (by decide)).fun_comp (z, ξ) contDiffAt_fst
  exact contDiffAt_pi.mpr fun _ => cd_symb (ha.clm_apply contDiffAt_const) contDiffAt_snd

public theorem lin_beatFull_c (F : Form P I) (p : ℝ) (y : P) (g : Jet2 U) (ξ : Cov)
    (v : Fast U) :
    (F.lin (y, beatFull p g ξ v)).c =
      (F.lin (y, beat p g ξ v)).c + p⁻¹ • Matrix.vecMulVec v.2.2
        (F.acoustic (y, g.1.1 + p • v.1.1.1) ξ.1) := by
  rw [← beat_val _ _ ξ]
  ext i j
  simp only [lin, linC, LC.c, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, beatFull,
    ← boxJetL_apply]
  rw [map_add, map_smul, boxJetL_apply _ (topHess _ _), boxJet_topHess, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, add_sub_right_comm]
  rw [smul_eq_mul, smul_eq_mul, mul_comm _ (v.2.2 i)]
  rfl

end Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Commute
open SmoothBranching.Extensions

variable {v : Z → E} {z : Z}

private theorem jt1 (h : ContDiffAt ℝ 1 v z) :
    HasDerivAt (fun t => v (z.1, t)) (dTheta v z) z.2 :=
  dTheta_slice (h.differentiableAt (by decide))

private theorem jt2 (h : ContDiffAt ℝ 2 v z) (i : Fin 4) :
    HasDerivAt (fun t => pd i (fun x => v (x, t)) z.1)
      (pd i (fun x => dTheta v (x, z.2)) z.1) z.2 := by
  have e (t : ℝ) (ht : ContDiffAt ℝ 2 v (z.1, t)) :
      pd i (fun x => v (x, t)) z.1 = dSpace i v (z.1, t) :=
    (dSpace_slice (ht.differentiableAt (by decide)) i).symm
  rw [← dSpace_slice ((cd_dTheta h (m := 1) (by decide)).differentiableAt (by decide)),
    ← dTheta_dSpace h]
  apply (jt1 (cd_dSpace h i (by decide))).congr_of_eventuallyEq
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (h.eventually (by decide))] with t ht
  exact e t ht

private theorem jt3 (h : ContDiffAt ℝ 3 v z) (i j : Fin 4) :
    HasDerivAt (fun t => pd i (pd j (fun x => v (x, t))) z.1)
      (pd i (pd j (fun x => dTheta v (x, z.2))) z.1) z.2 := by
  have c : pd j (fun x => dTheta v (x, z.2)) =ᶠ[𝓝 z.1]
      (fun x => dTheta (dSpace j v) (x, z.2)) := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (h.eventually (by decide))] with x hx
    simp only [id_eq] at hx
    rw [dTheta_dSpace (hx.of_le (by decide)), dSpace_slice
      ((cd_dTheta hx (m := 1) (by decide)).differentiableAt (by decide))]
  rw [c.pd_eq]
  apply (jt2 (cd_dSpace h j (by decide)) i).congr_of_eventuallyEq
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (h.eventually (by decide))] with t ht
  apply Filter.EventuallyEq.pd_eq
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (ht.eventually (by decide))] with x hx
  exact (dSpace_slice (hx.differentiableAt (by decide)) j).symm

public theorem dTheta_j2_slice (h : ContDiffAt ℝ 3 v z) :
    HasDerivAt (fun t => j2 (fun x => v (x, t)) z.1)
      (j2 (fun x => dTheta v (x, z.2)) z.1) z.2 :=
  ((jt1 (h.of_le (by decide))).prodMk
    (hasDerivAt_pi.mpr (jt2 (h.of_le (by decide))))).prodMk
      (hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mpr (jt3 h _))

end Commute

/-! ## Arbitrary angle -/

/-- Shift the phase so the angle is θ at x. -/
@[expose] public def turnTo (φ : X → ℝ) (p : ℝ) (x : X) (θ : ℝ) : X → Z :=
  fun y => (y, θ + p⁻¹ * (φ y - φ x))

variable {φ : X → ℝ} {p : ℝ} {x : X} {θ : ℝ}

public theorem turnTo_angle (φ : X → ℝ) (p : ℝ) (x : X) :
    turnTo φ p x (angle φ p x).2 = angle φ p := by
  funext y
  simp only [turnTo, angle, mul_sub, add_sub_cancel]

public theorem jet_modulated_turn {g : X → E} {v : Z → E}
    (hp : p ≠ 0) (hg : ContDiffAt ℝ 2 g x) (hφ : ContDiffAt ℝ 2 φ x)
    (hv : ContDiffAt ℝ 2 v (x, θ)) :
    j2 (g + p • (v ∘ turnTo φ p x θ)) x =
      beatFull p (j2 g x) (jCov φ x) (jFast v (x, θ)) := by
  let ψ y := φ y + (p * θ - φ x)
  have d (i : Fin 4) : pd i ψ = pd i φ :=
    funext fun _ => pd_add_const _
  have jc : jCov ψ x = jCov φ x := by
    apply Prod.ext
    · exact funext fun i => congrFun (d i) x
    · exact funext fun i => funext fun j => congrArg (fun f => pd i f x) (d j)
  have e : turnTo φ p x θ = angle ψ p := by
    funext y
    refine Prod.ext rfl ?_
    simp only [turnTo, angle, ψ, mul_add, mul_sub, inv_mul_cancel_left₀ hp]
    abel
  have e' : angle ψ p x = (x, θ) := e ▸ by simp [turnTo]

  rw [e, ← jc, ← e']
  exact jet_modulated hp hg (hφ.add contDiffAt_const) (e' ▸ hv)

private theorem smul_j2 (f : X → E) (x : X) (r : ℝ) :
    r • j2 f x = j2 (r • f) x := by
  refine Prod.ext (Prod.ext rfl (funext fun _ => (pd_const_smul _).symm)) ?_
  funext i j
  have e : pd j (r • f) = r • pd j f := funext fun _ => pd_const_smul _
  change r • pd i (pd j f) x = pd i (pd j (r • f)) x
  rw [e, pd_const_smul]

/-- Angle-shift derivative of the full modulated two-jet. -/
public theorem beatFull_deriv {g : X → E} {v : Z → E}
    (hp : p ≠ 0) (hg : ContDiffAt ℝ 3 g x) (hφ : ContDiffAt ℝ 3 φ x)
    (hv : ContDiffAt ℝ 3 v (x, θ)) :
    HasDerivAt (fun t => beatFull p (j2 g x) (jCov φ x) (jFast v (x, t)))
      (p • j2 (dTheta v ∘ turnTo φ p x θ) x) θ := by
  let q (z : Z) := turnTo φ p x z.2 z.1
  let u (z : Z) := g z.1 + p • v (q z)
  have hq : ContDiffAt ℝ 3 q (x, θ) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add (contDiffAt_const.mul
      ((hφ.fun_comp _ contDiffAt_fst).sub contDiffAt_const)))
  have hvq : ContDiffAt ℝ 3 v (q (x, θ)) := by simpa [q, turnTo]
  have hu : ContDiffAt ℝ 3 u (x, θ) :=
    (hg.fun_comp _ contDiffAt_fst).add (contDiffAt_const.smul (hvq.fun_comp _ hq))
  have eu : (fun y => dTheta u (y, θ)) =ᶠ[𝓝 x] p • (dTheta v ∘ turnTo φ p x θ) := by
    have ha := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      ((hu.eventually (by decide)).and
        (hq.continuousAt.tendsto.eventually (hvq.eventually (by decide))))
    filter_upwards [ha] with y hy
    apply (dTheta_slice (hy.1.differentiableAt (by decide))).unique
    let r := p⁻¹ * (φ y - φ x)

    have d : HasDerivAt (fun t => v (q (y,t))) (dTheta v (q (y,θ))) θ :=
      (hy.2.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_const θ y).prodMk ((hasDerivAt_id' θ).add_const r))
    exact (d.const_smul p).const_add (g y)
  rw [smul_j2, ← j2_congr eu]
  apply (dTheta_j2_slice hu).congr_of_eventuallyEq
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (hv.eventually (by decide))] with t ht
  exact (jet_modulated_turn hp (hg.of_le (by decide)) (hφ.of_le (by decide))
    (ht.of_le (by decide))).symm

/-! ## Angle derivative of deletion -/

namespace QForm

variable (F : QForm P I) (s : ℝ)
variable {g : V 4 → I → ℝ} {v : V 4 × ℝ → I → ℝ}

public theorem del_hasDerivAt {y : P} (hp : p ≠ 0)
    (hg : ContDiffAt ℝ 3 g x) (hφ : ContDiffAt ℝ 3 φ x)
    (hv : ContDiffAt ℝ 3 v (x, θ))
    (h : (F.form s).smoothAt (y, g x + p • v (x, θ))) :
    HasDerivAt (fun t => F.del s p y (j2 g x) (jCov φ x) (jFast v (x, t)))
      (p • ((F.form s).lin (y, beatFull p (j2 g x) (jCov φ x) (jFast v (x, θ)))).resid
          (j2 (dTheta v ∘ turnTo φ p x θ) x) +
        (p⁻¹ * symb (F.a (y, g x)) (grad φ x)) • dTheta (dTheta (dTheta v)) (x, θ)) θ := by
  simp only [del_restore _ _ _ _ _ _ _ hp]
  let z (t : ℝ) := (y, beatFull p (j2 g x) (jCov φ x) (jFast v (x, t)))
  have hs : (F.form s).smoothAt ((z θ).1, (z θ).2.1.1) := by
    simp only [z, beatFull, beat_val]
    exact h
  have j := (hasDerivAt_const θ y).prodMk (beatFull_deriv hp hg hφ hv)
  refine HasDerivAt.add ?_ ?_
  · rw [← LC.resid_smul, hs.lin_resid]
    exact (hs.resid.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt θ j
  · exact (jt1 (cd_dTheta (cd_dTheta hv (m := 2) (by decide)) (by decide))).const_smul
      (p⁻¹ * symb (F.a (y, g x)) (grad φ x))

public theorem dTheta_del {Y : V 4 → P} (hp : p ≠ 0)
    (hg : ContDiffAt ℝ 3 g x) (hφ : ContDiffAt ℝ 3 φ x)
    (hv : ContDiffAt ℝ 3 v (x, θ))
    (h : (F.form s).smoothAt (Y x, g x + p • v (x, θ)))
    (hd : DifferentiableAt ℝ (fun z : Z =>
        F.del s p (Y z.1) (j2 g z.1) (jCov φ z.1) (jFast v z)) (x, θ)) :
    dTheta (fun z : Z =>
        F.del s p (Y z.1) (j2 g z.1) (jCov φ z.1) (jFast v z)) (x, θ) =
      p • ((F.form s).lin (Y x, beatFull p (j2 g x) (jCov φ x) (jFast v (x, θ)))).resid
          (j2 (dTheta v ∘ turnTo φ p x θ) x) +
        (p⁻¹ * symb (F.a (Y x, g x)) (grad φ x)) • dTheta (dTheta (dTheta v)) (x, θ) :=
  (dTheta_slice hd).unique (F.del_hasDerivAt s (y := Y x) hp hg hφ hv h)

public theorem dTheta_del_eval {Y : V 4 → P} (hp : p ≠ 0)
    (hg : ContDiffAt ℝ 3 g x) (hφ : ContDiffAt ℝ 3 φ x)
    (hv : ContDiffAt ℝ 3 v (angle φ p x))
    (h : (F.form s).smoothAt (Y x, g x + p • v (angle φ p x)))
    (hd : DifferentiableAt ℝ (fun z : Z =>
        F.del s p (Y z.1) (j2 g z.1) (jCov φ z.1) (jFast v z)) (angle φ p x)) :
    dTheta (fun z : Z =>
        F.del s p (Y z.1) (j2 g z.1) (jCov φ z.1) (jFast v z)) (angle φ p x) =
      p • ((F.form s).lin (Y x, j2 (g + p • v ∘ angle φ p) x)).resid
          (j2 (dTheta v ∘ angle φ p) x) +
        (p⁻¹ * symb (F.a (Y x, g x)) (grad φ x)) • dTheta (dTheta (dTheta v)) (angle φ p x) := by
  rw [jet_modulated hp (hg.of_le (by decide)) (hφ.of_le (by decide))
    (hv.of_le (by decide))]
  have hh := F.dTheta_del s (Y := Y) (θ := (angle φ p x).2) hp hg hφ hv h hd
  rw [turnTo_angle] at hh
  exact hh

end QForm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ
