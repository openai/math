module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# A regular expression for the inward speed divided by the defining function

Writing `P` for Schouten and `H` for the Hessian of a defining function
`x`, both computed using the conformal metric `g`, physical vacuum implies
`speed/x • g = 2 • (x • P + H)` where `speed = g⁻¹(dx,dx)`. The right
side only uses the second derivative of the metric multiplied by `x`,
important near null infinity (where we may only know C¹ control plus
weighted second derivative control). Thus the speed quotient in the
interior is a smooth function on the space of jets, *including* boundary
jets and only using weighted second metric derivatives. On jets of C²
metrics at the boundary, this function vanishes if the Hessian does.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SpeedJet

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter _root_.Set Topology SmoothBranching.Coord
open scoped _root_.ContDiff Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

@[expose] public section

abbrev M := Mat 4 4
abbrev D (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := V 4 →L[ℝ] E
abbrev Data := ((M × D M) × D (D M)) × (ℝ × D ℝ) × D (D ℝ)

/-- Weighted jet of the conformal metric, and jet of the defining function. -/
def jet (g : V 4 → M) (x : V 4 → ℝ) (z : V 4) : Data :=
  (((g z, fderiv ℝ g z), x z • fderiv ℝ (fderiv ℝ g) z),
    (x z, fderiv ℝ x z), fderiv ℝ (fderiv ℝ x) z)

end

private abbrev Ix := Fin 4
private def e (i : Ix) : V 4 := Pi.single i 1
private def Γ (p : M × D M) : T3 4 := christAlg (p.1, fun i => p.2 (e i))
private def dΓ (p : Data) (i : Ix) : T3 4 :=
  fderiv ℝ Γ p.1.1 (p.2.1.1 • p.1.1.2 (e i), p.1.2 (e i))
private def Ric (p : Data) : M :=
  let c := Γ p.1.1
  Matrix.of fun j l => ∑ i, (dΓ p i i l j - dΓ p l i i j +
    p.2.1.1 * ∑ a, (c i i a * c a l j - c i l a * c a i j))
private def Sch (p : Data) : M :=
  let s := ∑ i, ∑ j, p.1.1.1⁻¹ i j * Ric p i j
  (1 / 2 : ℝ) • (Ric p - (s / 6) • p.1.1.1)
private def Hess (p : Data) : M :=
  Matrix.of fun i j =>
    p.2.2 (e i) (e j) - ∑ a, Γ p.1.1 a i j * p.2.1.2 (e a)

/-- Regular formula for the speed divided by the defining function. -/
public def speed (p : Data) : ℝ :=
  (p.1.1.1⁻¹ * ((2:ℝ) • (Sch p + Hess p))) 0 0

private lemma cd_Γ {p : M × D M} (hd : p.1.det ≠ 0) : ContDiffAt ℝ ∞ Γ p :=
  (contDiffAt_christAlg (p := (p.1, fun i => p.2 (e i))) hd).comp p
    (contDiffAt_id.fst.prodMk
      (contDiffAt_pi.mpr fun _ => contDiffAt_id.snd.clm_apply contDiffAt_const))

public lemma cd_speed {p : Data} (hd : p.1.1.1.det ≠ 0) :
    ContDiffAt ℝ ∞ speed p := by
  have h : ContDiffAt ℝ ∞ id p := contDiffAt_id
  have hi := h.fst.fst.fst.matrix_inv hd
  have hc := (cd_Γ hd).comp p h.fst.fst
  have he (i) : ContDiffAt ℝ ∞ (fun q => dΓ q i) p :=
    (((cd_Γ hd).fderiv_right (by simp)).comp p h.fst.fst).clm_apply
      ((h.snd.fst.fst.smul (h.fst.fst.snd.clm_apply contDiffAt_const)).prodMk
        (h.fst.snd.clm_apply contDiffAt_const))
  simp only [contDiffAt_pi] at hc he
  have hr : ContDiffAt ℝ ∞ Ric p :=
    contDiffAt_matrix.mpr fun j l =>
      .sum (s := Finset.univ) fun i _ => ((he i i l j).sub (he l i i j)).add
        (h.snd.fst.fst.mul (.sum (s := Finset.univ) fun a _ =>
          ((hc i i a).mul (hc a l j)).sub ((hc i l a).mul (hc a i j))))
  have hs : ContDiffAt ℝ ∞ Sch p :=
    (contDiffAt_const (c := (1 / 2 : ℝ))).smul (hr.sub
      ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (hi.matrix_elem i j).mul (hr.matrix_elem i j)).div_const 6 |>.smul h.fst.fst.fst))
  have hh : ContDiffAt ℝ ∞ Hess p :=
    contDiffAt_matrix.mpr fun i j =>
      ((h.snd.snd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
        (.sum fun a _ => (hc a i j).mul (h.snd.fst.snd.clm_apply contDiffAt_const))
  exact (hi.matrix_mul ((contDiffAt_const (c := (2:ℝ))).smul (hs.add hh))).matrix_elem _ _

variable {g h : V 4 → M} {x : V 4 → ℝ} {z : V 4}

private lemma dΓ_jet (hg : IsMetricAt 2 g z) (x : V 4 → ℝ) (i) :
    dΓ (jet g x z) i = x z • pd i (christ g) z := by
  let G u := (g u, fderiv ℝ g u)
  have hd := (hg.contDiffAt.differentiableAt (by decide)).hasFDerivAt.prodMk
    (((hg.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt)
  have hc := (((cd_Γ (p := G z) hg.det_ne).differentiableAt (by simp)).hasFDerivAt.comp z hd).fderiv
  change _ = x z • fderiv ℝ (Γ ∘ G) z _
  rw [hc, ContinuousLinearMap.comp_apply, ← map_smul]
  rfl

private lemma Ric_jet (hg : IsMetricAt 2 g z) (x : V 4 → ℝ) :
    Ric (jet g x z) = x z • ricci g z := by
  ext j l
  simp only [Ric, Matrix.of_apply, dΓ_jet hg, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply, ricci, riemannUp, mul_sub, mul_add, Finset.mul_sum]
  rfl

private lemma Sch_jet (hg : IsMetricAt 2 g z) (x : V 4 → ℝ) :
    Sch (jet g x z) = x z • schouten g z := by
  have h : ∑ i, ∑ j, (jet g x z).1.1.1⁻¹ i j * Ric (jet g x z) i j = x z * scalar g z := by
    rw [Ric_jet hg]
    simp only [scalar, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [Sch, h]
  rw [Ric_jet hg, schouten, mul_div_assoc]
  rw [smul_comm (x z), smul_sub (x z), smul_smul]
  rfl

private lemma Hess_jet (g : V 4 → M) (hx : ContDiffAt ℝ 2 x z) :
    Hess (jet g x z) = hessian g x z := by
  ext
  rw [hessian, Matrix.of_apply, pd_pd_eq hx]
  rfl

public lemma speed_jet_zero
    (hg : IsMetricAt 2 g z) (hx : ContDiffAt ℝ 2 x z)
    (hne : x z = 0) (hh : hessian g x z = 0) :
    speed (jet g x z) = 0 := by
  rw [speed, Sch_jet hg, Hess_jet g hx, hne, hh]
  simp

public lemma speed_jet [ConformalAPI]
    (hg : IsMetricAt 2 g z) (hh : IsMetricAt 2 h z)
    (hx : ContDiffAt ℝ 2 x z) (hne : x z ≠ 0)
    (he : ∀ᶠ y in 𝓝 z, g y = x y ^ 2 • h y)
    (hv : ricci h z = 0) :
    speed (jet g x z) = fderiv ℝ x z (gradUp g x z) / x z := by
  have hc := hg.conformal_schouten hh hx hne he
  have h0 : schouten h z = 0 := by simp [schouten, scalar, hv]
  let b := fderiv ℝ x z (gradUp g x z)
  have hb : ∑ i, pd i x z * gradUp g x z i = b :=
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (fderiv_apply_eq_sum_pd ..).symm
  rw [h0, hb] at hc
  have eq : (2:ℝ) • (x z • schouten g z + hessian g x z) = (b / x z) • g z := by
    apply smul_right_injective _ hne
    beta_reduce
    rw [smul_smul (x z) (b / x z), mul_div_cancel₀ _ hne,
      ← sub_sub_self ((2 * x z) • hessian g x z) (b • g z), ← hc]
    module
  rw [speed, Sch_jet hg, Hess_jet g hx, eq, Matrix.mul_smul]
  change ((b / x z) • ((g z)⁻¹ * g z)) 0 0 = b / x z
  rw [Matrix.nonsing_inv_mul _ hg.isUnit_det]
  simp

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SpeedJet
