module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrCartanDefs
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Rotations for the Kerr model

We use finite rotations and then differentiate; this lets us prove
equivariance directly through the formulas for the Kerr family.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rotations

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology ContDiff Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open SmoothBranching
open scoped SmoothBranching.PolyFamily SmoothBranching.VRing
open SmoothBranching.CEFE

/-- Spatial rotation. -/
structure Rotation where
  r : V 3 →L[ℝ] V 3
  dot_r (a b : V 3) : r a ⬝ᵥ r b = a ⬝ᵥ b
  cross_r (a b : V 3) : r a ⨯₃ r b = r (a ⨯₃ b)

def rot (s : V 3) : V 3 →L[ℝ] V 3 := (crossProduct s).toContinuousLinearMap

lemma rot_apply (s a : V 3) : rot s a = s ⨯₃ a := rfl

lemma deriv_bilin {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →ₗ[ℝ] F →ₗ[ℝ] G)
    {f : ℝ → E} {g : ℝ → F} {t f' g'} (df : HasDerivAt f f' t) (dg : HasDerivAt g g' t) :
    HasDerivAt (fun t => B (f t) (g t)) (B f' (g t) + B (f t) g') t :=
  let C := (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap
  (C.hasFDerivAt.comp_hasDerivAt t df).clm_apply dg

private lemma orbit_dot {s : V 3} {f g : ℝ → V 3}
    (df : ∀ t, HasDerivAt f (s ⨯₃ f t) t) (dg : ∀ t, HasDerivAt g (s ⨯₃ g t) t)
    (t : ℝ) : f t ⬝ᵥ g t = f 0 ⬝ᵥ g 0 := by
  have d (t) : HasDerivAt (fun t => f t ⬝ᵥ g t) 0 t := by
    have e : s ⨯₃ f t ⬝ᵥ g t + f t ⬝ᵥ s ⨯₃ g t = 0 := by
      rw [triple_product_permutation, triple_product_permutation, ← cross_anticomm,
        dotProduct_comm, dotProduct_neg, neg_add_cancel]
    rw [← e]
    exact deriv_bilin (dotProductBilin ℝ ℝ) (df t) (dg t)
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0

structure Orbit (s : V 3) (g : ℝ → Rotation) : Prop where
  start (a : V 3) : (g 0).r a = a
  deriv (a : V 3) : HasDerivAt (fun t => (g t).r a) (s ⨯₃ a) 0

lemma rotations (s : V 3) : ∃ g, Orbit s g := by
  let L (t : ℝ) := NormedSpace.exp (t • rot s)
  have d (a t) : HasDerivAt (fun t => L t a) (s ⨯₃ L t a) t :=
    ((ContinuousLinearMap.apply ℝ (V 3)) a).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (rot s) t)
  have e (a) : L 0 a = a := by simp [L]
  have dot (t a b) := (orbit_dot (d a) (d b) t).trans
    (congrArg₂ dotProduct (e a) (e b))
  have cross (t a b) : L t a ⨯₃ L t b = L t (a ⨯₃ b) := by
    let f (t) := L t a ⨯₃ L t b - L t (a ⨯₃ b)
    have df (t) : HasDerivAt f (s ⨯₃ f t) t := by
      unfold f
      rw [map_sub, leibniz_cross]
      exact (deriv_bilin crossProduct (d a t) (d b t)).sub (d _ t)
    have z : rad (f t) = 0 := by
      rw [rad, orbit_dot df df]
      simp [f, e]
    exact sub_eq_zero.mp (rad_eq_zero.mp z)
  exact ⟨fun t => ⟨L t, dot t, cross t⟩, ⟨e, fun a => by simpa only [e] using d a 0⟩⟩

def rot4 (s : V 3) : V 4 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp
    ((0 : V 4 →L[ℝ] ℝ).prod ((rot s).comp (spCLM 3)))

lemma rot4_apply (s : V 3) (v : V 4) : rot4 s v = tx 0 (s ⨯₃ sp v) := rfl

lemma cross_eq (u v : V 3) : cross u v = u ⨯₃ v := by vring

lemma dot_eq (u v : V 3) : dot u v = u ⬝ᵥ v := by
  rw [dotProduct, Fin.sum_univ_three]
  rfl

lemma act_eq (M : LorAlg) (v : V 4) :
    M.act v = tx (M.1 ⬝ᵥ sp v) (v 0 • M.1 + M.2 ⨯₃ sp v) := by
  rw [← dot_eq, ← cross_eq]; vring

lemma act_rotAlg (s : V 3) (v : V 4) :
    (Model.rotAlg s).act v = rot4 s v := by vring

def rotor (s : V 3) : PA →L[ℝ] PA :=
  (plin% (fun w : PA => ((Model.rotAlg s).act w.1, (Model.rotAlg s).br w.2) : PA → PA)).mk' _
    |>.toContinuousLinearMap

lemma rotor_apply (s : V 3) (w : PA) :
    rotor s w = ((Model.rotAlg s).act w.1, (Model.rotAlg s).br w.2) := rfl

namespace Rotation

variable (R : Rotation)

def r4 : V 4 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 0).prod (R.r.comp (spCLM 3)))

def rl : LorAlg →L[ℝ] LorAlg := R.r.prodMap R.r

def rp : PA →L[ℝ] PA := R.r4.prodMap R.rl

lemma r4_apply (v : V 4) : R.r4 v = tx (v 0) (R.r (sp v)) := rfl
lemma rl_apply (M : LorAlg) : R.rl M = (R.r M.1, R.r M.2) := rfl
lemma rp_apply (w : PA) : R.rp w = (R.r4 w.1, R.rl w.2) := rfl

lemma tx_r (t : ℝ) (y : V 3) : tx t (R.r y) = R.r4 (tx t y) := rfl
lemma sp_r (v : V 4) : sp (R.r4 v) = R.r (sp v) := rfl
lemma r_time (v : V 4) : R.r4 v 0 = v 0 := rfl

lemma rot4_r (s : V 3) (v : V 4) :
    rot4 (R.r s) (R.r4 v) = R.r4 (rot4 s v) := by
  rw [rot4_apply, sp_r, R.cross_r, tx_r, rot4_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma rotAlg_r (s : V 3) : Model.rotAlg (R.r s) = R.rl (Model.rotAlg s) := by
  simp only [Model.rotAlg, rl_apply, map_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma act_r (M : LorAlg) (v : V 4) : (R.rl M).act (R.r4 v) = R.r4 (M.act v) := by
  simp only [act_eq, rl_apply, sp_r, dot_r, cross_r, r_time,
    ← map_smul, ← map_add, tx_r]

set_option backward.isDefEq.respectTransparency.types false in
lemma br_r (M N : LorAlg) : (R.rl M).br (R.rl N) = R.rl (M.br N) := by
  simp only [LorAlg.br, rl_apply, cross_eq, cross_r, map_add, map_sub]

set_option backward.isDefEq.respectTransparency.types false in
lemma dual_r (M : LorAlg) : (R.rl M).dual = R.rl M.dual := by
  simp only [LorAlg.dual, rl_apply, map_neg]

set_option backward.isDefEq.respectTransparency.types false in
lemma skew_r (u v : V 4) : skew (R.r4 u) (R.r4 v) = R.rl (skew u v) := by
  have tail_eq (v : V 4) : tail v = sp v := rfl
  simp only [skew, tail_eq, cross_eq, sp_r, r_time, rl_apply, cross_r, map_sub, map_smul]

lemma rotor_r (s : V 3) (w : PA) : rotor (R.r s) (R.rp w) = R.rp (rotor s w) := by
  simp only [rotor_apply, rotAlg_r, rp_apply, act_r, br_r]

end Rotation

namespace Orbit
open SmoothBranching.Extensions
variable {s : V 3} {g : ℝ → Rotation}

lemma start4 (h : Orbit s g) (v : V 4) : (g 0).r4 v = v := by
  rw [Rotation.r4_apply, h.start, tx_sp]

lemma deriv4 (h : Orbit s g) (v : V 4) :
    HasDerivAt (fun t => (g t).r4 v) (rot4 s v) 0 :=
  (hasDerivAt_const 0 (v 0)).tx (h.deriv (sp v))

lemma startP (h : Orbit s g) (w : PA) : (g 0).rp w = w := by
  rw [Rotation.rp_apply, h.start4, Rotation.rl_apply, h.start, h.start]
  rfl

lemma derivP (h : Orbit s g) (w : PA) :
    HasDerivAt (fun t => (g t).rp w) (rotor s w) 0 := by
  have b : (Model.rotAlg s).br w.2 = (s ⨯₃ w.2.1, s ⨯₃ w.2.2) := by vring
  rw [rotor_apply, act_rotAlg, b]
  exact (h.deriv4 w.1).prodMk ((h.deriv w.2.1).prodMk (h.deriv w.2.2))

end Orbit

namespace Rotation

open Model

variable (R : Rotation) (p z u : V 4)

lemma rad_r (y : V 3) : rad (R.r y) = rad y := by rw [rad, R.dot_r, rad]

lemma x_r : x (R.r4 z) = x z := by rw [x, R.sp_r, R.rad_r, x]

lemma ang_r : ang (R.r4 z) = R.r (ang z) := by
  simp only [ang, sp_r, dir, rad_r, map_smul]

lemma dx_r (hz : x z < 2) : fderiv ℝ x (R.r4 z) (R.r4 u) = fderiv ℝ x z u := by
  rw [fderiv_x (by rwa [x_r]), ang_r, sp_r, dot_r, fderiv_x hz]

lemma dang_r (hz : x z < 2) :
    fderiv ℝ ang (R.r4 z) (R.r4 u) = R.r (fderiv ℝ ang z u) := by
  rw [fderiv_ang (by rwa [x_r]), x_r, ang_r, sp_r, dot_r, fderiv_ang hz,
    map_smul, map_sub, map_smul]

lemma μ_r : μ (R.r4 p) (R.r4 z) = μ p z := by simp only [μ, spin, sp_r, ang_r, dot_r]
lemma v_r : v (R.r4 p) (R.r4 z) = R.r (v p z) := by
  simp only [v, spin, sp_r, ang_r, cross_r]

lemma P_r : P (R.r4 p) = P p := by
  ext ρ
  simp only [P, D, A, mass, spinSq, spin, r_time, sp_r, dot_r]

lemma s_r : s (R.r4 p) = s p := by
  ext ρ
  simp only [s, P_r]

lemma b_r : b (R.r4 p) = b p := by
  ext ρ
  simp only [b, P_r]

lemma f_r : f (R.r4 p) = f p := by
  ext ρ
  simp only [f, s_r, b_r]

lemma c_r : c (R.r4 p) (R.r4 z) = c p z := by
  simp only [c, x_r, μ_r]

lemma q_r : q (R.r4 p) (R.r4 z) = q p z := by
  simp only [q, c_r]

lemma k_r : k (R.r4 p) (R.r4 z) = k p z := by
  simp only [k, s_r, x_r, q_r]

lemma L_r : L (R.r4 z) = R.r4 (L z) := by
  simp only [L, ang_r, tx_r]

lemma N_r : N (R.r4 z) = R.r4 (N z) := by
  simp only [N, ang_r, ← map_neg, tx_r, ← map_smul]

lemma J_r (w : V 3) : J (R.r4 z) (R.r w) = R.r (J z w) := by
  simp only [J, ang_r, cross_r]

lemma shift_r : shift (R.r4 p) (R.r4 z) = R.r4 (shift p z) := by
  simp only [shift, x_r, f_r, N_r, k_r, L_r, ← map_smul, ← map_add]

lemma Uminus_r : Uminus (R.r4 p) (R.r4 z) = R.r (Uminus p z) := by
  simp only [Uminus, q_r, v_r, ← map_smul]

lemma Uplus_r : Uplus (R.r4 p) (R.r4 z) = R.r (Uplus p z) := by
  simp only [Uplus, c_r, q_r, Uminus_r, J_r, ← map_smul, ← map_add]

lemma tStar_r : tStar (R.r4 p) (R.r4 z) = tStar p z := by
  simp only [tStar, μ_r, q_r]

lemma quad_r (w : V 3) : quad (R.r4 z) (R.r w) = R.r (quad z w) := by
  simp only [quad, ang_r, dot_r, map_sub, map_smul]

lemma θ_r (hz : x z < 2) : θ (R.r4 p) (R.r4 z) (R.r4 u) = θ p z u := by
  simp only [θ, r_time, v_r, R.dang_r z u hz, dot_r]

lemma δ_r (hz : x z < 2) : δ (R.r4 p) (R.r4 z) (R.r4 u) = R.r (δ p z u) := by
  simp only [δ, R.dang_r z u hz, x_r, q_r, R.θ_r p z u hz, v_r, map_sub, map_smul]

lemma γ_r (hz : x z < 2) : γ (R.r4 p) (R.r4 z) (R.r4 u) = R.r (γ p z u) := by
  simp only [γ, R.δ_r p z u hz, c_r, J_r, map_add, map_smul]

lemma α_r (hz : x z < 2) : α (R.r4 p) (R.r4 z) (R.r4 u) = α p z u := by
  simp only [α, f_r, x_r, R.θ_r p z u hz, q_r, R.dx_r z u hz]

lemma β_r (hz : x z < 2) : β (R.r4 p) (R.r4 z) (R.r4 u) = β p z u := by
  simp only [β, k_r, R.θ_r p z u hz, b_r, x_r, R.dx_r z u hz]

lemma E_r (hz : x z < 2) : E (R.r4 p) (R.r4 z) (R.r4 u) = R.r4 (E p z u) := by
  simp only [E, R.α_r p z u hz, N_r, R.β_r p z u hz, L_r, R.γ_r p z u hz,
    tx_r, ← map_smul, ← map_add]

lemma k'_r : k' (R.r4 p) (R.r4 z) = k' p z := by
  simp only [k', s_r, x_r, q_r, c_r, tStar_r, k_r]

lemma h_r (hz : x z < 2) : h (R.r4 p) (R.r4 z) (R.r4 u) = h p z u := by
  simp only [h, k'_r, R.α_r p z u hz, f_r, x_r, R.β_r p z u hz, Uminus_r, R.γ_r p z u hz, dot_r]

lemma τ_r (hz : x z < 2) : τ (R.r4 p) (R.r4 z) (R.r4 u) = τ p z u := by
  simp only [τ, f_r, x_r, tStar_r, R.β_r p z u hz, Uplus_r, J_r, R.γ_r p z u hz,
    dot_r, R.θ_r p z u hz]

lemma X_r (hz : x z < 2) : X (R.r4 p) (R.r4 z) (R.r4 u) = R.r (X p z u) := by
  simp only [X, k_r, tStar_r, c_r, R.γ_r p z u hz, J_r, x_r, R.β_r p z u hz,
    Uminus_r, map_smul, map_sub, map_add]

lemma Y_r (hz : x z < 2) : Y (R.r4 p) (R.r4 z) (R.r4 u) = R.r (Y p z u) := by
  simp only [Y, f_r, tStar_r, c_r, R.γ_r p z u hz, J_r, x_r, R.α_r p z u hz,
    Uplus_r, map_smul, map_add]

lemma gammaLC_r (hz : x z < 2) :
    gammaLC (R.r4 p) (R.r4 z) (R.r4 u) = R.rl (gammaLC p z u) := by
  simp only [gammaLC, R.h_r p z u hz, N_r, L_r, R.X_r p z u hz, R.Y_r p z u hz,
    tx_r, skew_r, R.τ_r p z u hz, ang_r, R.dang_r z u hz, J_r, ← map_smul,
    ← map_sub, rotAlg_r, ← map_add]

lemma gamma_r (hz : x z < 2) :
    gamma (R.r4 p) (R.r4 z) (R.r4 u) = R.rl (gamma p z u) := by
  simp only [gamma, R.gammaLC_r p z u hz, R.E_r p z u hz, shift_r, skew_r, map_add]

lemma pconn_r (hz : x z < 2) :
    pproj (I (R.r4 z)) (conn (R.r4 p) (R.r4 z) (R.r4 u)) =
      R.rp (pproj (I z) (conn p z u)) := by
  simp only [pproj, I_Ω, x_r, conn_e, R.E_r p z u hz, conn_γ, R.gamma_r p z u hz,
    I_n, N_r, L_r, ← map_smul, ← map_sub, skew_r, rp_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma psi_r (M : LorAlg) :
    psi (R.r4 p) (R.r4 z) (R.rl M) = R.rl (psi p z M) := by
  have h : (quad (R.r4 z) (R.rl M).1, quad (R.r4 z) (R.rl M).2) =
      R.rl (quad z M.1, quad z M.2) := by simp only [rl_apply, quad_r]
  simp only [psi, psiRe, psiIm, mass, r_time, q_r, c_r, h, dual_r, map_add, map_smul]

end Rotation

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rotations
