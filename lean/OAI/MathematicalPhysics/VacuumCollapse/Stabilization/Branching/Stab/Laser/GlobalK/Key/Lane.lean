module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polarization
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.PortControlPayload
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key

/-!
# Lane transport and propagation

* `Core.rhs_eq`: forcing for port readings as WKB phase increments.
* `LaneAPI`: Lorenz, TT pairing, intensity, circularity along lanes.

Here on a lane we mean the *fundamental* ray with that label and direction,
not an echo.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Filter Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ SmoothBranching.Stab.Laser.Ray Branching.Stab.Port SmoothBranching.Stab.Port
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Core

variable {K : Key} (G : K.Core) {i : Fin K.count} {s : Half} {l : Label} {x : V 4} {τ : ℝ}

open EAlg.Reduced

private theorem dual_dot (w : V 4) (v : Ten ℝ) :
    dualTen (Matrix.vecMulVec w w) ⬝ᵥ v = bil (mat v) w w := by
  rw [dualTen_dot]
  simp only [bil, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (mul_assoc (w i) (w j) (v (ix i j))).trans (congrArg _ (mul_comm ..))

theorem symb_eq_bil (a : Mat 4 4) (w) : symb a w = bil a w w := by
  simp only [symb, boxJet, bil, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_left_comm (a i j) (w i) (w j)

include G

theorem null_lane (hx : x ∈ K.zone) (hl : x ∈ K.fleet.lanes) :
    quadChar (body (K.base x)) (K.fleet.k x) = 0 := by
  have h := (G.geometry.wav hl).null
  rw [G.metric hx, decode, bil, mat_inv_real_smul, Matrix.smul_mulVec, dotProduct_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (Real.exp_ne_zero _))

theorem rhs_eq (hp : K.fleet.Pass i s l τ) (hx : K.fleet.place i l τ ∈ K.zone)
    (w : MeanFn) :
    Sky.rhs K.fleet.g (Sky.variation K.base w) (K.fleet.fly i l τ) =
      (K.tc (K.fleet.place i l τ))⁻¹ * K.h K.fleet.phase w (K.fleet.place i l τ) := by
  let x := K.fleet.place i l τ
  let u := K.base x
  let r := Real.exp (2 * size u)
  let v := invG u *ᵥ K.fleet.k x
  have hv : (K.fleet.fly i l τ).nullVec K.fleet.g = (-r⁻¹) • v := by
    have hk : K.fleet.k x = _ := G.geometry.k_fly hp.on
    change (-((K.fleet.g x)⁻¹ *ᵥ (K.fleet.fly i l (x 0)).cov K.fleet.g)) = _
    rw [← hk, G.metric hx, decode, mat_inv_real_smul, Matrix.smul_mulVec, neg_smul]
    rfl
  have hu := G.base_good hx
  have ht : K.tc x = -2 * ((den u)⁻¹ * v 0) := by
    have ha : (K.lc x).a = psym u := rfl
    rw [tc, LC.tc, LC.vec_eq _ (psym_sym u), ha, psym, Matrix.smul_mulVec]
    rfl
  rw [Sky.rhs, Sky.src, hv, Sky.variation_apply, dotProduct_smul, smul_dotProduct, dual_dot,
    bil_smul_left, bil_smul_right, ht, h, symb_eq_bil, ← Fleet.k,
    fderiv_psym_null hu (G.null_lane hx hp.on.lanes)]
  suffices ∀ (r d t q : ℝ), r ≠ 0 → d ≠ 0 →
      -(r * ((2 * (-r⁻¹ * t))⁻¹ * (-r⁻¹ * (-r⁻¹ * q)))) =
        (-2 * (d⁻¹ * t))⁻¹ * (-d⁻¹ * q) from
    this r (den u) (v 0) (bil (mat (lift u *ᵥ w x)) v v)
      (Real.exp_ne_zero _) hu.den_pos.ne'
  intro r d t q hr hd
  simp only [mul_inv_rev, inv_neg, inv_inv]
  field_simp

end Core

/-- An amplitude on a time interval of a fundamental lane. -/
def Amplitude (K : Key) (i : Fin K.count) (l : Label) (I : Set ℝ) (A : ℝ → Ten ℂ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt A (cmul (K.rate (K.fleet.place i l t)) (A t)) I t

class LaneAPI : Prop where
  /-- Lorenz and TT propagation for two lane amplitudes. -/
  propagate {K : Key} {i : Fin K.count} {s : Half} {l : Label}
      (g : K.Core) {I : Set ℝ} (hI : IsPreconnected I)
      (hp : ∀ t ∈ I, K.fleet.Pass i s l t ∧ K.fleet.place i l t ∈ K.zone)
      {A B : ℝ → Ten ℂ} (ha : K.Amplitude i l I A) (hb : K.Amplitude i l I B)
      {t u : ℝ} (ht : t ∈ I) (hu : u ∈ I) :
    let x := K.fleet.place i l t
    let y := K.fleet.place i l u
    let r := K.fleet.flux i y / K.fleet.flux i x
    lorOK (K.base x) (K.fleet.k x) (A t) → lorOK (K.base x) (K.fleet.k x) (B t) →
      lorOK (K.base y) (K.fleet.k y) (A u) ∧
      lorOK (K.base y) (K.fleet.k y) (B u) ∧
      pairTT (K.base y) (A u) (B u) = r • pairTT (K.base x) (A t) (B t) ∧
      intensity (K.base y) (A u) (B u) = r * intensity (K.base x) (A t) (B t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
