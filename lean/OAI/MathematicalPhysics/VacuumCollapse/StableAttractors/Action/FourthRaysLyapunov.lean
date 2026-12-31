module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysAction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEnergy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

/-!
# Lyapunov inequalities in the two auxiliary blocks

Integrated form of the pointwise test `Action.Decay`, along any
curve whose velocity is null normalized in the cylinder time. Shared
by ray flags and central packet transport.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action

set_option autoImplicit false

open scoped Accelerate

open scoped ER.PolyRel.Tactic ER.Tensor

open Set ER ER.Raw
open scoped Matrix

-- Matrix entry estimate.

private lemma entry_bound {N : Ten ℝ} (hp : Mat.PosDef (unpack N))
    (v : X 4) (i : Fin 4) (r : ℝ) :
    2*r*v i ≤ quad N v + r^2 * invTen N s(i, i) := by
  have pos : 0 ≤ quad N (v - r • mv (invTen N) (Pi.single i 1)) := hp.nonneg _
  rw [← sub_nonneg]
  convert pos using 1
  ein_tensor [quad, bil, mv, Pi.single_apply] with [invTen_isInv hp.det]

/-- Estimate entries of a propagator by a quadratic-form bound. -/
lemma drop_entry {N M : Ten ℝ} (hp : Mat.PosDef (unpack N))
    (P : Matrix (Fin 4) (Fin 4) ℝ) (i l : Fin 4) {r : ℝ} (hr : 0 < r)
    (hb : ∀ w, quad N (P *ᵥ w) ≤ r^2 * quad M w) :
    2 * |P i l| ≤ r * (M s(l, l) + invTen N s(i, i)) := by
  let e : X 4 := Pi.single l (1 : ℝ)
  have q : quad M e = M s(l, l) := by
    ein_tensor [e, quad, bil, Pi.single_apply]
  have a := entry_bound hp (P *ᵥ e) i r
  have b := entry_bound hp (P *ᵥ e) i (-r)
  rw [show (P *ᵥ e) i = P i l by simp [e]] at a b
  apply le_of_mul_le_mul_left _ hr
  have c := hb e
  rw [q] at c
  rcases abs_cases (P i l) with h | h <;> rw [h.1] <;> linarith only [a, b, c]

namespace Lyapunov

/-- Constraint or gauge block. -/
inductive Side
| c
| x

def Side.norm : Side → Norms →L[ℝ] Ten ℝ
| .c => .snd ℝ _ _
| .x => .fst ℝ _ _

def Side.drift (j : Side) (f : Frozen) (g : TenF) (x ξ : X 4) : X 4 → X 4 :=
  match j with
  | .c => cDrift (g x) (invTen (g x)) (f.a x) (f.C g x) ξ
  | .x => xDrift (invTen (g x)) (f.a x) (f.C g x) ξ

variable (j : Side) {f : Frozen} {g : TenF} {n : NormsF} {σ : ℝ}

lemma leRate {p : X 4} (hd : Decay f g n p σ) :
    LeRate (invTen (g p)) (j.norm (n p)) (fun i => j.norm (grad4 n p i)) (j.drift f g p) σ := by
  cases j
  · exact hd.crate
  · exact hd.xrate

variable {x W : ℝ → X 4} {s t : ℝ}

/-- Infinitesimal form on an arbitrary domain. -/
lemma instantaneous {S : Set ℝ} {ξ : X 4}
    (hx : let u := invTen (g (x t)); let k := mv u ξ
          quad u ξ = 0 ∧ k 0 ≠ 0 ∧ HasDerivWithinAt x ((k 0)⁻¹ • k) S t)
    (hn : DifferentiableAt ℝ n (x t)) (hd : Decay f g n (x t) σ)
    (hw : HasDerivWithinAt W ((mv (invTen (g (x t))) ξ 0)⁻¹ •
      j.drift f g (x t) ξ (W t)) S t) :
    let a r := quad (j.norm (n (x r))) (W r)
    ∃ d, HasDerivWithinAt a d S t ∧ d ≤ 2 * σ * a t := by
  have dw := energy_deriv j.norm hx.2.2 hn hw
  rw [← div_eq_inv_mul] at dw
  exact ⟨_, dw, leRate j hd ξ hx.1 hx.2.1 _⟩

/-- Integrated decay in a single block; no geometric optics assumptions beyond
the pointwise frequency and velocity conditions. -/
lemma drop {ξ : ℝ → X 4} (hst : s ≤ t)
    (hx : ∀ r ∈ uIcc s t,
      let u := invTen (g (x r))
      let k := mv u (ξ r)
      quad u (ξ r) = 0 ∧ k 0 ≠ 0 ∧ HasDerivWithinAt x ((k 0)⁻¹ • k) (uIcc s t) r)
    (hn : ∀ r ∈ uIcc s t, DifferentiableAt ℝ n (x r))
    (hd : ∀ r ∈ uIcc s t, Decay f g n (x r) σ)
    (hw : ∀ r ∈ uIcc s t, HasDerivWithinAt W
      ((mv (invTen (g (x r))) (ξ r) 0)⁻¹ • j.drift f g (x r) (ξ r) (W r)) (uIcc s t) r) :
    quad (j.norm (n (x t))) (W t) ≤
      Real.exp (σ*(t-s)) ^ 2 * quad (j.norm (n (x s))) (W s) := by
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← mul_assoc]
  apply energy_integrate (e := fun r => quad (j.norm (n (x r))) (W r)) hst
  rw [← uIcc_of_le hst]
  exact fun r hr => instantaneous j (hx r hr) (hn r hr) (hd r hr) (hw r hr)

end Lyapunov

/-- The one-sided strict damping condition implies the weak
rate estimate for frequencies of either orientation. -/
private theorem rate_of_strict {u N : Ten ℝ} {dN : Four (Ten ℝ)} {D : X 4 → X 4 → X 4}
    (h : StrictOne u N dN D) (hl : ∀ v, IsLinearMap ℝ (fun ξ => D ξ v)) :
    LeRate u N dN D (-100) := by
  intro ξ hξ ht v
  let r := (mv u ξ 0)⁻¹
  have null : quad u (r • ξ) = 0 := by ein_tensor [quad, bil] with [hξ]
  have time : mv u (r • ξ) 0 = 1 :=
    (show mv u (r • ξ) 0 = r * mv u ξ 0 by ein_tensor [mv]).trans (inv_mul_cancel₀ ht)
  have d := h.le null (by rw [time]; norm_num) v
  rw [time, mul_one, (hl v).map_smul] at d
  rw [div_eq_inv_mul]
  change r * _ ≤ _
  rw [show (2 : ℝ) * (-100) = -200 by norm_num]
  apply le_of_eq_of_le _ d
  ein_tensor [quad, bil, gDrift, mv]

/-- Fixed-rate decay furnished by a strict pointwise damping test. -/
theorem decay_of_strict {s : Frozen} {g : TenF} {n : NormsF} {x : X 4}
    (h : s.Damped g n x) : Decay s g n x (-100) :=
  ⟨⟨h.posX, h.posC⟩,
    rate_of_strict h.dampX (fun _ => by polylinear),
    rate_of_strict h.dampC (fun _ => by polylinear)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action
