module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.InverseSquareRoots
public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
public import OAI.Analysis.AsymptoticField.MovingDomain
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential
import OAI.Analysis.AsymptoticField.Ultrametric


open OAI.Analysis.AsymptoticField AnalyticDisc
open SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.MovingDomain

open Set Analysis.AsymptoticField
open scoped FastCol

section
variable [Scale]

namespace Glow

variable {a b : 𝓡} {H : Hue a b}
variable {m : 𝓡 × 𝓡 → 𝓡}

theorem compose_mask {z : 𝓡 × 𝓡 → 𝓡} (hm : Glow H m) (hz : Glow H z)
    {g : 𝓡 → 𝓡} {A} (hg : BDisc g A)
    {r : ℝ} (hr : r < 1) (bd : ∀ p ∈ hueBox a b, m p ≠ 0 → ‖z p‖ ≤ r) :
    Glow H (fun p => m p * g (z p)) := by
  obtain ⟨B, hB⟩ := hm.bounded
  have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_left 0 r)
    (max_lt zero_lt_one hr)).mul_const A).const_mul (max B 0)
  rw [zero_mul, mul_zero] at t
  refine approx fun ε hε => ?_
  obtain ⟨n, hn⟩ := (t.eventually (gt_mem_nhds hε)).exists
  refine ⟨_, hm.mul (sum (s := Finset.range n)
    (fun i _ => (hz.pow i).mul (const (dcoeff g i)))), fun p hp => ?_⟩
  rw [← mul_sub, norm_mul]
  rcases eq_or_ne (m p) 0 with h | h
  · simpa [h] using hε.le
  refine le_trans (mul_le_mul ((hB p hp).trans (le_max_left ..)) ?_
    (norm_nonneg _) (le_max_right ..)) hn.le
  have k := bd _ hp h
  exact (hg.remainder_le n (k.trans_lt hr)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (k.trans (le_max_right ..)) _) hg.nonneg)

end Glow

variable {n : ℕ}

theorem dot_relative {x y : AsymptoticVector n} {r} (hr : r ≤ 1) (h : ‖y - x‖ ≤ r * ‖x‖) :
    ‖y ⬝ᵥ y - x ⬝ᵥ x‖ ≤ r * ‖x ⬝ᵥ x‖ := by
  have le := um_pass (h.trans (mul_le_of_le_one_left (norm_nonneg _) hr)) le_rfl
  have id : y ⬝ᵥ y - x ⬝ᵥ x = (y - x) ⬝ᵥ (y + x) := by
    rw [dotProduct_add, sub_dotProduct, sub_dotProduct, dotProduct_comm x y]
    abel
  rw [id, norm_dotProduct_self, sq, ← mul_assoc]
  exact (norm_dotProduct_le ..).trans (mul_le_mul h
    (um_add le le_rfl) (norm_nonneg _) ((norm_nonneg _).trans h))

namespace Glow
open LaunchDepth

variable {a b : 𝓡} {H : Hue a b}
variable {m : 𝓡 × 𝓡 → 𝓡} {x y : 𝓡 × 𝓡 → AsymptoticVector n}

private theorem power_disc (k : ℕ) : BDisc (fun z => (csqrt (1 + z))⁻¹ ^ k) 1 := by
  induction k with
  | zero => simpa only [pow_zero, norm_one] using BDisc.const (K := 𝓡) (1 : 𝓡)
  | succ k ih => simpa only [pow_succ, mul_one] using ih.mul invcsqrt_near_disc

private theorem inverse_power_mask (hm : Glow H m) (hy : Glow H y)
    (hi : Glow H (fun p => (x p ⬝ᵥ x p)⁻¹))
    {k : ℕ} (hk : k ≠ 0) (hi' : Glow H (fun p => (clen (x p))⁻¹ ^ k))
    (small : ∃ r : ℝ, r < 1 ∧ ∀ p ∈ hueBox a b, m p ≠ 0 → ‖y p - x p‖ ≤ r * ‖x p‖) :
    Glow H (fun p => m p * (clen (y p))⁻¹ ^ k) := by
  obtain ⟨r, hr, h⟩ := small
  let z p := y p ⬝ᵥ y p / (x p ⬝ᵥ x p) - 1
  have g : Glow H z := by
    simp only [z, div_eq_mul_inv]
    exact ((hy.dot hy).mul hi).sub (const _)
  have bd (p) (hp : p ∈ hueBox a b) (ne : m p * (clen (x p))⁻¹ ^ k ≠ 0) :
      ‖z p‖ ≤ r := by
    obtain ⟨mn, xn⟩ := mul_ne_zero_iff.mp ne
    have xn' : x p ⬝ᵥ x p ≠ 0 := (asymptoticVector_dot_self_pos fun e => xn (by simp [e, hk])).ne'
    rw [show z p = _ from div_sub_one xn', norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr xn')).mpr (dot_relative hr.le (h _ hp mn))
  refine ((hm.mul hi').compose_mask g (power_disc k) hr bd).congr fun p hp => ?_
  rcases eq_or_ne (m p) 0 with e | e
  · simp [e]
  unfold clen
  rw [invcsqrt_change (asymptoticVector_dot_self_nonneg (y p))
    (asymptoticVector_dot_self_nonneg (x p)), mul_pow, ← mul_assoc]
  intro t
  simpa [t] using dot_relative hr.le (h _ hp e)

theorem length_mask (hm : Glow H m) (hy : Glow H y)
    (hi : Glow H (fun p => (clen (x p))⁻¹))
    (small : ∃ r : ℝ, r < 1 ∧ ∀ p ∈ hueBox a b, m p ≠ 0 → ‖y p - x p‖ ≤ r * ‖x p‖) :
    Glow H (fun p => m p * (clen (y p))⁻¹) := by
  simpa only [pow_one] using hm.inverse_power_mask hy
    (by simpa only [inv_pow, sq_clen] using hi.pow 2) one_ne_zero (hi.pow 1) small

theorem dot_mask (hm : Glow H m) (hy : Glow H y)
    (hi : Glow H (fun p => (x p ⬝ᵥ x p)⁻¹))
    (small : ∃ r : ℝ, r < 1 ∧ ∀ p ∈ hueBox a b, m p ≠ 0 → ‖y p - x p‖ ≤ r * ‖x p‖) :
    Glow H (fun p => m p * (y p ⬝ᵥ y p)⁻¹) := by
  simpa only [inv_pow, sq_clen] using hm.inverse_power_mask hy hi two_ne_zero
    (by simpa only [inv_pow, sq_clen] using hi) small

theorem length_perturb (hy : Glow H y)
    (hi : Glow H (fun p => (clen (x p))⁻¹))
    {r : ℝ} (hr : r < 1) (small : ∀ p ∈ hueBox a b, ‖y p - x p‖ ≤ r * ‖x p‖) :
    Glow H (fun p => (clen (y p))⁻¹) := by
  simpa only [one_mul] using (const 1).length_mask hy hi ⟨r, hr, fun _ hp _ => small _ hp⟩

end Glow

theorem norm_cons (s : 𝓡) (x : AsymptoticVector n) :
    ‖Matrix.vecCons s x‖ = max ‖s‖ ‖x‖ := norm_ccons ..

theorem dot_cons (s : 𝓡) (x : AsymptoticVector n) :
    Matrix.vecCons s x ⬝ᵥ Matrix.vecCons s x = x ⬝ᵥ x + s ^ 2 := by
  rw [Matrix.dotProduct_cons]
  simp [sq, add_comm]

theorem clen_cons (s : 𝓡) (x : AsymptoticVector n) :
    clen (Matrix.vecCons s x) = csqrt (x ⬝ᵥ x + s ^ 2) := by rw [clen, dot_cons]

theorem clen_cons_zero (x : AsymptoticVector n) :
    clen (Matrix.vecCons 0 x) = clen x := by simp [clen]

namespace Awake

variable {X : Type} [AddCommGroup X] [Module 𝓡 X] {s : Sky X}

theorem perturb {F G} (hf : Awake s F) (hs : s.Stable) (hg : Lit s G)
    (small : ∃ ρ : ℝ, ρ < 1 ∧ ∀ t ∈ s.color.period, ∀ x ∈ s.dom, ∀ y ∈ s.dom,
      ‖(G (t, x) - G (t, y)) - (F (t, x) - F (t, y))‖ ≤ ρ * ‖F (t, x) - F (t, y)‖) :
    Awake s G := by
  obtain ⟨ρ, hρ, h⟩ := small
  obtain ⟨r, hr, dist⟩ := hf.dist
  refine ⟨hg, r, hr, fun δ ne lt x hx y hy d hd => ?_⟩
  have hi := dist δ ne lt x hx y hy d hd
  simp only [← clen_cons] at hi ⊢
  refine ((Glow.const _).vecCons ((hg hx hd).sub (hg hy hd))).length_perturb hi
    (max_lt zero_lt_one hρ) fun p hp => ?_
  rw [Matrix.cons_sub_cons, norm_cons, norm_cons, sub_self, norm_zero,
    max_eq_right (norm_nonneg _)]
  exact (h _ hp.1 _ (hs.maps hx hd hp).2 _ (hs.maps hy hd hp).2).trans
    (mul_le_mul (le_max_right ..) (le_max_right ..) (norm_nonneg _) (le_max_left ..))

end Awake

end

/-! ## Kernel and metric -/

open scoped Matrix Matrix.Norms.Elementwise

/-- Conditions for kernel pullbacks. -/
structure Awake.Port [Scale] (s : Sky AsymptoticVector3)
    (S K : Set (𝓡 × AsymptoticVector3)) (Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3) :
    Prop where
  awake : Awake s Y
  stable : s.Stable
  support : ∃ U, MovingDomain.Inlage U S K ∧ s.color.period ⊆ U
  travel : MovingDomain.Travel S Y
  domain : ∀ t ∈ s.color.period, MovingDomain.fibre S t = s.dom

class AwakeAPI : Prop where
  inv_len_frame [Scale] {s : Sky AsymptoticVector3} {L Y} (h : Awake s Y) (hs : s.Fit L)
      (hf : MovingDomain.HasLineExtensionBound L Y)
        (det : ∀ p ∈ s.box, (MovingDomain.frame Y p).det = 1) (n : AsymptoticVector3) :
    Lit s (fun p => (clen (MovingDomain.frame Y p *ᵥ n))⁻¹)
  inv_len_cofactor [Scale] {s : Sky AsymptoticVector3} {L Y} (h : Awake s Y) (hs : s.Fit L)
      (hf : MovingDomain.HasLineExtensionBound L Y)
        (det : ∀ p ∈ s.box, (MovingDomain.frame Y p).det = 1) (n : AsymptoticVector3) :
    Lit s (fun p => (clen ((MovingDomain.frame Y p).adjugateᵀ *ᵥ n))⁻¹)

  pullLeray [Scale] {s : Sky AsymptoticVector3} {S K Y} (h : Awake.Port s S K Y)
      {f : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
        (reg : RegularOn f S) (sup : MovingDomain.Inside S K f)
      (lit : Lit s f) :
    Lit s (fun p => NearlyInternal.cLeray
      (MovingDomain.freeze (MovingDomain.denPush2 S Y f) p.1) (Y p))

namespace Awake

export AwakeAPI (inv_len_frame inv_len_cofactor)

namespace Port
export AwakeAPI (pullLeray)
end Port
end Awake

end PressureFeedback.MovingDomain

end

end OAI.MathematicalPhysics.NavierStokes
