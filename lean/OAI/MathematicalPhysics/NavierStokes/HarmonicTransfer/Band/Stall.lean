module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Duct
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ferries
import OAI.Analysis.AsymptoticField.Material
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Stability alternating between horizontal-motion and clear blocks

During charging the chart height of a film particle is constant unless
it is in a clear block. In particular a path touching an open stalled
region must stay on that level. The angular chart coordinate has zero
velocity; for a path on a stalled level, the variational equation
is triangular and stability is automatic using continuity. Thus for
polynomial stability it suffices to supply the clear-block estimate,
just in meridian variables and just until the quiet interval.
-/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Function
open scoped Topology

namespace Band

variable [Scale]

/-- Amplification bound on meridian paths in designated heights, in the
early part of the time interval. -/
def ClearBound (b : Band) (I C : Set 𝓡) (v : 𝓡 → 𝓡 × 𝓡 → 𝓡 × 𝓡) (K : ℝ) : Prop :=
  ∀ ⦃s t⦄, uIcc s t ⊆ I → s ≤ 0.85 → t ≤ 0.85 →
    ∀ ⦃x⦄, CTraj v x (uIcc s t) → (∀ r ∈ uIcc s t, (x r).2 ∈ b.dom ∩ C) →
    ∀ ⦃d⦄, CTraj (clin v x) d (uIcc s t) → ‖d t‖ ≤ K * ‖d s‖

/-- Criterion for stability. `u` the chart velocity in coordinates
(meridian, angle, height); `J` a density. -/
structure Stalls (b : Band) (I : Set 𝓡)
    (u : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (J : 𝓡 × AsymptoticVector3 → 𝓡)
    (C : Set 𝓡) (K : ℝ) : Prop where
  open_I : IsOpen I
  ord : I.OrdConnected
  duration : ∀ t ∈ I, ‖t‖ ≤ 1
  closed_C : IsClosed C
  one_le : 1 ≤ K
  reg : RegularOn (uncurry u) (I ×ˢ b.space)
  reg_J : RegularOn J (I ×ˢ b.space)
  angle : ∀ t ∈ I, ∀ p ∈ b.space, u t p 1 = 0
  stall : ∀ t ∈ I, ∀ p ∈ b.space, (p 2 ∉ C ∨ 0.85 ≤ t) → u t p 2 = 0
  continuity : ∀ t ∈ I, ∀ p ∈ b.space,
    dirDerivWithin univ (1, u t p) J (t, p) + cdiv univ (u t) p * J (t, p) = 0
  lower : ∀ t ∈ I, ∀ p ∈ b.space, K⁻¹ ≤ ‖J (t, p)‖
  upper : ∀ t ∈ I, ∀ p ∈ b.space, ‖J (t, p)‖ ≤ K
  gradient : ∀ t ∈ I, ∀ p ∈ b.space, ∀ i, ‖dirDerivWithin univ (asymptoticUnitVec i) (u t) p‖ ≤ K

namespace Stalls
variable {b : Band} {I : Set 𝓡} {u : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
  {p d : 𝓡 → AsymptoticVector3} {s t : 𝓡}
variable {J : 𝓡 × AsymptoticVector3 → 𝓡} {C : Set 𝓡} {K : ℝ}

variable (h : b.Stalls I u J C K)
  (sub : uIcc s t ⊆ I) (hp : CTraj u p (uIcc s t))
  (hm : MapsTo p (uIcc s t) b.space) (hd : CTraj (clin u p) d (uIcc s t))

include h sub hm
open scoped Matrix Matrix.Norms.Elementwise

private theorem regAt {r} (hr : r ∈ uIcc s t) : RegularAt (u r) (p r) :=
  Material.slice (h.reg.regAt ((h.open_I.prod b.open_space).mem_nhds ⟨sub hr, hm hr⟩))

private theorem angle_flat {r} (hr : r ∈ uIcc s t) (z) :
    dirDerivWithin univ z (u r) (p r) 1 = 0 := by
  rw [← (h.regAt sub hm hr).cdr.dirDerivWithin_apply,
    dirDerivWithin_congr_near
      (eventually_of_mem (b.open_space.mem_nhds (hm hr)) (h.angle _ (sub hr))),
    dirDerivWithin_const]

private theorem vertical {r} (hr : r ∈ uIcc s t)
    (hs : p r 2 ∉ C ∨ 0.85 ≤ r) (z) :
    dirDerivWithin univ z (u r) (p r) 2 = 0 := by
  rw [← (h.regAt sub hm hr).cdr.dirDerivWithin_apply]
  refine (dirDerivWithin_congr_near ?_ z).trans (dirDerivWithin_const (c := 0) ..)
  rcases hs with hs | hs
  · filter_upwards [b.open_space.eventually_mem (hm hr),
      (continuous_apply 2).continuousAt.eventually
        (h.closed_C.isOpen_compl.eventually_mem hs)] with x hx hxc
    exact h.stall r (sub hr) _ hx (.inl hxc)
  · filter_upwards [b.open_space.eventually_mem (hm hr)] with x hx
    exact h.stall r (sub hr) _ hx (.inr hs)

omit h sub hm in
private theorem stationary (hd : CTraj (clin u p) d (uIcc s t)) {i}
    (hz : ∀ r ∈ uIcc s t, ∀ z, dirDerivWithin univ z (u r) (p r) i = 0)
    {r} (hr : r ∈ uIcc s t) :
    d r i = d s i :=
  (hd.ni.apply i).eq_of_deriv_zero_of_mem (fun _ hx =>
    (hasDerivWithinAt_pi.mp (hd.deriv _ hx) i).congr_deriv
      (by rw [clin_eq_dirDerivWithin, hz _ hx])) hr

section

variable (hl : ∀ r ∈ uIcc s t, p r 2 ∉ C ∨ 0.85 ≤ r)
include hd hl

private theorem eigen {r} (hr : r ∈ uIcc s t) :
    dirDerivWithin univ (d r - d s) (u r) (p r) =
      cdiv univ (u r) (p r) • (d r - d s) := by
  have ha r (ht : r ∈ uIcc s t) := h.angle_flat sub hm ht
  have hv r hr := h.vertical sub hm hr (hl r hr)
  have az : (d r - d s) 1 = 0 := sub_eq_zero.mpr (stationary hd ha hr)
  have vz : (d r - d s) 2 = 0 := sub_eq_zero.mpr (stationary hd hv hr)
  ext i
  rw [Pi.smul_apply, smul_eq_mul]
  rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl | rfl | rfl
  · rw [cdiv, Fin.sum_univ_three, ha _ hr, hv _ hr, ← jacobianWithin_mulVec]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, az, vz, mul_zero, add_zero]
    rfl
  · rw [ha _ hr, az, mul_zero]
  · rw [hv _ hr, vz, mul_zero]

include hp

/-- The increment of d is purely horizontal (axial), hence an eigenvector
with eigenvalue div u. J is the integrating factor there. -/
private theorem lag {r} (hr : r ∈ uIcc s t) :
    HasDerivWithinAt (fun z => J (z, p z) • (d z - d s))
      (J (r, p r) • dirDerivWithin univ (d s) (u r) (p r)) (uIcc s t) r := by
  have mass : Ferry.Mass (I ×ˢ b.space) u J :=
    ⟨h.reg_J, fun q hq => by
      rw [neg_mul, mul_comm]
      exact eq_neg_of_add_eq_zero_left (h.continuity _ hq.1 _ hq.2)⟩
  have rate := mass.rate (h.open_I.prod b.open_space) hp hr ⟨sub hr, hm hr⟩
  refine (rate.smul ((hd.deriv _ hr).sub_const (d s))).congr_deriv ?_
  rw [clin_eq_dirDerivWithin, mul_smul, ← h.eigen sub hm hd hl hr]
  simp [dirDerivWithin, smul_sub]

private theorem lag_bound : ‖d t‖ ≤ K ^ 3 * ‖d s‖ := by
  apply um_pass _ (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h.one_le))
  have k : 0 < K := one_pos.trans_le h.one_le
  have ni := (h.reg_J.ni.comp (NearlyInternalOn.id.prod hp.ni) (fun _ hr => ⟨sub hr, hm hr⟩)).smul
    (hd.ni.sub (.const (d s)))
  have ht := sub right_mem_uIcc
  have ts := um_sub (h.duration _ ht) (h.duration _ (sub left_mem_uIcc))
  rw [pow_succ', mul_assoc, ← inv_mul_le_iff₀ k]
  refine (mul_le_mul_of_nonneg_right (h.lower _ ht _ (hm right_mem_uIcc)) (norm_nonneg _)).trans ?_
  have est := ni.norm_sub_le' (fun r hr => h.lag sub hp hm hd hl hr)
    (A := K ^ 2 * ‖d s‖) (by
      intro r hr
      rw [norm_smul, ← jacobianWithin_mulVec, sq, mul_assoc]
      refine mul_le_mul (h.upper r (sub hr) _ (hm hr)) (norm_mulVec_le_of_le ?_ le_rfl)
        (norm_nonneg _) k.le
      exact (Matrix.norm_le_iff k.le).mpr fun i j =>
        (norm_le_pi_norm (dirDerivWithin univ (asymptoticUnitVec j) (u r) (p r)) i).trans
          (h.gradient r (sub hr) _ (hm hr) j))
  simpa [norm_smul] using est.trans (mul_le_of_le_one_left (by positivity) ts)

end

private def mer : AsymptoticVector3 →L[𝓡] 𝓡 × 𝓡 :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 2)

variable {v : 𝓡 → 𝓡 × 𝓡 → 𝓡 × 𝓡} {K' : ℝ}
variable (hc : b.ClearBound I C v K') (hle : K' ≤ K)
  (agree : ∀ t ∈ I, t ≤ 0.85 → ∀ q ∈ b.space, q 2 ∈ C →
    ∀ᶠ x in 𝓝 q, v t (x 0, x 2) = (u t x 0, u t x 2))

include hc hle agree

include hp hd

private theorem early (hs : s ≤ 0.85) (ht : t ≤ 0.85) :
    ‖d t‖ ≤ K ^ 3 * ‖d s‖ := by
  by_cases stall : ∃ r ∈ uIcc s t, p r 2 ∉ C
  · obtain ⟨r, hr, hn⟩ := stall
    refine h.lag_bound sub hp hm hd (fun z hz => .inl ?_)
    rw [Asymptotic.CTraj.stuck hp ordConnected_uIcc hr hz h.closed_C.isOpen_compl hn
      (fun _ hx hxc => h.stall _ (sub hx) _ (hm hx) (.inl hxc))]
    exact hn
  push Not at stall
  obtain ⟨mp, md⟩ := Ferry.project hp hd mer mer (map_add mer)
    (fun y => ![y.1, 0, y.2]) (fun _ => rfl) (by ext i; fin_cases i <;> rfl) (by
      rw [differentiableAt_pi]; intro i; fin_cases i
      · exact differentiableAt_fst
      · exact differentiableAt_const _
      · exact differentiableAt_snd)
    (fun _ hr => (h.regAt sub hm hr).diff) (w := v) (fun _ hr =>
      agree _ (sub hr) (hr.2.trans (max_le hs ht)) _ (hm hr) (stall _ hr))
  have k0 : 0 ≤ K := zero_le_one.trans h.one_le
  have bound : max ‖d t 0‖ ‖d t 2‖ ≤ K ^ 3 * ‖d s‖ :=
    (hc sub hs ht mp (fun r hr => ⟨hm hr, stall r hr⟩) md).trans
      (mul_le_mul (hle.trans (le_self_pow₀ h.one_le (by decide)))
        (show max ‖d s 0‖ ‖d s 2‖ ≤ ‖d s‖ from max_le (norm_le_pi_norm ..) (norm_le_pi_norm ..))
        (norm_nonneg _) (by positivity))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · exact (max_le_iff.mp bound).1
  · change ‖d t 1‖ ≤ _
    rw [stationary hd (fun _ hr => h.angle_flat sub hm hr) right_mem_uIcc]
    exact (norm_le_pi_norm ..).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h.one_le))
  · exact (max_le_iff.mp bound).2

omit sub hp hm hd in
theorem ferries : b.Ferries I u (K ^ 6) := by
  have one : 1 ≤ K ^ 3 := one_le_pow₀ h.one_le
  rw [show 6 = 3 + 3 from rfl, pow_add]
  refine Ferries.fuse (a := 0.85) ?_ ?_ h.ord h.open_I h.reg one one
  · intro _ hs _ ht _ hp hm _ hd
    exact h.early (h.ord.uIcc_subset hs.1 ht.1) hp hm hd hc hle agree hs.2 ht.2
  · intro _ hs _ ht _ hp hm _ hd
    exact h.lag_bound (h.ord.uIcc_subset hs.1 ht.1) hp hm hd
      (fun _ hr => .inr ((le_min hs.2 ht.2).trans hr.1))

end Stalls
end Band
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
