module
public import OAI.NumberTheory.BSD.C10.Match.Relay
public import OAI.NumberTheory.BSD.C10.Match.Concentration
public import OAI.NumberTheory.BSD.C10.Loss.Spectrum
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Capped spectrum

Cap endpoint hypotheses bound the support of interval spectrum.
A tighter saturation with error controls a particular call,
which suffices for the second moment estimate.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10
open Filter HeckeWeil.AR Penalty
open scoped Topology Matrix Matrix.Norms.Frobenius

namespace CapEnds

/-- Approximate saturation leads to a call bound. -/
theorem excess {L : Type*} [Lattice L] [BoundedOrder L]
    {r : L → ℝ} {W : ℝ → Penalty L → ℝ} {a b} {c s v z}
    (e : CapEnds r W a b c s) (h : PressureOK r W) (hab : a ≤ b)
    (hsat : ∀ t, 0 < t → ∀ u, v ≤ u →
      capCost r W a t u ≤ capCost r W a t v + z) :
    pairLimit W a b (-v) 0 ≤ z := by
  apply le_of_tendsto (e.tendsto_pairApprox h hab (by simp) _)
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop v] with R hR hv
  have h₁ := hsat (-v + R) (by cash) (v + R) (by cash)
  rw [capCost, capCost, show -v+R+(v+R) = R+R by cash, show -v+R+v = R by cash] at h₁
  rw [pairApprox, h.pairPen_shift, h.pairPen_shift, h.merge _ hR hR, add_zero, add_zero, h.comm]
  cash only [h₁, h.cons_le (-v+R) hR b (one R a)]

variable {ι : Type} [Fintype ι] {L : Type*} [RankLat L]
    {D : QDegree ι L} {W : QCol ι → ℝ → Penalty L → ℝ} {x : QCol ι} {a b : L} {c s : ℝ}
    (e : CapEnds len (W x) a b c s) (q : BoxBase D W)

include e q

theorem d_lo (ha : D.reg a) : (D.d a).eval x = -c := by
  rw [← QDegree.d_probe, ← neg_eq_iff_eq_neg]
  exact tendsto_nhds_unique (q.tendsto_capCost_diag ha x) e.lo

theorem d_hi (hb : D.reg b) : (D.d b).eval x = 0 := by
  rw [← QDegree.d_probe, ← neg_eq_zero]
  exact tendsto_nhds_unique (q.tendsto_capCost_diag hb x) e.hi

variable (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
include ha hab hb

theorem mean : (spectrum W x a b).mean = c := by
  rw [q.mean_spectrum ha hab hb, QHerm.eval_sub, e.d_lo q ha, e.d_hi q hb,
    zero_sub, neg_neg]

variable (h : PressureOK len (W x))
include h

theorem upper : (spectrum W x a b).Upper s := by
  rw [← Law.call_eq_zero, q.call_spectrum ha hab hb]
  exact e.pairLimit_lower h hab (by simp) (by simp)

theorem lower : (spectrum W x a b).Lower 0 := by
  rw [← Law.put_eq_zero, Law.put_eq, q.call_spectrum ha hab hb,
    e.mean q ha hab hb, neg_zero, WOn, e.pairLimit_upper h hab (by simp) le_rfl]
  simp

theorem concentrated {δ d y : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hd : len b - len a = d) (hc : c = d * y)
    (hsat : ∀ t, 0 < t → ∀ u, y+δ ≤ u →
      capCost len (W x) a t u ≤ capCost len (W x) a t (y+δ) + δ*d) :
    (spectrum W x a b).Concentrated d y (2 * s * δ) := by
  apply Law.Concentrated.of_call hs hδ (e.lower q ha hab hb h) (e.upper q ha hab hb h)
  · rw [q.mass_spectrum ha hab hb, hd]
  · rw [e.mean q ha hab hb, hc]
  rw [q.call_spectrum ha hab hb]
  exact e.excess h hab hsat

end CapEnds

namespace BoxBase

variable {L : Type*} [RankLat L]

theorem concentrated_pair {D : QDegree Bool L} {W : QCol Bool → ℝ → Penalty L → ℝ}
    {a b : L} (q : BoxBase D W) (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    {d : ℝ} (hd : len b - len a = d) {G : QHerm Bool} {u ε : ℝ} (hu : 0 ≤ u) (hε : 2*u ≤ ε)
    (unit : ∀ x : QCol Bool, ‖x‖ = 1 →
      (spectrum W x a b).Concentrated d (G.eval x) u)
    (x : QCol Bool) :
    (spectrum W x a b).Concentrated d (G.eval x) (ε * ∑ i, ‖x i ()‖^4) := by
  by_cases hx : x = 0
  · have hd0 : 0 ≤ d := hd ▸ sub_nonneg.mpr (len_mono hab)
    rw [hx, q.spectrum_zero ha hab hb, hd]
    simpa using Law.Concentrated.one.amp hd0
  have hn := norm_pos_iff.mpr hx
  have h₁ := (unit (‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])).scale (‖x‖^2)
  rw [← q.scale_spectrum ha hab hb _ hn, ← QHerm.eval_smul_vec,
    smul_inv_smul₀ hn.ne'] at h₁
  apply h₁.mono
  have h₂ : (‖x‖^2)^2 ≤ 2 * (∑ i, ‖x i ()‖^4) := by
    rw [Matrix.frobenius_norm_sq]
    simp only [Fintype.sum_bool, Fintype.sum_unique]
    cash only [sq_nonneg (‖x true ()‖^2 - ‖x false ()‖^2)]
  cash only [mul_le_mul_of_nonneg_right h₂ hu,
    mul_le_mul_of_nonneg_right hε (show 0 ≤ ∑ i, ‖x i ()‖^4 from
      Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)]

end BoxBase
end OAI.NumberTheory.BSD.C10
