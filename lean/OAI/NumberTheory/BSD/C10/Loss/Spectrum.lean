module
public import OAI.NumberTheory.BSD.C10.Loss.WOn
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.RankCircuits.Cash

public section
noncomputable section
namespace OAI.NumberTheory.BSD
open HeckeWeil.AR Filter
open scoped Topology Matrix Matrix.Norms.Frobenius

theorem Law.eq_one_amp {m : Law} (hc : m.call 0 = 0) (hm : m.mean = 0) :
    m = (1 : Law).amp m.mass := by
  apply Law.ext_call
  intro s
  rw [call_amp _ m.mass_nonneg, call_one]
  rcases le_total 0 s with hs|hs
  · rw [(call_eq_zero.mp hc).call hs, max_eq_right (neg_nonpos.mpr hs), mul_zero]
  · have hp : m.put 0 = 0 := by rw [put_eq, hc, hm, zero_mul, sub_zero, add_zero]
    have hz := (put_eq_zero.mp hp).put hs
    rw [put_eq, hm] at hz
    rw [max_eq_left (neg_nonneg.mpr hs)]
    cash only [hz]

namespace C10.BoxBase

variable {ι : Type} [Fintype ι] {L : Type*} [RankLat L]
    {D : QDegree ι L} {W : QCol ι → ℝ → Penalty L → ℝ}
    (q : BoxBase D W) {a b : L}
    (ha : D.reg a)
include q ha

theorem tendsto_capCost_diag (x : QCol ι) :
    Tendsto (fun t => capCost len (W x) a t t) atTop (𝓝 (-(D.probe x).d a)) := by
  obtain ⟨_,_,_,h,k⟩ := q.horizontal x
  obtain ⟨hr,he⟩ := k.agree a ha
  rw [← he]
  refine (h.tendsto_capCost_diag hr (k.closed.regularUSC _ hr)).congr fun t => ?_
  rw [capCost, capCost, k.len_eq, ← k.pressure _ _ (by simpa), Penalty.one_push]

variable (hab : a ≤ b) (hb : D.reg b) (x : QCol ι)
include hab hb

theorem mass_spectrum :
    (spectrum W x a b).mass = len b - len a := by
  obtain ⟨_,_,_,_,k⟩ := q.horizontal x
  rw [← k.lawBetween ha hab hb,
    k.closed.mass_lawBetween (k.agree a ha).1 (k.embed.mono hab) (k.agree b hb).1,
    k.len_eq, k.len_eq]

theorem mean_spectrum :
    (spectrum W x a b).mean = (D.d b - D.d a).eval x := by
  obtain ⟨_,_,_,_,k⟩ := q.horizontal x
  rw [← k.lawBetween ha hab hb,
    k.closed.mean_lawBetween (k.agree a ha).1 (k.embed.mono hab) (k.agree b hb).1,
    (k.agree a ha).2, (k.agree b hb).2, QHerm.eval_sub,
    QDegree.d_probe, QDegree.d_probe]

theorem call_spectrum (s : ℝ) :
    (spectrum W x a b).call s = WOn W x a b (-s) 0 := by
  obtain ⟨_,_,_,_,k⟩ := q.horizontal x
  rw [← k.lawBetween ha hab hb,
    k.closed.call_lawBetween (k.agree a ha).1 (k.embed.mono hab) (k.agree b hb).1,
    k.callBetween ha hab hb]

theorem scale_spectrum {r : ℝ} (hr : 0 < r) :
    spectrum W (r • x) a b = (spectrum W x a b).scale (r^2) := by
  apply Law.ext_call
  intro s
  rw [Law.call_scale _ (pow_pos hr 2), q.call_spectrum ha hab hb, q.call_spectrum ha hab hb,
      ← q.scale_WOn ha hab hb _ _ _ (by simp) r hr,
      mul_neg, mul_div_cancel₀ _ (pow_pos hr 2).ne', Penalty.zero_scale]

theorem spectrum_zero :
    spectrum W 0 a b = (1 : Law).amp (len b - len a) := by
  rw [← q.mass_spectrum ha hab hb 0]
  apply Law.eq_one_amp
  · rw [q.call_spectrum ha hab hb, neg_zero]
    have h := q.scale_WOn ha hab hb 0 0 0 (by simp) 2 (by norm_num)
    rw [smul_zero, mul_zero, Penalty.zero_scale] at h
    cash only [h]
  · simp [q.mean_spectrum ha hab hb]

end C10.BoxBase
end OAI.NumberTheory.BSD
