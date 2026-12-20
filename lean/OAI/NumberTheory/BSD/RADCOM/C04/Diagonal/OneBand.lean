module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Gain
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Quota
import Mathlib.Tactic.LinearCombination

/-!
# The step estimate

Three-point estimate at one band. We combine the gains from contacts
with price bounds, giving a quota increment inequality on an interval
between nested packets. Numerical analysis of this inequality was
done in ThreeMath.

Output `oneBand` is quantitative: through any rational relative depth
below one, for a sufficiently narrow band (width controlled by the
square of the depth-step mesh), normalized excess in the limit is
bounded by rank times a constant times the mesh. This applies at a
single box.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite

open Filter OAI.NumberTheory.HeckeWeil.AR Topology

variable {W : Coh} [W.Zonal] {E : Curve} {Ps S : GoodSet} {B : Box} {a : ℝ} {K : Kite W E}
  (h : K.Laws Ps B a)
include h

private def feeAt (S : GoodSet) (B : Box) (a : ℝ) (P Q : E.Point KB) :=
  B.nuLo * a * (fee S P Q).deg

private def quotaAt (B : Box) (a : ℝ) (P : E.Point KB) :=
  B.nuHi * a * E.height P

private theorem rate_at (m : Move E) {y : ℝ} (hy : 0 < y) (hy' : y < 1) :
    ∃ c, ∀ n, K.cost (K.atDepth a (m.point n) y) ≤
      y * K.rank * quotaAt B a (m.point n) + c := by
  obtain ⟨k, hp⟩ := m.packetField
  obtain ⟨c,hc⟩ := h.price k (mul_pos h.apos hy)
    (mul_lt_of_lt_one_right h.apos hy')
  refine ⟨c,fun n => (hc _ (hp n)).trans_eq ?_⟩
  change K.cod (K.atDepth a _ y) * _ + _ = _
  rw [h.cod_at (m.mem n), unitCut_of_mem ⟨hy.le,hy'.le⟩, mul_comm y]
  rfl

variable [ThinGain] [Quota]

private theorem exact_estimate (hs : S ≤ Ps) (R : E.Point KB) (t : Step) (p q : Move E) :
    ∃ C, ∀ n, let P := p.point n; let Q := q.point n
    Triple S P Q R → ∀ T,
      excess K.amb T (K.atDepth a P t.y) - excess K.amb T (K.atDepth a P (t.y-t.s)) ≤
      C + K.rank * t.error T (quotaAt B a P) (quotaAt B a Q)
        (feeAt S B a P Q) (feeAt S B a P R) (feeAt S B a Q R) := by
  obtain ⟨g,hg⟩ := h.gain hs t R
  obtain ⟨c,hc⟩ := rate_at h p t.ypos t.y_lt
  obtain ⟨d,hd⟩ := rate_at h q t.zpos t.z_lt
  refine ⟨g+c+d,?_⟩
  intro n P Q ht T
  refine excess_incr (h.reg_at ht.pmem _) (h.reg_at ht.pmem _)
    (h.anti_at ht.pmem (sub_le_self _ t.spos.le)) ?_
  intro D hr hl hu
  have ho : K.cod (K.atDepth a P t.y) = t.y * K.rank := by
    rw [h.cod_at ht.pmem, unitCut_of_mem ⟨t.ypos.le,t.y_lt.le⟩, mul_comm]
  have hl' : (t.y-t.s)*K.rank ≤ K.cod D := by
    refine le_trans ?_ (K.cod_anti hu)
    rw [h.cod_at ht.pmem, unitCut_of_mem ⟨sub_nonneg.mpr t.sy,
      (sub_le_self _ t.spos.le).trans t.y_lt.le⟩, mul_comm]
  have hu' : K.cod D ≤ t.y*K.rank := (K.cod_anti hl).trans ho.le
  rw [show len D - len (K.atDepth a P t.y) = t.y*K.rank - K.cod D by
    rw [← ho]; exact (sub_sub_sub_cancel_left ..).symm]
  refine le_trans ?_ (add_le_add le_rfl (t.error_bound hl' hu' ..))
  specialize hg P Q ht D hr hl hu
  change t.gain (feeAt S B a P Q) (feeAt S B a P R) (feeAt S B a Q R)
    K.rank (K.cod D) ≤ _ at hg
  linear_combination hg + hc n + hd n

omit h [ThinGain] [Quota] in
private theorem scaled {f H : ℕ → ℝ} {r : ℝ} (c : ℝ)
    (h : Tendsto (fun n => f n / H n) highFilter (𝓝 r)) :
    Tendsto (fun n => c * f n / H n) highFilter (𝓝 (c*r)) := by
  simpa only [← mul_div_assoc] using h.const_mul c

omit h [ThinGain] [Quota] in
private theorem scaled_one {f H : ℕ → ℝ} (c : ℝ)
    (h : Tendsto (fun n => f n / H n) highFilter (𝓝 1)) :
    Tendsto (fun n => c * f n / H n) highFilter (𝓝 c) := by
  simpa using scaled c h

/-- Depth-step estimate summed through a packet depth. -/
theorem oneBand (m : Move E) {d : ℚ} (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) < 1)
    {n : ℕ} (hn : 0 < n) {C : ℝ} (hl : B.nuLo * a ≤ C)
    (hw : B.nuHi * a - B.nuLo * a ≤ C * ((n:ℝ)⁻¹)^2) :
    Upper (fun i => excess K.amb (C * m.height i)
      (K.atDepth a (m.point i) d) / m.height i)
      highFilter (K.rank * (Step.cap d * C * (n:ℝ)⁻¹)) := by
  apply Step.iterate (fun x i => excess K.amb (C*m.height i)
    (K.atDepth a (m.point i) x)) m.height n hn d hd hd'
  · apply Upper.of_tendsto
    refine tendsto_const_nhds.congr fun i => ?_
    rw [atDepth, mul_zero, h.full (m.mem i) le_rfl, excess_full h.bundle, zero_div]
  intro t hy hs
  obtain ⟨S,hS,ht⟩ := m.mate_triple Ps t
  obtain ⟨c,hc⟩ := exact_estimate h hS m.origin t m (m.mate t)
  exact t.asymptotic (mul_nonneg B.nuLo_pos.le h.apos.le) hl hw hy hd' hs
    K.rank_nonneg m.high (scaled_one _ m.height_limit) (scaled _ (m.mate_height_limit t))
    (scaled _ (m.joint_fee_limit t S)) (scaled_one _ (m.fee_limit S m.origin))
    (scaled _ (m.mate_fee_limit t S m.origin)) ⟨c, ht.mono fun i h => hc i h _⟩

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
