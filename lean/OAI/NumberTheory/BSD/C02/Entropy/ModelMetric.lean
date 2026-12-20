module

public import OAI.NumberTheory.BSD.C02.Model.LatFacts
public import OAI.NumberTheory.HeckeWeil.AR.GeometryDefs
import OAI.NumberTheory.HeckeWeil.AR.Escape

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR

variable {s : Scale} {K : NF} {v : K.Pl} {t : Tower v} {X : Coord s} {k : ℕ}
  {Y : Type*} [BT Y]

/-- Realization as a submetric respecting (reversing) order. -/
structure ModelMetric (f : t.Lat X k → Y) : Prop where
  rate : rate Y = t.rate X k
  anc {d : ℝ} (hd : 0 ≤ d) : f (t.anchor X k d) = anchor d
  dsq (U V : t.Lat X k) : dist (f U) (f V) ^ 2 = U.dsq V
  anti : Antitone f

namespace ModelMetric

variable {f : t.Lat X k → Y} (h : ModelMetric f) (U V : t.Lat X k)
include h

theorem map_top : f ⊤ = 0 := by
  rw [← t.anchor_zero, h.anc le_rfl, anchor_zero]

variable [LatFacts]

theorem len_eq : len (f U) = U.col := by
  have a := h.dsq ((⊤ : t.Lat X k).shift 1) U
  rw [Tower.Lat.dsq_shift_left _ _ zero_le_one, ← h.dsq, t.shift_top,
    h.anc zero_le_one, anchor, dist_sq_shift, len_zero, h.rate, h.map_top,
    Tower.Lat.col_top] at a
  linarith

theorem shift_eq {d : ℝ} (hd : 0 ≤ d) : f (U.shift d) = shift (f U) d := by
  symm
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_sq_shift, dist_comm, h.dsq,
    Tower.Lat.dsq_shift_left _ _ hd, U.dsq_self, h.len_eq, h.len_eq,
    U.col_shift hd, h.rate]
  ring

theorem gap_le : gap (f V) (f U) ≤ U.dlen V := by
  rw [gap_eq_sup, sup_comm, U.dlen_eq_inf, h.len_eq, ← h.len_eq (U ⊓ V)]
  exact sub_le_sub (len_mono (sup_le (h.anti inf_le_left) (h.anti inf_le_right))) le_rfl

private theorem call_le {d : ℝ} (hd : 0 ≤ d) :
    call (f U) (f V) d ≤ (U.shift d).dlen V := by
  rw [call, ← h.shift_eq U hd]
  exact h.gap_le _ _

open MeasureTheory Set

omit h [LatFacts] in
private theorem at_zero (a b : ℝ → ℝ) (ca : Continuous a) (cb : Continuous b)
    (ia : IntegrableOn a (Ioi 0)) (ib : IntegrableOn b (Ioi 0))
    (hab : ∀ x : ℝ, 0 < x → a x ≤ b x)
    (hi : ∫ x in Ioi 0, a x = ∫ x in Ioi 0, b x) :
    a 0 = b 0 := by
  have e : (fun x ↦ b x - a x) =ᵐ[volume.restrict (Ioi 0)] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae _ (ib.sub ia)).mp
    · rw [integral_sub' ib ia, hi, sub_self]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact sub_nonneg.mpr (hab x hx)
  have h := Measure.eqOn_of_ae_eq e (cb.sub ca).continuousOn continuousOn_const
    (by rw [isOpen_Ioi.interior_eq]; exact subset_closure)
  exact (sub_eq_zero.mp (h.closure (cb.sub ca) continuous_const
    (show (0 : ℝ) ∈ closure (Ioi 0) by simp))).symm

theorem gap_eq : gap (f V) (f U) = U.dlen V := by
  have e : area (f U) (f V) = U.dsq V :=
    ((area_exact_iff (bt_tight (f U))).mpr (bt_tight (f V))).trans (h.dsq U V)
  rw [area, Tower.Lat.dsq, mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)] at e
  have g := at_zero
    (fun x ↦ call (f U) (f V) x + call (f V) (f U) x)
    (fun x ↦ (U.shift x).dlen V + (V.shift x).dlen U)
    ((call_cont ..).add (call_cont ..))
    ((U.continuous_dlen_shift V).add (V.continuous_dlen_shift U))
    ((integrableCall ..).add (integrableCall ..))
    ((U.integrableOn_dlen_shift V).add (V.integrableOn_dlen_shift U))
    (fun _ hd ↦ add_le_add (h.call_le U V hd.le) (h.call_le V U hd.le)) e
  simp only [call, shift_zero, Tower.Lat.shift_zero] at g
  linarith [h.gap_le U V, h.gap_le V U]

theorem map_inf : f (U ⊓ V) = f U ⊔ f V := by
  symm
  refine eq_of_len_eq (sup_le (h.anti inf_le_left) (h.anti inf_le_right)) ?_
  have g := h.gap_eq U V
  rw [gap_eq_sup, sup_comm, U.dlen_eq_inf, h.len_eq U, sub_left_inj] at g
  rw [h.len_eq, g]

theorem map_sup : f (U ⊔ V) = f U ⊓ f V := by
  refine eq_of_len_eq (le_inf (h.anti le_sup_left) (h.anti le_sup_right)) ?_
  have g := h.gap_eq U V
  rw [gap, inf_comm, U.dlen_eq_sup, h.len_eq V, sub_right_inj] at g
  rw [h.len_eq, g]

end ModelMetric
end OAI.NumberTheory.BSD.C02
