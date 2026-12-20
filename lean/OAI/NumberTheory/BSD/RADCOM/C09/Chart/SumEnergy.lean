module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.SumH
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Defs
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Energy of sums and columns

Energy scaling under amplification including the possibility of infinite energy.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {C : Sheet} [C.Length]
variable {S : Shell C} {d : Chart S ℝ} {A B : S.F}

namespace Law
variable (hd : d.Law)
include hd

public theorem H_lat (A : S.F) : (d.lat A).H = (d.D A).H :=
  Deg.H_comap_Iic (fun _ => hd.le) (fun _ => rfl)

public theorem slope_lat (A : S.F) : (d.lat A).slope = (d.D A).slope :=
  Deg.slope_comap_Iic (fun _ => hd.le) (fun _ => rfl)

omit [C.Length] in
public theorem feasible_lat : (d.lat A).Feasible ↔ (d.D A).Feasible := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.nonempty
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨⟨x,hx⟩, ⟨c,fun y hy => hc (x := ⟨y,hd.le hy⟩) hy⟩, _,fun _ => hd.le⟩
  · intro h
    obtain ⟨x,hx⟩ := h.nonempty
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨⟨⟨x,hd.le hx⟩,hx⟩, ⟨c,fun _ hy => hc hy⟩, ⊤,fun _ _ => le_top⟩

variable [C.Complete]

public theorem eBase_lat (h : S.Ok A) : (d.lat A).EBase :=
  ⟨(hd.law h).comap_Iic _, hd.full h⟩

private def fee (d : Chart S ℝ) (A : S.F) (t : ℝ) : ℝ :=
  (d.D A).H t + ((d.D A).H (-t) - (d.d A - (-t) * (S.η A).rk))

private theorem fee_nonneg (ha : (d.D A).Feasible) (t) : 0 ≤ fee d A t := by
  unfold fee
  rw [← hd.H_lat]
  exact (hd.eBase_lat (hd.ok_of_feasible ha)).fee_nonneg (hd.feasible_lat.mpr ha) t

private theorem energy_eq (ha : (d.D A).Feasible) :
    (d.lat A).energy =
      ↑(∫⁻ t in Ioi 0, ENNReal.ofReal (fee d A t)) := by
  unfold fee
  rw [← hd.H_lat]
  exact (hd.eBase_lat (hd.ok_of_feasible ha)).energy_eq_lintegral (hd.feasible_lat.mpr ha)

omit hd [C.Complete] in
private theorem measurable (ha : (d.D A).Feasible) :
    Measurable (fun t => ENNReal.ofReal (fee d A t)) :=
  (ha.continuous_H.add ((ha.continuous_H.comp continuous_id.neg).sub
    (continuous_const.sub (continuous_id.neg.mul continuous_const)))).measurable.ennreal_ofReal

public theorem energy_plus (ha : (d.D A).Feasible) (hb : (d.D B).Feasible) :
    (d.lat (S.plus A B)).energy = (d.lat A).energy + (d.lat B).energy := by
  have e (t) : ENNReal.ofReal (fee d (S.plus A B) t) =
      ENNReal.ofReal (fee d A t) + ENNReal.ofReal (fee d B t) := by
    rw [← ENNReal.ofReal_add (hd.fee_nonneg ha t) (hd.fee_nonneg hb t)]
    unfold fee
    rw [hd.H_plus ha hb, hd.H_plus ha hb,
      hd.d_plus (hd.ok_of_feasible ha) (hd.ok_of_feasible hb),
      S.eta_plus, Ob.rk_plus, mul_add]
    congr 1
    abel
  rw [hd.energy_eq (hd.feasible_plus ha hb), hd.energy_eq ha, hd.energy_eq hb]
  simp_rw [e]
  rw [lintegral_add_left (measurable ha), EReal.coe_ennreal_add]

end Law

open Law

namespace Columns
variable {W : C.Ob} {c : Chart W.columnShell ℝ}
  (hc : c.Columns) (hl : c.Law)
include hc hl

variable [C.Complete]

public theorem energy (ha : c.row.Feasible) (A : W.Col) :
    (c.lat A).energy = Nat.card A.I * c.single.energy := by
  have e (t) : ENNReal.ofReal (fee c A t) =
      Nat.card A.I * ENNReal.ofReal (fee c W.oneCol t) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    unfold fee
    rw [hc.H hl ha A, hc.H hl ha A, hc.d_card hl A,
      W.columnShell_eta A, A.rk_total]
    rw [mul_add, mul_sub, mul_sub, mul_left_comm (-t)]
    rfl
  rw [hl.energy_eq (hc.feasible hl ha A)]
  simp_rw [e]
  rw [lintegral_const_mul _ (measurable ha), EReal.coe_ennreal_mul,
    ← hl.energy_eq ha]
  rfl

end Columns
end
end OAI.NumberTheory.BSD.RADCOM.Chart
