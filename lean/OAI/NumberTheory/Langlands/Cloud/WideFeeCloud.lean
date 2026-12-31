module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WideFeeDial
public import OAI.NumberTheory.Langlands.Cloud.CloudLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
import OAI.NumberTheory.Langlands.Length.Sec

/-!
# Comparing broad paid lamps issued by a cloud
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud


open LatticeModifications PIT

variable [Wires.ExtensionKit.{0,0}] (A : Cloud) [A.Central] [QLinear A.C]
    (d w e : {x : ℝ // 0 < x})

abbrev dial : (A.lamp w e).Dial :=
  ⟨(A.lamp d e).τ, (A.lamp d e).factor, (A.lamp d e).pos⟩

lemma lamp_cost_anti (h : d ≤ w) (X) : (A.lamp w e).ν X ≤ (A.lamp d e).ν X := by
  let C := (A.lamp w e).C
  let : Tau C := {
    tau := fun t X => (A.scalar e t).app X
    tau_nonpos := A.scalar_nonpos e
    tau_add := A.scalar_add e
    tau_nat := fun t _ _ f => ((A.scalar e t).natural f).symm }
  let := Tau.withDepth C
  have := (len C).balanced_of_tau
  have m := (len C).sec_anti_right X le_rfl d.2 (b := w.val) h
  rw [Length.sec,Length.sec,Length.h_zero,sub_zero,sub_zero,sub_zero,sub_zero] at m
  change e.val / w * (len C).h X w ≤ e.val / d * (len C).h X d
  rw [div_mul_eq_mul_div, mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left m e.2.le


lemma dial_snug (h : d ≤ w) : (A.dial d w e).Snug (d.val/w) 1 where
  bound X := by rw [one_mul]; exact A.lamp_cost_anti _ _ _ h X
  clear X k := by
    change (A.lamp d e).film.Clear X at k
    have t : (A.lamp w e).film.Clear X := by
      have b := A.scalar_add e d.2.le (sub_nonneg.mpr (show d.val ≤ w.val from h)) X
      rw [add_sub_cancel] at b
      change (A.scalar e d).app X = 0 at k
      rw [k, Mor.zero_seq] at b
      exact b
    refine ⟨t, ?_⟩
    change (A.lamp w e).film.ν X = d.val / w * (A.lamp d e).film.ν X
    rw [Film.cost_clear _ t, Film.cost_clear _ k, ← mul_assoc]
    change e.val / w * _ = d.val / w * (e.val / d) * _
    rw [mul_comm (d.val / w.val), div_mul_div_cancel₀ d.2.ne']
    rfl

abbrev dialPrefix (h : d ≤ w) : Lamp.Prefix (A.lamp d e) (A.lamp w e) (d.val/w) 1 :=
  ⟨A.dial d w e,rfl,A.dial_snug _ _ _ h⟩

end OAI.NumberTheory.Langlands.Cloud
