module

public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
public import OAI.NumberTheory.Langlands.Wires.Running.WindowActive
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Translocation

/-!
# Through zoom

From power at a cloud socket, obtain a panel zoom at the centered cloud.
Only the normalization of lengths changes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

@[instance_reducible]
def panelZoom [Wires.ExtensionKit.{0,0}] (A : Cloud) [QLinear A.C]
    (d : {x : ℝ // 0 < x}) (w : (A.armor.eye d).Power) :
    A.R.center.PanelZoom d where
  act := w.T
  coherent := by exact w.coherent (A.armor.backlit d).spans
  scales Y := {
    exact := (w.scales Y).exact
    nonneg := (w.scales Y).nonneg
    len_mul X := by
      apply (div_left_inj' d.property.ne').mp
      rw [mul_div_assoc]
      exact (w.scales Y).len_mul X
  }
  zip := w.m
  wr := @w.wr

end OAI.NumberTheory.Langlands.Cloud
