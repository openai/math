module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveEchoCrate

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Future.Via
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Future.FutureArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenStable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Metric low theory
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc

private lemma crate [Zoom] {g : KMat 4 4} (h : Healthy g) : Crate g :=
  ⟨h.price, h.price.det_unit, h.det_low⟩

theorem lowTheory [ArcTheory] [ElemTheory] : LowTheory where
  transfer h s d :=
    have c := crate h
    have c' := c.via d
    Future.via h s c'.price c'.inv.price (c.price.det_via d) (c.inv_via d)
  healthy h := Future.wholesome h
  stable h := Numeric.stable h
  root_smul _ _ ha p := Future.root_smul _ p _ ha
  root_quad h := Future.root_quad h
  root_pos h _ hp := Future.root_pos h hp
  root_transverse h _ hp := Future.transverse_pos h hp
  root_exact h _ hp := Future.root_exact h hp
  root_transverse_exact h _ hp := Future.transverse_exact h hp
  root_lip h _ h' _ _ hp d := Future.lip h h' hp ((crate h').inv_sub (crate h) d)
  arc_root hg hp h e := Future.arc (hg.matrix_invZ
    (fun t ht => (h t ht).price.det_unit) (h _ zero_mem_delta).det_low) hp h e
  reads_root h _ _ _ mg mp := Future.reads h (mg.inv_mat h.det_neg.ne) mp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.Warden.lowTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
