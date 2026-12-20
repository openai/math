module

public import OAI.NumberTheory.BSD.C03.ExtD.Spec
public import OAI.NumberTheory.BSD.C03.ExtD.Opt.Spec
public import OAI.NumberTheory.BSD.C03.ExtD.Recon
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Old
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Initial
import OAI.NumberTheory.BSD.C03.ExtD.Restrict
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Extending tensor compatibility

Start with the exact grid law; get a trial extension. By the extremal
argument (including ultralimit, conditioning, and discrepancy
elimination), we can choose such a trial with enough retained cuts for
reconstruction. Then the reverse criterion applies. This file assembles
these results, including variations.
-/

namespace OAI.NumberTheory.BSD.C03.ExtD
open ShaFiniteness Stage

public theorem extension_theorem [BestKit] [Cat.RetainedTensors] [ReconstructionTheorem] :
    ExtensionTheorem where
  extend I grid := by
    obtain ⟨T, ret, err, keep, ind, mx, dense, lower, upper⟩ :=
      BestKit.choose I (Trial.initial I grid)
    obtain ⟨B⟩ := T.A.reconstruct I.essSmall I.gen T.vol_b keep ind
    obtain ⟨g, t⟩ := T.cost.reconstruct_grid_tilted B mx lower upper
    exact ⟨{
      H := B.D
      J := B.J
      cost := T.cost.reconstruct B
      grid := g
      tilted := t
      gen := B.gen
      dense := T.cost.reconstruct_dense B dense
      d_top x := by
        rw [T.cost.reconstruct_d, (B.link x).cut_top, T.d_top]
      good_d {x} hx U hU := by
        rw [T.cost.reconstruct_d]
        simpa only [err, zero_mul] using (T.good hx).upper
          ((T.cost.reconstruct_reg B x U).mp hU)
      reg_cut h := by
        rw [T.cost.reconstruct_reg, B.old]
        exact T.reg_old h
      d_cut h := by
        rw [T.cost.reconstruct_d, B.old]
        exact T.d_old h
      var {x y e L} v := by
        refine ⟨T.cost.reconstruct_var B e (T.var v), fun z => ?_⟩
        have h := T.cost.reconstruct_var B _ (T.var (v.whisker z))
        rwa [I.m.mapIso_tensMapIso, B.J.mapIso_refl] at h
      diff_cut v _ h := by
        rw [T.cost.reconstruct_d, T.cost.reconstruct_d, B.old, B.old]
        exact T.var_old v h
    }⟩

end OAI.NumberTheory.BSD.C03.ExtD
