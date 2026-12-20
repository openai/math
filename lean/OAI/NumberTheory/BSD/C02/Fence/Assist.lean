module
public import OAI.NumberTheory.HeckeWeil.G.TraStage
public import OAI.NumberTheory.HeckeWeil.G.ScaleStage
public import OAI.NumberTheory.HeckeWeil.G.DupStage

/-!
# Auxiliary lemmas for stability

For both graph probes and separating flags.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open HeckeWeil.AR

variable {F : Frame} {A : F} {P : Type} {ν : P → ℝ}

namespace Dup

variable [Copies F] {W : Web F} [Lat W] [Blocks W]

lemma inject_stack (I : Slots) (x : I → W A) :
    inject W (stack I x) = stack I (fun i => inject W (x i)) := by
  exact (rep_inject _ A).split.eq (st I (fun _ => rep_inject _ A)) (Blocks.stack_ten ..)

lemma inject_mix (I : Slots) (g : I.GLQ) (x : W (F.copy I ▣ A)) :
    inject W (mix I g x) = mix I g (inject W x) := by
  exact (rep_inject _ A).split.eq ((rep_inject _ A).split.mix I g) (Blocks.mix_ten ..).symm

end Dup

namespace Scaled

open Rescale

variable (W : Web F) [Lat W] [Conic W] (c : ℝ)

/-- Reinsert a flag with original score units. -/
def inlay : Emb W (W.scaled c) where
  map x := scalePt c (dil (factor c)⁻¹ x)
  zero _ := Rescale.ext (dil_zero _)
  dist x y := by
    rw [dist_eq, val_scalePt, val_scalePt, dist_dil (inv_pos.mpr (factor_pos c)).le,
      mul_inv_cancel_left₀ (factor_pos c).ne']
  ten x y := Rescale.ext (ten_dil x y _).symm
  act g x := Rescale.ext (act_dil g x _).symm

variable {W}

lemma val_inlay (x : W A) : (inlay W c x).val = dil (factor c)⁻¹ x := rfl

lemma inlay_law : (inlay W c).Law where
  inf x y := Rescale.ext (dil_inf ..)
  sup x y := Rescale.ext (dil_sup ..)
  shift x t := Rescale.ext (by
    rw [val_inlay, val_shift, val_inlay, dil_shift (inv_pos.mpr (factor_pos c)).le,
      inv_mul_eq_div])

section

variable [Copies F] [Blocks W]

lemma inlay_stack (I : Slots) (x : I → W A) :
    inlay W c (stack I x) = stack I (fun i => inlay W c (x i)) :=
  Rescale.ext (stack_dil I x _).symm

lemma inlay_mix (I : Slots) (g : I.GLQ) (x : W (F.copy I ▣ A)) :
    inlay W c (mix I g x) = mix I g (inlay W c x) :=
  Rescale.ext (mix_dil I g x _).symm

end

lemma height_inlay [RescaleAPI.{1}] (S : Stage ν) {A : S.F} (x : S.X A) :
    (S.scaled c).h (inlay S.X c x) = ↑(factor c) * S.h x := by
  rw [height]
  change _ * S.h (dil (factor c)⁻¹ x) = _
  rw [S.h_dil (inv_pos.mpr (factor_pos c)).le, ← mul_assoc, ← WithTop.coe_mul,
    sq, mul_inv_cancel_right₀ (factor_pos c).ne']

end Scaled

namespace Focus

open Filter

variable {S : Stage ν} (f : Focus S) {A : S.F}

lemma project_dil (x : S.X A) (r : ℝ) :
    f.gx.project (dil r x) = dil r (f.gx.project x) := by
  rcases le_total r 0 with h|h
  · rw [dil_nonpos h, dil_nonpos h]
    exact Tra.proj_zero _
  · exact (Tra.dil_proj h ..).symm

/-!
On a zero-direction register, projection preserves lattice operations
and distance, and specialization is intertwined everywhere.
-/

variable (h : f.d A = 0)
include h

lemma lim_project_zero (x : S.X A) : Tra.Lim (fun _ => x) (f.gx.project x) := by
  apply (f.gx.glim x).congr
  refine .of_forall fun t => ?_
  change flow (rad (f.d A)) x t = x
  rw [flow_eq_cadd, rad_apply, h, dil_zero, cadd_zero]

lemma dist_project_zero (x y : S.X A) :
    dist (f.gx.project x) (f.gx.project y) = dist x y :=
  tendsto_nhds_unique ((f.lim_project_zero h x).dist (f.lim_project_zero h y))
    tendsto_const_nhds

lemma project_inf_zero (x y : S.X A) :
    f.gx.project (x ⊓ y) = f.gx.project x ⊓ f.gx.project y :=
  (f.lim_project_zero h (x ⊓ y)).unique
    ((f.lim_project_zero h x).inf (f.lim_project_zero h y))

lemma project_sup_zero (x y : S.X A) :
    f.gx.project (x ⊔ y) = f.gx.project x ⊔ f.gx.project y :=
  (f.lim_project_zero h (x ⊔ y)).unique
    ((f.lim_project_zero h x).sup (f.lim_project_zero h y))

lemma R_project_zero [TransverseAPI.{1}] (ht : S.Trimmed) (v) (x : S.X A) :
    f.R v (f.gx.project x) = (f.ly v).project (S.R v x) := by
  have hzero (t : ℝ) : ((f.ly v).D A) t = 0 := by
    change S.dir v (f.d A) _ = _
    rw [h, S.dir_apply, dil_zero, S.R_zero]
  refine (f.R_one v ht x).eq ((f.ly v).glim _) fun t => ?_
  rw [hzero, flow_zero, S.dir_apply, dil_one]
  symm
  rcases le_total t 0 with k|k
  · exact flow_nonpos _ _ k
  rw [← dist_eq_zero, dist_flow_self _ _ k, hzero, size_zero, mul_zero]

end Focus

end OAI.NumberTheory.HeckeWeil.G
