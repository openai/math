module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Price
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Pipe.Action
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Split

/-!
# Functoriality

Image and kernel of the literal map are transported to the
corresponding subobjects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis OrderDual Stage
open scoped Ac

variable {g : ℕ} {Λ : PlaceTower} (M : First.Machine (frame g) Λ)

namespace Cal

variable {V : Type} [AddCommGroup V] {S S' D : Script V}
variable (b : Chart g (song g D))

variable [Module ℚ V] {M} (K : Cal M)
include K

variable {W : Type} [AddCommGroup W] [Module ℚ W] {E : Script W}
variable (c : Chart g (song g E)) (p : Pipe V W) (e : p.im D ≤ E)

lemma fill_im (h : Tuned g S) (u : S ≤ D) :
    (lead M b c (p.tune g e)).pull (ofDual (fill M b S)) =
      ofDual (fill M c (p.im S)) := by
  let a := K.chart h
  let d := K.chart (p.tuned_im h)
  obtain ⟨s,hs⟩ := p.section_exists h rfl
  have hm : (lead M a d (p.tune g le_rfl)).Monic :=
    Mor.Monic.of_seq (g := lead M d a s) (by
      rw [← lead_comp,hs,lead_id,Mor.monic_iff_ker,Mor.ker_aid])
  rw [fill_eq M b a u, fill_eq M c d ((p.im_mono u).trans e), ofDual_toDual,
    ofDual_toDual, ← Mor.ker_seq, ← lead_comp, p.tune_rise, lead_comp M _ d, hm.ker_seq]

lemma ker (h : Tuned g D) : (lead M b c (p.tune g e)).ker = ofDual (fill M c (p.im D)) := by
  rw [← K.fill_im b c p e h le_rfl, fill_all, ofDual_top, Mor.pull_bot]

lemma range (h : Tuned g D) :
    (lead M b c (p.tune g e)).range = ofDual (fill M b (p.null D)) := by
  apply eq_of_le_of_rk_ge
  · rw [fill_eq M b (K.chart (p.tuned_null h)) p.null_le, ofDual_toDual,
      Mor.range_le_ker_iff, ← lead_comp, p.tune_null, map_zero]
  · rw [← rk_kernel, K.ker b c p e h, toDual_ofDual,
      K.fill_cost c (p.tuned_im h) e]
    have hr := rk_toDual (ofDual (fill M b (p.null D)))
    rw [toDual_ofDual,K.fill_cost b (p.tuned_null h) p.null_le, Ranked.dualOffset_eq,
      rk_bot, zero_add, Sb.rk_top,K.size b h,p.cost_exact h] at hr
    exact le_of_eq (add_left_cancel (eq_sub_iff_add_eq.mp hr))

end Cal

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
