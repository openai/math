module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Price
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Split

/-!
# Lattice laws

For joins, use splitting of the joint map to get covering by arrows;
then meets by modularity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis OrderDual Stage
open scoped Ac

variable {g : ℕ} {Λ : PlaceTower} (M : First.Machine (frame g) Λ)

private lemma by_parts {A B C D : Bass} (a : Chart g A) (b : Chart g B)
    (c : Chart g C) (d : Chart g D)
    (u : Tune A C) (v : Tune B C) (t : Tune C D)
    (h : ∃ r s, u.comp r + v.comp s = Tune.id C) :
    (lead M a d (t.comp u)).ker ⊓ (lead M b d (t.comp v)).ker ≤ (lead M c d t).ker := by
  obtain ⟨r,s,e⟩ := h
  have ht : (t.comp u).comp r + (t.comp v).comp s = t := by
    rw [← Tune.comp_assoc, ← Tune.comp_assoc, ← Tune.comp_add, e, Tune.comp_id]
  have he := congrArg (lead M c d) ht
  rw [map_add,lead_comp M _ a,lead_comp M _ b _ _ s] at he
  rw [← he]
  rintro x ⟨hx,hy⟩
  rw [Mor.mem_ker] at hx hy ⊢
  simp only [Mor.add_apply,Mor.seq_apply,hx,hy,Mor.map_zero,add_zero]

namespace Cal

variable {V : Type} [AddCommGroup V] {S S' D : Script V}
variable (b : Chart g (song g D))

variable [Module ℚ V] {M} (K : Cal M)
include K

lemma fill_sup (h : Tuned g S) (k : Tuned g S') (e : S ≤ D) (f : S' ≤ D) :
    fill M b (S ⊔ S') = fill M b S ⊔ fill M b S' := by
  refine le_antisymm ?_ (sup_le (fill_mono M b le_sup_left) (fill_mono M b le_sup_right))
  rw [fill_eq M b (K.chart (h.sup k)) (sup_le e f), fill_eq M b (K.chart h) e,
    fill_eq M b (K.chart k) f]
  exact by_parts M _ _ _ b (rise g le_sup_left) (rise g le_sup_right) (rise g (sup_le e f))
    (h.parts k)

lemma fill_inf (h : Tuned g S) (k : Tuned g S') (e : S ≤ D) (f : S' ≤ D) :
    fill M b (S ⊓ S') = fill M b S ⊓ fill M b S' := by
  refine eq_of_le_of_rk_ge (le_inf (fill_mono M b inf_le_left) (fill_mono M b inf_le_right)) ?_
  have ht := rk_sup_add_rk_inf (fill M b S) (fill M b S')
  rw [← K.fill_sup b h k e f, K.fill_cost b h e, K.fill_cost b k f,
    K.fill_cost b (h.sup k) (sup_le e f)] at ht
  rw [K.fill_cost b (h.inf k) (inf_le_left.trans e)]
  apply le_of_eq
  apply add_left_cancel (a := cost g (S ⊔ S'))
  rw [ht]
  exact ((add_comm ..).trans (price_modular omega_free h.tame k.tame h.small k.small)).symm

end Cal

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
