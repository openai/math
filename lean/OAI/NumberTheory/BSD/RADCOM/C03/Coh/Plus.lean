module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Biproducts and rational cuts
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

/-- Degree subadditivity at a short exact sequence. In fact only need
left exact sequence, bundleness only in middle. -/
theorem deg_exact {D : W.C.Ob} (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ D)
    (e : Exact f g) (m : f.Mono) (h : W.Reg B X) :
    W.deg B X ≤ W.deg A ((W.η.arr f).comap X) + W.deg D ((W.η.arr g).map X) := by
  have le := W.charge_le_deg (show _ ≤ D.full by wt) (h.eta_map_sat hg.src)
  apply le_trans _ (add_le_add le_rfl le)
  rw [deg, deg, h.sat_comap hf, W.charge.comap_mono_arr m, e.eq, inf_comm, add_comm]
  exact (W.charge.map g (by wt)).ge

variable {W}

@[wt] theorem Saturated.box (h : W.Saturated A U) (k : W.Saturated B V) :
    W.Saturated (A ⊞ B) (A.box B U V) := by
  rw [Ob.box_eq]
  exact (h.comap (by wt)).inf (k.comap (by wt))

theorem Bundle.saturated_graph (h : W.Bundle B) (hf : f :ₒ A ⟶ B) :
    W.Saturated (A ⊞ B) f.graph := by
  rw [Arr.graph_eq_ker]; exact h.saturated_ker (by wt)

namespace Reg

theorem left (h : W.Reg (A ⊞ B) X) : W.Bundle A := (W.bundle_plus.mp h.bundle).1

theorem right (h : W.Reg (A ⊞ B) X) : W.Bundle B := (W.bundle_plus.mp h.bundle).2

variable [W.Strict]

theorem le_plus (h : W.Reg (A ⊞ B) X) :
    X ≤ (W.η.ob A ⊞ W.η.ob B).full := by
  rw [← W.η.ob_plusT]; exact h.le

theorem eta_box_sat (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (A.box B (W.sat A X) (W.sat B Y)) = (W.η.ob A).box (W.η.ob B) X Y := by
  rwₒ [W.η.cut_boxT, h.eta_sat, k.eta_sat]

@[wt] theorem box (h : W.Reg A X) (k : W.Reg B Y) :
    W.Reg (A ⊞ B) ((W.η.ob A).box (W.η.ob B) X Y) :=
  (h.bundle.plus k.bundle).reg_of_eq (by wt) (h.eta_box_sat k)

theorem sat_box (h : W.Reg A X) (k : W.Reg B Y) :
    W.sat (A ⊞ B) ((W.η.ob A).box (W.η.ob B) X Y) = A.box B (W.sat A X) (W.sat B Y) :=
  (h.saturated.box k.saturated).sat_eq (h.eta_box_sat k)

theorem deg_box (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg (A ⊞ B) ((W.η.ob A).box (W.η.ob B) X Y) = W.deg A X + W.deg B Y := by
  rwₒ [deg, h.sat_box k, W.charge.box, W.charge_sat, W.charge_sat]

theorem map_fst (h : W.Reg (A ⊞ B) X) :
    W.Reg A (((W.η.ob A).fst (W.η.ob B)).map X) := by
  rw [← W.η.arr_fstT]; exact h.map h.left (by wt)

theorem comap_inl (h : W.Reg (A ⊞ B) X) :
    W.Reg A (((W.η.ob A).inl (W.η.ob B)).comap X) := by
  rw [← W.η.arr_inlT]; exact h.comap h.left (by wt)

theorem deg_le_inr_fst (h : W.Reg (A ⊞ B) X) :
    W.deg (A ⊞ B) X ≤
      W.deg B (((W.η.ob A).inr (W.η.ob B)).comap X) +
        W.deg A (((W.η.ob A).fst (W.η.ob B)).map X) := by
  rw [← W.η.arr_fstT, ← W.η.arr_inrT]
  exact W.deg_exact (by wt) (by wt) (A.shortExact_inr_fst B).toExact (by wt) h

theorem map_snd (h : W.Reg (A ⊞ B) X) :
    W.Reg B (((W.η.ob A).snd (W.η.ob B)).map X) := by
  rw [← W.η.arr_sndT]; exact h.map h.right (by wt)

theorem comap_inr (h : W.Reg (A ⊞ B) X) :
    W.Reg B (((W.η.ob A).inr (W.η.ob B)).comap X) := by
  rw [← W.η.arr_inrT]; exact h.comap h.right (by wt)

theorem deg_le_inl_snd (h : W.Reg (A ⊞ B) X) :
    W.deg (A ⊞ B) X ≤
      W.deg A (((W.η.ob A).inl (W.η.ob B)).comap X) +
        W.deg B (((W.η.ob A).snd (W.η.ob B)).map X) := by
  rw [← W.η.arr_sndT, ← W.η.arr_inlT]
  exact W.deg_exact (by wt) (by wt) (A.shortExact_inl_snd B).toExact (by wt) h

theorem map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.Reg (A ⊞ B) (((W.η.ob A).inl (W.η.ob B)).map X) := by
  rw [← Ob.box_bot_right]; exact h.box b.reg_bot

theorem sat_map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.sat (A ⊞ B) (((W.η.ob A).inl (W.η.ob B)).map X) =
      (A.inl B).map (W.sat A X) := by
  rw [← Ob.box_bot_right, h.sat_box b.reg_bot, b.sat_bot, Ob.box_bot_right]

theorem deg_map_inl (h : W.Reg A X) (b : W.Bundle B) :
    W.deg (A ⊞ B) (((W.η.ob A).inl (W.η.ob B)).map X) = W.deg A X := by
  rw [← Ob.box_bot_right, h.deg_box b.reg_bot, b.deg_bot, add_zero]

theorem comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.Reg (A ⊞ B) (((W.η.ob A).fst (W.η.ob B)).comap X) := by
  rw [← Ob.box_full_right]; exact h.box b.reg_full

theorem sat_comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.sat (A ⊞ B) (((W.η.ob A).fst (W.η.ob B)).comap X) =
      (A.fst B).comap (W.sat A X) := by
  rw [← Ob.box_full_right, h.sat_box b.reg_full, W.sat_full, Ob.box_full_right]

theorem deg_comap_fst (h : W.Reg A X) (b : W.Bundle B) :
    W.deg (A ⊞ B) (((W.η.ob A).fst (W.η.ob B)).comap X) = W.deg A X + W.d B := by
  rw [← Ob.box_full_right, h.deg_box b.reg_full, W.deg_full]

theorem map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.Reg (A ⊞ B) (((W.η.ob A).inr (W.η.ob B)).map X) := by
  rw [← Ob.box_bot_left]; exact b.reg_bot.box h

theorem sat_map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.sat (A ⊞ B) (((W.η.ob A).inr (W.η.ob B)).map X) =
      (A.inr B).map (W.sat B X) := by
  rw [← Ob.box_bot_left, b.reg_bot.sat_box h, b.sat_bot, Ob.box_bot_left]

theorem deg_map_inr (h : W.Reg B X) (b : W.Bundle A) :
    W.deg (A ⊞ B) (((W.η.ob A).inr (W.η.ob B)).map X) = W.deg B X := by
  rw [← Ob.box_bot_left, b.reg_bot.deg_box h, b.deg_bot, zero_add]

theorem comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.Reg (A ⊞ B) (((W.η.ob A).snd (W.η.ob B)).comap X) := by
  rw [← Ob.box_full_left]; exact b.reg_full.box h

theorem sat_comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.sat (A ⊞ B) (((W.η.ob A).snd (W.η.ob B)).comap X) =
      (A.snd B).comap (W.sat B X) := by
  rw [← Ob.box_full_left, b.reg_full.sat_box h, W.sat_full, Ob.box_full_left]

theorem deg_comap_snd (h : W.Reg B X) (b : W.Bundle A) :
    W.deg (A ⊞ B) (((W.η.ob A).snd (W.η.ob B)).comap X) = W.deg B X + W.d A := by
  rw [← Ob.box_full_left, b.reg_full.deg_box h, W.deg_full, add_comm]

end Reg

variable (W) [W.Strict]

theorem reg_box_iff (x : X ≤ (W.η.ob A).full) (y : Y ≤ (W.η.ob B).full) :
    W.Reg (A ⊞ B) ((W.η.ob A).box (W.η.ob B) X Y) ↔ W.Reg A X ∧ W.Reg B Y := by
  refine ⟨fun h => ⟨?_,?_⟩, fun h => h.1.box h.2⟩
  · simpa only [Ob.map_fst_box, inf_eq_left.mpr x] using h.map_fst
  · simpa only [Ob.map_snd_box, inf_eq_left.mpr y] using h.map_snd

theorem reg_graph (hf : f :ₒ A ⟶ B) (a : W.Bundle A) (b : W.Bundle B) :
    W.Reg (A ⊞ B) (W.η.arr f).graph :=
  (a.plus b).reg_of_eq hf.graph_le_full (W.η.cut_graphT f)

theorem sat_graph (hf : f :ₒ A ⟶ B) (b : W.Bundle B) :
    W.sat (A ⊞ B) (W.η.arr f).graph = f.graph :=
  (b.saturated_graph hf).sat_eq (W.η.cut_graphT f)

theorem deg_graph (hf : f :ₒ A ⟶ B) (b : W.Bundle B) :
    W.deg (A ⊞ B) (W.η.arr f).graph = W.d A := by
  rw [deg, W.sat_graph hf b, W.charge.graph, W.charge_obj, hf.src]

end OAI.NumberTheory.BSD.RADCOM.Coh
