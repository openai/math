module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutPocket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect

/-! # Reading unit window cuts as lattices -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith Arith.Place

variable {R : Arith} {W : Wires R} (M : Mega W)
    {a b : ℝ} {v : M.S.Place} {L L' : v.Lat M.hub}
    {y z : Cut (v.pane a b M.hub)}

theorem lamp_le_unit : M.lamp v a b L ≤ Cut.unit :=
  Cut.le_unit.mpr (Cut.in_place_single _ _)

theorem lamp_mono (h : L ≤ L') : M.lamp v a b L ≤ M.lamp v a b L' :=
  Cut.place_le_place.mpr (Lat.peek_mono _ _ h)

theorem germ_lamp (h : L.Between a b) :
    M.germ v a b (M.lamp v a b L) = L := by
  erw [germ, lamp, Cut.shadow_place]
  exact h.grow_peek

theorem lamp_germ (hy : y ≤ Cut.unit) :
    M.lamp v a b (M.germ v a b y) = y := by
  erw [lamp, germ, Lat.peek_grow]
  exact Cut.place_shadow (by simpa using Cut.le_unit.mp hy)

theorem germ_mono (h : y ≤ z) : M.germ v a b y ≤ M.germ v a b z :=
  (grow_le_grow ..).mpr (by
    suffices Cut.shadow (.single 0) y ≤ Cut.shadow (.single 0) z from this
    obtain ⟨_,_,_,_,rfl,rfl⟩ := y.exists_joint z
    rw [Cut.shadow_place_change, Cut.shadow_place_change]
    exact PP.map_mono _ _ (Cut.place_le_place.mp h))

theorem between_germ (h : a ≤ b) : (M.germ v a b y).Between a b :=
  Lat.between_grow h _

theorem lamp_le_lamp (h : L.Between a b) (h' : L'.Between a b) :
    M.lamp v a b L ≤ M.lamp v a b L' ↔ L ≤ L' :=
  ⟨fun e => (M.germ_lamp h).ge.trans ((M.germ_mono e).trans (M.germ_lamp h').le),
   M.lamp_mono⟩

theorem germ_le_germ (hy : y ≤ Cut.unit) (hz : z ≤ Cut.unit) :
    M.germ v a b y ≤ M.germ v a b z ↔ y ≤ z :=
  ⟨fun e => (M.lamp_germ hy).ge.trans ((M.lamp_mono e).trans (M.lamp_germ hz).le),
   M.germ_mono⟩

@[simp] theorem lamp_upper : M.lamp v a b (v.scalarLat _ b) = Cut.unit := by
  rw [lamp, Lat.peek_scalar_hi, ← Cut.axis_singleton_zero]
  exact (Cut.axis_singleton _).symm

theorem lamp_lower (h : a ≤ b) : M.lamp v a b (v.scalarLat _ a) = ⊥ := by
  have k : (v.scalarLat M.hub a).peek a b = ⊥ := by
    simpa only [min_eq_left h] using (Lat.peek_scalar_lo (v := v) (A := M.hub) (a := a) (b := b))
  rw [lamp, k]
  exact Cut.place_bot _

theorem rk_germ [M.Quality] (hy : y ≤ Cut.unit) :
    Ranked.rk (M.germ v a b y) = min a b + y.rk := by
  have k := Cut.place_shadow (e := .single 0) (X := y) (by simpa using Cut.le_unit.mp hy)
  erw [← k, Cut.rk_place, germ, Cut.shadow_place, rank_grow, M.quality.rank, one_mul]
  rfl

theorem rk_lamp [M.Quality] (h : L.Between a b) :
    (M.lamp v a b L).rk = Ranked.rk L - a := by
  have e := M.rk_germ (M.lamp_le_unit (a := a) (b := b) (L := L))
  rw [M.germ_lamp h, min_eq_left h.le] at e
  rw [e, add_sub_cancel_left]

theorem germ_sup (hy : y ≤ Cut.unit) (hz : z ≤ Cut.unit) :
    M.germ v a b (y ⊔ z) = M.germ v a b y ⊔ M.germ v a b z := by
  rw [← M.lamp_germ hy, ← M.lamp_germ hz]
  unfold germ lamp
  erw [← Cut.place_sup, Cut.shadow_place, Cut.shadow_place, Cut.shadow_place]
  exact grow_sup ..

theorem germ_inf (hy : y ≤ Cut.unit) (hz : z ≤ Cut.unit) :
    M.germ v a b (y ⊓ z) = M.germ v a b y ⊓ M.germ v a b z := by
  rw [← M.lamp_germ hy, ← M.lamp_germ hz]
  unfold germ lamp
  erw [← Cut.place_inf, Cut.shadow_place, Cut.shadow_place, Cut.shadow_place]
  exact grow_inf ..

theorem lamp_sup (h : L.Between a b) (h' : L'.Between a b) :
    M.lamp v a b (L ⊔ L') = M.lamp v a b L ⊔ M.lamp v a b L' := by
  have e := M.lamp_germ (y := M.lamp v a b L ⊔ M.lamp v a b L')
    (sup_le M.lamp_le_unit M.lamp_le_unit)
  rwa [M.germ_sup M.lamp_le_unit M.lamp_le_unit, M.germ_lamp h, M.germ_lamp h'] at e

theorem lamp_inf (h : L.Between a b) (h' : L'.Between a b) :
    M.lamp v a b (L ⊓ L') = M.lamp v a b L ⊓ M.lamp v a b L' := by
  have e := M.lamp_germ (y := M.lamp v a b L ⊓ M.lamp v a b L')
    (inf_le_of_left_le M.lamp_le_unit)
  rwa [M.germ_inf M.lamp_le_unit M.lamp_le_unit, M.germ_lamp h, M.germ_lamp h'] at e

variable [M.Quality] (s : Specialization v) [s.Good] {X X' : Cut M.space}

theorem glow_mono (h : L ≤ L') (hx : X ≤ X') :
    M.glow s a b L X ≤ M.glow s a b L' X' :=
  Cut.tensor_mono ((M.window s a b).cut_mono hx) (M.lamp_mono h)

theorem glow_le_cut : M.glow s a b L X ≤ (M.window s a b).cut X :=
  Cut.tensor_le_of_le_unit M.lamp_le_unit _

theorem floor_le_cut (t : ℝ) : M.floor s a b t X ≤ (M.window s a b).cut X :=
  M.glow_le_cut s

theorem floor_mono {h h' : ℝ} (hh : h ≤ h') (hx : X ≤ X') :
    M.floor s a b h X ≤ M.floor s a b h' X' :=
  M.glow_mono s (Lat.scalar_mono hh) hx

@[simp] theorem floor_upper : M.floor s a b b X = (M.window s a b).cut X := by
  rw [floor, glow, M.lamp_upper]
  exact Cut.tensor_unit _

theorem floor_lower (h : a ≤ b) : M.floor s a b a X = ⊥ := by
  rw [floor, glow, M.lamp_lower h]
  exact Cut.tensor_bot _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
