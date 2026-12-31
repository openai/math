module

public import OAI.NumberTheory.Langlands.ArrayBasic
public import OAI.NumberTheory.Langlands.RankPP.Window
import OAI.NumberTheory.Langlands.RankPP.Window.WindowBasic
import OAI.NumberTheory.Langlands.RawPP.Height.HeightBasic
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-! Cylinders for height and specialization. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections.Packet Mat
open scoped Ac

variable {a b : Mat}

namespace RawPP.Height

theorem grade_split {C : Ac} {S : PP C} (h : S.Height) {x y}
    (f : Mor x y) (g : Mor y x) (e : g ≫ₐ f = aid y)
    (p : S.pred x) (hp : S.map g (S.map f p) ≤ p) :
    h p = h (p ⊓ S.pre f ⊥) + h (S.map f p) := by
  have k : (p ⊓ S.pre f ⊥) ⊔ S.map g (S.map f p) = p := by
    rw [inf_sup_assoc_of_le _ hp, ← S.pre_map, ← S.map_seq g, e, S.map_aid]
    exact inf_eq_left.mpr (S.le_pre_map ..)
  refine le_antisymm ?_ (by rw [add_comm]; exact h.grade ..)
  conv_lhs => rw [← k]
  exact (h.sup_le ..).trans (add_le_add le_rfl (h.map_le ..))

theorem block_sum {C : Ac} {S : PP C} (h : S.Height) {ι : Type*} [Fintype ι]
    {X : ι → C} (P : BiproData X) (p : ∀ i, S.pred (X i)) :
    h (S.block P p) = ∑ i, h (p i) :=
  S.block_additive P p h.val h.bot h.grade_split


variable {S : PP Mat} (h : S.Height)

theorem cols (b) (p : S.pred a) :
    h (S.cols b p) = Fintype.card (Idx b) • h p :=
  (h.block_sum (byCol a b) (fun _ => p)).trans (by simp)

theorem rows (a) (q : S.pred b) :
    h (S.rows a q) = Fintype.card (Idx a) • h q :=
  (h.block_sum (byRow a b) (fun _ => q)).trans (by simp)

end RawPP.Height

namespace SpMap

theorem sp_block {C : Ac} {S T : PP C} (o : SpMap S.toRawPP T.toRawPP) {ι : Type*} [Fintype ι]
    {X : ι → C} (P : BiproData X) (p : ∀ i, S.pred (X i)) :
    o.sp (S.block P p) = T.block P (fun i => o.sp (p i)) := by
  apply le_antisymm
  · rw [T.le_block]
    exact fun i => o.inc _ (S.map_proj_block_le ..)
  · rw [T.block_le]
    exact fun i => o.inc _ (S.map_incl_le_block P p i)

variable {S T : PP Mat} (o : SpMap S.toRawPP T.toRawPP)

@[simp] theorem sp_cols (b) (p : S.pred a) :
    o.sp (S.cols b p) = T.cols b (o.sp p) :=
  o.sp_block (byCol a b) (fun _ => p)

@[simp] theorem sp_rows (a) (q : S.pred b) :
    o.sp (S.rows a q) = T.rows a (o.sp q) :=
  o.sp_block (byRow a b) (fun _ => q)


theorem sp_rect_le (p : S.pred a) (q : S.pred b) :
    o.sp (S.rect p q) ≤ T.rect (o.sp p) (o.sp q) := by
  simpa [RawPP.rect] using o.sp_inf_le (S.cols b p) (S.rows a q)

theorem le_sp_corect (p : S.pred a) (q : S.pred b) :
    T.corect (o.sp p) (o.sp q) ≤ o.sp (S.corect p q) := by
  simpa [RawPP.corect] using o.le_sp_sup (S.cols b p) (S.rows a q)

end SpMap

namespace RankPP.Window

variable {R : Type} [CommRing R] [LinearOrder R]

theorem bonus_zero_iff_rect {S : RankPP Mat R} (W : S.Window)
    (p : S.pred a) (q : S.pred b) :
    W.bonus (S.cols b p) (S.rows a q) = 0 ↔
      W.sp (S.rect p q) = W.dst.rect (W.sp p) (W.sp q) := by
  simp [W.bonus_zero_iff_inf, RawPP.rect]

theorem bonus_zero_iff_corect {S : RankPP Mat R} (W : S.Window)
    (p : S.pred a) (q : S.pred b) :
    W.bonus (S.cols b p) (S.rows a q) = 0 ↔
      W.sp (S.corect p q) = W.dst.corect (W.sp p) (W.sp q) := by
  simp [W.bonus_zero_iff_sup, RawPP.corect]


theorem Rect.corect {S : RawSpace R} {W : S.Window} (h : W.Rect)
    (p : S.pred a) (q : S.pred b) (hpq : Apart p q) :
    W.sp (S.corect p q) = W.dst.corect (W.sp p) (W.sp q) := by
  rw [← W.bonus_zero_iff_corect, W.bonus_zero_iff_rect]
  exact h p q hpq

end RankPP.Window
end OAI.NumberTheory.Langlands
