module

public import OAI.NumberTheory.Langlands.ArrayMaps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobileSupports
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange
import Mathlib.Tactic.Ring

/-! The rectangle length identity on disjoint supports gives all the
expected linear algebra identities in each argument. We include the
dual theory for co-rectangles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace

open scoped Ac
open Mat

variable {R : Type} [CommRing R] [LinearOrder R]
  (S : RawSpace R) {a b c d : Mat}

private theorem eq_len {p q : S.pred a} (h : p ≤ q) (e : S.len p = S.len q) : p = q := by
  by_contra ne
  exact (S.strict (lt_of_le_of_ne h ne)).ne e

/-- Codimension. -/
def colen (p : S.pred a) : R := S.len (⊤ : S.pred a) - S.len p

private theorem eq_colen {p q : S.pred a} (h : q ≤ p) (e : S.colen p = S.colen q) : p = q :=
  (eq_len S h (by simpa [colen] using e.symm)).symm


theorem colen_add (f : Mor c a) (p : S.pred a) :
    S.colen p = S.colen (p ⊔ S.map f ⊤) + S.colen (S.pre f p) := by
  have e := S.len.exchange f ⊤ p
  rw [top_inf_eq, sup_comm] at e
  unfold colen
  rw [sub_add_sub_comm, add_comm (S.len (_ ⊔ _)), e]
  ring

theorem colen_inf_add_sup (p q : S.pred a) :
    S.colen (p ⊓ q) + S.colen (p ⊔ q) = S.colen p + S.colen q := by
  unfold colen
  rw [add_comm, sub_add_sub_comm, S.len.sup_add_inf, ← sub_add_sub_comm]

theorem colen_corect (p : S.pred a) (q : S.pred b) (h : Apart p q) :
    S.colen (S.corect p q) = S.colen p * S.colen q := by
  unfold colen
  have e := S.len.sup_add_inf (S.cols b p) (S.rows a q)
  change S.len (S.corect p q) + S.len (S.rect p q) = _ at e
  rw [← S.cols_top (a := a) (b := b), eq_sub_of_add_eq e, S.len_rect p q h, S.len.cols,
    S.len.cols, S.len.rows, S.len_top, S.len_top]
  simp only [nsmul_eq_mul]
  ring

variable (p p' : S.pred a) (q q' : S.pred b)


theorem sup_rect (h : Apart p q) (h' : Apart p' q) :
    S.rect (p ⊔ p') q = S.rect p q ⊔ S.rect p' q := by
  symm
  refine eq_len S ?_ ?_
  · exact sup_le (S.rect_mono le_sup_left le_rfl)
      (S.rect_mono le_sup_right le_rfl)
  have k := h.symm.prod (h').symm
  rw [eq_sub_of_add_eq (S.len.sup_add_inf ..), ← S.inf_rect,
    S.len_rect _ _ h, S.len_rect _ _ h', S.len_rect, S.len_rect,
    eq_sub_of_add_eq (S.len.sup_add_inf p p')]
  · ring
  all_goals exact (k.imp (by simp; intro g e e'; simp [e,e'])).symm

theorem rect_sup (h : Apart p q) (h' : Apart p q') :
    S.rect p (q ⊔ q') = S.rect p q ⊔ S.rect p q' := by
  symm
  refine eq_len S ?_ ?_
  · exact sup_le (S.rect_mono le_rfl le_sup_left)
      (S.rect_mono le_rfl le_sup_right)
  have k := h.prod h'
  rw [eq_sub_of_add_eq (S.len.sup_add_inf ..), ← S.rect_inf,
    S.len_rect _ _ h, S.len_rect _ _ h', S.len_rect, S.len_rect,
    eq_sub_of_add_eq (S.len.sup_add_inf q q')]
  · ring
  all_goals exact k.imp (by simp; intro g e e'; simp [e,e'])

theorem inf_corect (h : Apart p q) (h' : Apart p' q) :
    S.corect (p ⊓ p') q = S.corect p q ⊓ S.corect p' q := by
  symm
  refine eq_colen S ?_ ?_
  · exact le_inf (S.corect_mono inf_le_left le_rfl)
      (S.corect_mono inf_le_right le_rfl)
  have k := h.symm.prod (h').symm
  rw [eq_sub_of_add_eq (S.colen_inf_add_sup ..), ← S.sup_corect,
    S.colen_corect _ _ h, S.colen_corect _ _ h', S.colen_corect, S.colen_corect,
    eq_sub_of_add_eq (S.colen_inf_add_sup p p')]
  · ring
  all_goals exact (k.imp (by simp; intro g e e'; simp [e,e'])).symm

theorem corect_inf (h : Apart p q) (h' : Apart p q') :
    S.corect p (q ⊓ q') = S.corect p q ⊓ S.corect p q' := by
  symm
  refine eq_colen S ?_ ?_
  · exact le_inf (S.corect_mono le_rfl inf_le_left)
      (S.corect_mono le_rfl inf_le_right)
  have k := h.prod h'
  rw [eq_sub_of_add_eq (S.colen_inf_add_sup ..), ← S.corect_sup,
    S.colen_corect _ _ h, S.colen_corect _ _ h', S.colen_corect, S.colen_corect,
    eq_sub_of_add_eq (S.colen_inf_add_sup q q')]
  · ring
  all_goals exact k.imp (by simp; intro g e e'; simp [e,e'])


theorem map_rect_left (f : Mor a c) (p : S.pred a) (q : S.pred b) (h : Apart p q) :
    S.map (kron f (aid b)) (S.rect p q) = S.rect (S.map f p) q := by
  refine eq_len S ?_ ?_
  · simpa using S.map_rect_le f (aid b) p q
  rw [eq_sub_of_add_eq' (S.len.add ..).symm, S.len_rect p q h,
    ← S.cols_bot (a := c) (b := b), S.pre_cols,
    ← S.rect_top, ← S.rect_inf_inf, inf_top_eq, S.len_rect, S.len_rect,
    eq_sub_of_add_eq' (S.len.add f p).symm]
  · ring
  all_goals exact (h.symm.imp (fun g e => by simp [e])).symm

theorem map_rect_right (f : Mor b d) (p : S.pred a) (q : S.pred b) (h : Apart p q) :
    S.map (kron (aid a) f) (S.rect p q) = S.rect p (S.map f q) := by
  refine eq_len S ?_ ?_
  · simpa using S.map_rect_le (aid a) f p q
  rw [eq_sub_of_add_eq' (S.len.add ..).symm, S.len_rect p q h,
    ← S.rows_bot (a := d) (b := a), S.pre_rows,
    ← S.top_rect, ← S.rect_inf_inf, inf_top_eq, S.len_rect, S.len_rect,
    eq_sub_of_add_eq' (S.len.add f q).symm]
  · ring
  all_goals exact h.imp (fun g e => by simp [e])

theorem pre_corect_left (f : Mor c a) (p : S.pred a) (q : S.pred b) (h : Apart p q) :
    S.pre (kron f (aid b)) (S.corect p q) = S.corect (S.pre f p) q := by
  refine eq_colen S ?_ ?_
  · simpa using S.le_pre_corect f (aid b) p q
  rw [eq_sub_of_add_eq' (S.colen_add ..).symm, S.colen_corect p q h,
    ← S.cols_top (a := c) (b := b), S.map_cols,
    ← S.corect_bot, ← S.corect_sup_sup, sup_bot_eq, S.colen_corect, S.colen_corect,
    eq_sub_of_add_eq' (S.colen_add f p).symm]
  · ring
  all_goals exact (h.symm.imp (fun g e => by simp [e])).symm

theorem pre_corect_right (f : Mor d b) (p : S.pred a) (q : S.pred b) (h : Apart p q) :
    S.pre (kron (aid a) f) (S.corect p q) = S.corect p (S.pre f q) := by
  refine eq_colen S ?_ ?_
  · simpa using S.le_pre_corect (aid a) f p q
  rw [eq_sub_of_add_eq' (S.colen_add ..).symm, S.colen_corect p q h,
    ← S.rows_top (a := d) (b := a), S.map_rows,
    ← S.bot_corect, ← S.corect_sup_sup, sup_bot_eq, S.colen_corect, S.colen_corect,
    eq_sub_of_add_eq' (S.colen_add f q).symm]
  · ring
  all_goals exact h.imp (fun g e => by simp [e])


theorem map_rect (f : Mor a c) (g : Mor b d) (p : S.pred a) (q : S.pred b) (h : Apart p q) :
    S.map (kron f g) (S.rect p q) = S.rect (S.map f p) (S.map g q) := by
  have k : Apart p (S.map g q) := h.imp (fun σ e => by simp [e])
  rw [← S.map_rect_left _ _ _ k, ← S.map_rect_right _ _ _ h, ← S.map_seq,
    kron_seq, Mor.aid_seq, Mor.seq_aid]

theorem pre_corect (f : Mor c a) (g : Mor d b) (p : S.pred a) (q : S.pred b) (h : Apart p q) :
    S.pre (kron f g) (S.corect p q) = S.corect (S.pre f p) (S.pre g q) := by
  have k : Apart p (S.pre g q) := h.imp (fun σ e => by simp [e])
  rw [← S.pre_corect_left _ _ _ k, ← S.pre_corect_right _ _ _ h, ← S.pre_seq,
    kron_seq, Mor.aid_seq, Mor.seq_aid]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace
