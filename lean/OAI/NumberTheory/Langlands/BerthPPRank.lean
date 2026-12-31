module

public import OAI.NumberTheory.Langlands.Fn
public import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal

/-!
Metric estimates and dimension formulas for relations.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {X Y Z V : C}

namespace RankPP

variable (S : RankPP C)

theorem dist_sup₂ (x x' y y' : S.pred X) :
    dist (x ⊔ y) (x' ⊔ y') ≤ dist x x' + dist y y' := by
  simp only [S.dist_eq]
  exact S.mono.dist_sup ..

theorem dist_inf₂ (x x' y y' : S.pred X) :
    dist (x ⊓ y) (x' ⊓ y') ≤ dist x x' + dist y y' := by
  simp only [S.dist_eq]
  exact S.mono.dist_inf ..

theorem gap_le_dist (x y : S.pred X) : gap x y ≤ dist x y := gap_le_rdist ..

section Two

variable (R R' : S.pred (bip X Y))

theorem dist_feed (f : Mor (bip X Y) V) (T T' : S.pred (bip V Z)) :
    dist (S.feed R f T) (S.feed R' f T') ≤ dist R R' + dist T T' :=
  (S.dist_inf₂ ..).trans (add_le_add (S.dist_pre ..) (S.dist_pre ..))

theorem dist_seq (T T' : S.pred (bip Y Z)) :
    dist (S.seq R T) (S.seq R' T') ≤ dist R R' + dist T T' :=
  (S.dist_map ..).trans (S.dist_feed R R' bip.snd T T')

theorem dist_plus (T T') :
    dist (S.plus R T) (S.plus R' T') ≤ dist R R' + dist T T' :=
  (S.dist_map ..).trans (S.dist_feed R R' bip.fst T T')

theorem dist_fat (p p') :
    dist (S.fat R p) (S.fat R' p') ≤ dist R R' + dist p p' :=
  (S.dist_sup₂ ..).trans (add_le_add le_rfl (S.dist_map ..))

theorem dist_rev : dist (S.rev R) (S.rev R') = dist R R' := by
  refine le_antisymm (S.dist_pre ..) ?_
  nth_rw 1 [← S.rev_rev R, ← S.rev_rev R']
  exact S.dist_pre ..

theorem gap_ran : gap (S.ran R) (S.ran R') ≤ gap R R' := S.gap_map ..
theorem gap_mulVal : gap (S.mulVal R) (S.mulVal R') ≤ gap R R' := S.gap_pre ..

end Two

theorem gap_image (R : S.pred (bip X Y)) (p q) :
    gap (S.image R p) (S.image R q) ≤ gap p q := by
  refine (S.gap_map ..).trans ?_
  rw [inf_comm R, inf_comm R]
  exact (S.mono.gap_inf_right ..).trans (S.gap_pre ..)

theorem rk_mulVal_add_dom (R : S.pred (bip X Y)) :
    rk (S.mulVal R) + rk (S.dom R) = rk R := S.len.mulVal_add_dom ..

theorem rk_ker_add_ran (R : S.pred (bip X Y)) :
    rk (S.ker R) + rk (S.ran R) = rk R := S.len.ker_add_ran ..

theorem rk_rev (R : S.pred (bip X Y)) :
    rk (S.rev R) = rk R := by
  rw [← S.rk_mulVal_add_dom, S.dom_rev, S.mulVal_rev, S.rk_ker_add_ran]

theorem gap_map_eq (f : Mor X Y) (p q) :
    gap (S.map f p) q = gap p (S.pre f q) := by
  exact le_antisymm
    ((gap_anti_right (S.map_pre_le f q) _).trans (S.gap_map ..))
    ((gap_mono_left (S.le_pre_map f p) _).trans (S.gap_pre ..))

theorem dom_feed (R : S.pred (bip X Y)) (f : Mor (bip X Y) V) (T : S.pred (bip V Z)) :
    S.dom (S.feed R f T) = R ⊓ S.pre f (S.dom T) := by
  simp [pp_chase]

theorem mulVal_feed (R : S.pred (bip X Y)) (f : Mor (bip X Y) V) (T : S.pred (bip V Z)) :
    S.mulVal (S.feed R f T) = S.mulVal T := by
  simp [pp_chase]

theorem rk_feed (R : S.pred (bip X Y)) (f : Mor (bip X Y) V) (T : S.pred (bip V Z)) :
    rk (S.feed R f T) =
      rk R - gap (S.map f R) (S.dom T) + rk (S.mulVal T) := by
  rw [← S.rk_mulVal_add_dom, S.dom_feed, S.mulVal_feed, S.gap_map_eq, gap,
    sub_sub_cancel, add_comm]

theorem isFn_of_dom_rk (R : S.pred (bip X Y)) (h : S.dom R = ⊤)
    (hh : rk R = rk (⊤ : S.pred X)) : S.IsFn R := by
  refine ⟨h, (eq_of_le_of_rk_ge bot_le ?_).symm⟩
  rw [← S.rk_mulVal_add_dom, h] at hh
  simpa using hh.le

end RankPP

namespace RawPP.IsFn

variable {S : RankPP C} {R : S.pred (bip X Y)} (h : S.IsFn R)

include h

theorem rk_rel : rk R = rk (⊤ : S.pred X) := by
  rw [← S.rk_mulVal_add_dom, h.1, h.2, S.rk_bot, zero_add]

theorem rk_fat (p) : rk (S.fat R p) = rk (⊤ : S.pred X) + rk p := by
  rw [← S.rk_mulVal_add_dom, S.mulVal_fat, S.dom_fat, h.1, h.2, bot_sup_eq, add_comm]

end RawPP.IsFn

end OAI.NumberTheory.Langlands
