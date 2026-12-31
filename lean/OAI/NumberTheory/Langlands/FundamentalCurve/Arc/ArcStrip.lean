module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelayRect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc
public import OAI.CategoryTheory.Langlands.SwapRight

import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange
import OAI.NumberTheory.Langlands.PP.IsoMore
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Stripping a splitting in a full packet

Version of `twist_strip` not using PP exactness. Assumes the zero-preimage
part of splitting on the packet itself (for us, from axis exactness).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open CategoryTheory.Langlands

open Slot _root_.MeasureTheory
open scoped Ac

variable {C : Ac.{0}} {X Y Z : C}

lemma split_rk {S : RankPP C} {β : Mor Y Z} {J K}
    (hs : Split S.toRawPP β J) (h : J ≤ K) :
    rk (S.pre β K) = rk K - rk J := by
  have h1 := S.len.exchange β ⊤ J
  have h2 := S.len.exchange β ⊤ K
  have e : S.map β ⊤ ⊔ J = ⊤ := (sup_comm ..).trans hs.fills
  rw [top_inf_eq,hs.ker,S.len.bot,e] at h1
  rw [top_inf_eq,eq_top_mono (sup_le_sup le_rfl h) e] at h2
  simp only [RankPP.rk_eq]
  linarith only [h1,h2]

lemma pre_rk_le {S : RankPP C} {β : Mor Y Z} {J K}
    (hs : S.pre β J = ⊥) (h : J ≤ K) :
    rk (S.pre β K) ≤ rk K - rk J := by
  have h1 := S.len.exchange β ⊤ J
  have h2 := S.len.exchange β ⊤ K
  rw [top_inf_eq,hs,S.len.bot] at h1
  rw [top_inf_eq] at h2
  have l := rk_mono (sup_le_sup (le_refl (S.map β ⊤)) h)
  simp only [RankPP.rk_eq] at l ⊢
  linarith only [h1,h2,l]

variable [Tensor C] {S : WireSys C} {T : NNReal → C} {Ω : Type}

def tw (j : Arc S T Ω) (w) (d) (x : S.pred (X ⊗ₒ Y)) :=
  S.map (tSwapRight _ _ _).hom (j.wCut w d x)

namespace Packet
variable {j : Arc S T Ω} [MeasurableSpace Ω] {μ : Measure Ω} {w} {d}
    (h : j.Packet μ w d)
include h

lemma tw_mono : Monotone (j.tw w d (X := X) (Y := Y)) :=
  fun _ _ l => S.map_mono _ (h.wCut_mono l)

lemma tw_rk (x : S.pred (X ⊗ₒ Y)) :
    rk (j.tw w d x) =
      j.mult * (∫ z, d z ∂μ) * rk x + rk (j.den w d (X ⊗ₒ Y)) := by
  rw [tw,S.rk_map_hom,h.rk_wCut]

lemma tw_lcyl (X) (z : S.pred Z) :
    j.tw w d (S.ten.lcyl X z) =
      S.pre (tAssoc _ _ _).hom (S.ten.lcyl X (S.map (tBraid _ _).hom (j.wCut w d z))) := by
  rw [← S.map_inv, ← S.map_hom_eq_iff, tw, ← S.map_seq, tSwapRight_assoc,
    S.map_seq,h.wCut_lcyl,S.ten.lcyl_map]

lemma wCut_iso (e : IsoA X Y) (x : S.pred X) :
    j.wCut w d (S.map e.hom x) = S.map (e.hom ▷ₐ T w) (j.wCut w d x) := by
  apply le_antisymm _ (h.wCut_inc _ le_rfl)
  rw [show e.hom ▷ₐ T w = ((tRight _).iso e).hom from rfl,
    S.map_hom ((tRight _).iso e), ← S.map_le_iff]
  exact h.wCut_inc e.inv (S.map_inv_hom e x).le

lemma tw_cyl (x : S.pred X) (Y) :
    j.tw w d (S.ten.cyl Y x) = S.ten.cyl Y (j.wCut w d x) := by
  rw [tw,tSwapRight_hom,S.map_seq,← h.wCut_iso,S.map_seq]
  change S.map _ (S.map _ (j.wCut _ _ (S.ten.lcyl _ _))) = _
  rw [h.wCut_lcyl,S.ten.braid_lcyl]

lemma strip [S.Independent] {β : Mor Y Z} {z : S.pred Z}
    (hs : Split S.toRawPP β z)
    (hk : S.pre (T w ◁ₐ β) (S.map (tBraid _ _).hom (j.wCut w d z)) = ⊥)
    (x : S.pred X) :
    S.pre ((X ⊗ₒ T w) ◁ₐ β)
        (S.pre (tAssoc _ _ _).hom (S.ten.lcyl X (S.map (tBraid _ _).hom (j.wCut w d z))) ⊔
          S.ten.cyl Z (j.wCut w d x)) =
      S.ten.cyl Y (j.wCut w d x) := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [← S.map_le_iff]
    exact le_sup_of_le_right ((S.ten.map_cyl_le _ _ _).trans (by rw [S.map_aid]))
  · rw [← h.tw_lcyl, ← h.tw_cyl, ← h.tw_cyl]
    have k : S.pre ((X ⊗ₒ T w) ◁ₐ β) (j.tw w d (S.ten.lcyl X z)) = ⊥ := by
      rw [h.tw_lcyl,← S.pre_seq,← tMap_aid, tAssoc_nat,S.pre_seq,
        ← S.ten.lcyl_pre,hk,S.ten.lcyl_bot,S.pre_hom_bot]
    have r := split_rk (hs.lcyl S.ten X)
      (le_sup_left (b := S.ten.cyl Z x))
    rw [hs.strip x] at r
    apply (pre_rk_le k le_sup_left).trans
    have l : _ ≤ j.tw w d (S.ten.lcyl X z ⊔ S.ten.cyl Z x) :=
      sup_le (h.tw_mono le_sup_left) (h.tw_mono le_sup_right)
    refine (sub_le_sub_right (rk_mono l) _).trans ?_
    rw [h.tw_rk,h.tw_rk,h.tw_rk,r]
    linarith only [S.rk_nonneg (j.den w d (X ⊗ₒ Y))]

end Packet
end OAI.NumberTheory.Langlands.FundamentalCurve.Arc
