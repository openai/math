module

public import OAI.NumberTheory.EllipticRank.IPC.Tile
public import OAI.NumberTheory.EllipticRank.IPC.DPI
public import OAI.NumberTheory.EllipticRank.IPC.Entropy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

lemma kernel_score (A : D.Press a false n) : A.score = A.b := rfl

variable {A : D.Press a img n} {T : D.Stage}

lemma other_tile {i j} (ne : j ≠ i) :
    A.tile j ≤ A.x.batch (blueprint a img) (Finset.univ.erase i) :=
  (A.read j).trans (A.x.in_batch (blueprint a img) (i := j) (by simp [ne]))

lemma moving {X : Exact E.Ω} {i : Fin n} {d : ℝ}
    (b : T.base A.x.box ≤ X) (thisTile : A.tile i d ≤ X)
    (others : ∀ j, j ≠ i → A.tile j ≤ X) :
    A.cut.freeze + (A.post T).slide (A.ticket i) d ≤ X := by
  refine Test.both ?_ (Test.both (Test.both ((T.y_base _).trans b) ?_) (Test.snd_le.trans thisTile))
  · change (∑ j, A.freeze j) ≤ X
    refine Test.sum_le.mpr (fun j _ => ?_)
    by_cases n : j = i
    · subst j; exact Test.fst_le.trans thisTile
    exact Test.fst_le.trans (others j n)
  refine Test.sum_le.mpr fun x m => ?_
  obtain ⟨m,r⟩ := Finset.mem_sdiff.mp m
  rcases Finset.mem_union.mp m with m|m
  · exact (in_tray m _).trans (Test.snd_le.trans b)
  obtain ⟨j,rfl⟩ := A.mem_iff.mp m
  exact Test.snd_le.trans (others j (by rintro rfl; simp at r))

namespace Fit

lemma proj (h : A.Fit T) (i) : T.τ.H T.foot (right (A.src i)) = A.b :=
  (h.model.proj a (A.x.nth i) (h.ith i)).symm

lemma image_score {B : D.Press a true n} (h : B.Fit T) (i : Fin n) :
    B.b ≤ B.score + (wr a + we a) := by
  rw [← h.proj i, score, h.model.cold _ _ (h.ith i)]
  refine ((B.x.nth i).light_lower a h.g (h.ith i)).trans (add_le_add ?_ le_rfl)
  refine ((h.g.toSafe.block_good _ (h.ith i)).bid.down ?_).cold
    ((B.x.nth i).light_good a h.g.toSafe (h.ith i) _ _)
  rw [Stage.block,add_assoc]
  exact add_le_add le_rfl (B.read i)

lemma pulse (h : A.Fit T) (i) {d} (n : |d| ≤ 1) :
    T.τ.Bid none (T.base (A.x.nth i).box + A.tile i d)
      (A.score + d * A.stamp.rate + 2 * we a) := by
  have r : |if img then (-1 : ℝ) else d| ≤ 1 := by split; norm_num; exact n
  have q : (if img then -1 else d) ≤ (if img then d else 1) := by
    split
    · exact (abs_le.mp n).1
    · exact (abs_le.mp n).2
  refine ((((A.x.nth i).light_good a h.g.toSafe (h.ith i) _ _).bid.mono
    ((A.x.nth i).light a h.g (h.ith i) r q)).down
      (by rw [add_assoc]; exact add_le_add le_rfl (A.tile_le i d))).mono ?_
  erw [h.proj i]
  cases img
  · rw [kernel_score]
    simp [stamp]
    linarith only [we_nn a]
  · simp [stamp]
    linarith only [h.image_score i]

lemma linear (h : A.Fit T) (i) : (A.post T).Linear (A.ticket i) := by
  intro d n
  have g := h.safe.slide (A.cut.mint T (A.mem i)) d
  have b := A.x.bid_erase (blueprint a img) h.model h.sub i (h.pulse i n) (A.tile_stamp i d)
  have b := b.mono (add_le_add (h.rest_price i) le_rfl)
  rw [A.step T] at g ⊢
  refine ((b.down ?_).peel_cold (s := 1) g).trans ?_
  · rw [Test.dil_one]
    exact moving Test.fst_le (by skim)
      (fun _ n => (other_tile n).trans (by skim))
  rw [h.charge]
  change _ ≤ d * A.stamp.rate + A.stamp.err
  pay [A.fines,we_nn a]

end Fit
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
