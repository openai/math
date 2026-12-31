module

public import OAI.NumberTheory.Langlands.Stock.Rectangle
public import OAI.NumberTheory.Langlands.Stock.Tandem

/-!
# Reading tandem rectangle kernels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open scoped Ac

variable {K : Ac} [Tensor K] {S : Store}
    (W : Stock K S) {X Y X' Y' : K}

lemma move_epi (m : S.Move) (f : W.arr X X') (h : f.Epic) :
    (W.stored.move m f).Epic := by
  rw [Mor.epic_iff_range]
  have e := (W.ctrl.run m).wireSb_push f ⊤
  rw [Mor.push_top, h.range, RawPP.Hom.wireSb_top, RawPP.Hom.wireSb_top, Mor.push_top] at e
  exact e.symm

lemma move_ker (m : S.Move) (f : W.arr X X') (h : W.ctrl.Supports ⊥ f.ker) :
    (W.stored.move m f).ker = f.ker := by
  have e := (W.ctrl.run m).wireSb_pull f ⊥
  rw [Mor.pull_bot, RawPP.Hom.wireSb_bot, Mor.pull_bot] at e
  refine e.symm.trans (Storage.Supports.fix h (m := m) ?_)
  intro t ht
  rw [le_bot_iff.mp ht, Store.act_bot, Store.act_bot]

lemma join_ker [W.Sound] (p : Stock.Tandem S)
    (f : W.arr X X') (g : W.arr Y Y') (ef : f.Epic)
    (hf : W.ctrl.Supports ⊥ f.ker) (hg : W.ctrl.Supports ⊥ g.ker) :
    (W.join p f g).ker = W.rect f.ker g.ker := by
  rw [Stock.join, W.ker_map _ _ (move_epi W _ f ef), move_ker W _ _ hf,
    move_ker W _ _ hg]
  rwa [move_ker W _ _ hg]
