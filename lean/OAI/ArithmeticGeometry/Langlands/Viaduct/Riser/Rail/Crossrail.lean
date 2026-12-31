module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Riser.Packing
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.ScoreTensorSlice

/-!
# Two rails pack a rectangular interval
-/

public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Riser.Rail

open NumberTheory.Langlands

open scoped Ac

variable {W : Ac.{0}} [Tensor W] {S H : WireSys W} [S.Independent]

private theorem switch (S : WireSys W) [S.Independent] : S.ten.Interchange := by
  intro X X' Y f x y
  apply eq_of_le_of_rk_ge (S.ten.map_wr_rect_le f x y)
  let k := S.pre f ⊥
  have k1 : S.pre (f ▷ₐ Y) ⊥ = S.ten.cyl Y k := by simp [k, S.ten.cyl_pre]
  have k2 : S.ten.rect x y ⊓ S.pre (f ▷ₐ Y) ⊥ = S.ten.rect (x ⊓ k) y := by
    rw [k1, TensorPP.rect, TensorPP.rect, S.ten.cyl_inf, inf_right_comm]
  have h₁ : rk x = rk (x ⊓ k) + rk (S.map f x) := S.len.add ..
  have h₂ : rk (S.ten.rect x y) = rk (S.ten.rect (x ⊓ k) y) +
      rk (S.map (f ▷ₐ Y) (S.ten.rect x y)) := by rw [← k2]; exact S.len.add ..
  simp only [S.rk_rect] at h₂ ⊢
  exact le_of_eq (by linear_combination h₂ - rk y * h₁)

variable {X Y U V : W} {a b : S.pred X} {c d : S.pred Y} (r : Rail a b U) (s : Rail c d V)

def cross : Rail ((S.pair X Y).rect a d ⊔ (S.pair X Y).rect b c)
    ((S.pair X Y).rect b d) (U ⊗ₒ V) where
  u := (S.pair X Y).rect r.u s.u
  gap := by
    let p := S.pair X Y
    constructor
    · rw [inf_comm]
      apply bot_unique
      apply (inf_le_inf le_rfl
        (show p.rect a d ⊔ p.rect b c ≤ p.left a ⊔ p.right c from
          sup_le_sup inf_le_left inf_le_right)).trans
      rw [p.rect_inf_stripe, inf_comm _ a, inf_comm _ c, r.gap.sep, s.gap.sep,
        p.bot_rect, p.rect_bot, bot_sup_eq]
    · apply le_antisymm
      · exact sup_le (p.cell_le r.gap.lower s.gap.lower) (p.rect_mono r.gap.upper s.gap.upper)
      · have e : p.rect b d = p.rect a d ⊔ (p.rect r.u c ⊔ p.rect r.u s.u) := by
          rw [← p.rect_sup, s.gap.span, ← p.sup_rect, r.gap.span]
        rw [e, ← sup_assoc]
        exact sup_le_sup (sup_le_sup le_rfl (p.rect_mono r.gap.upper le_rfl)) le_rfl
  f := r.f ⊗ₐ s.f
  size := by rw [S.mass_tensor, r.size, s.size, IndepPair.rk_rect]
  onto := by
    rw [S.pair_rect, TensorPP.Interchange.map_rect (switch S), r.onto, s.onto]
    simp

private theorem cross_apply (x : RankIcc r.gap.lower) (y : RankIcc s.gap.lower) :
    (r.cross s).rankHom (((S.pair X Y).slice r.gap.lower s.gap.lower).rect x y) =
      (S.pair U V).rect (r.rankHom x) (s.rankHom y) := by
  symm
  apply eq_of_le_of_rk_ge
  · change S.ten.rect (S.map r.f (x.val ⊓ r.u)) (S.map s.f (y.val ⊓ s.u)) ≤
      S.map (r.f ⊗ₐ s.f) (((_ : RankIcc (r.cross s).gap.lower)).val ⊓ S.ten.rect r.u s.u)
    rw [← TensorPP.Interchange.map_rect (switch S), S.ten.rect_inf_inf,
        IndepPair.val_rect_slice]
    exact S.map_mono _ (inf_le_inf le_sup_left le_rfl)
  · simp only [IndepPair.rk_rect, RankHom.rk_apply]
    change 1 * (rk x * rk y) ≤ 1 * rk x * (1 * rk y)
    simp

theorem drop_tensor [S.Complete] (F : Score (S.pred X)) (G : Score (S.pred Y)) :
    (r.cross s).drop ((S.pair X Y).tensor F G) = (S.pair U V).tensor (r.drop F) (s.drop G) := by
  unfold drop
  rw [IndepPair.slice_tensor_cell _ _ _ r.gap.lower s.gap.lower]
  exact IndepPair.mapScore_tensor _ _ _ _ _ _ _ (r.cross_apply s)

theorem drop_rebase_tensor [H.Complete] [H.Independent] (i : S.Emb H)
    (F : Score (H.pred X)) (G : Score (H.pred Y)) :
    ((r.cross s).rebase i).drop ((H.pair X Y).tensor F G) =
      (H.pair U V).tensor ((r.rebase i).drop F) ((s.rebase i).drop G) := by
  rw [← drop_tensor]
  refine Score.ext (funext fun t => ?_)
  simp [ge, pack, cross, rebase]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Riser.Rail
