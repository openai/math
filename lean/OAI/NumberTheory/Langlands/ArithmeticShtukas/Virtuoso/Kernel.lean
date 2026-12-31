module

public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.WireSys.Pull
import OAI.NumberTheory.Langlands.WireSys.Estimates
import Mathlib.Tactic.Linarith

/-!
# Flat kernel criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open scoped Ac

variable {C N : Ac} [Tensor C] [Tensor N] (S : WireSys C) {X Y : C}

theorem flat_kernel (q : Mor X Y) (epi : S.map q ⊤ = ⊤)
    (epiTensor : ∀ {Z} (U : S.pred Z),
      S.map (q ▷ₐ Z) (S.ten.lcyl X U) = S.ten.lcyl Y U) :
    S.Flat (S.pre q ⊥) := by
  have hn := S.rk_map_eq_sub q ⊤
  rw [epi, S.rk_top, S.rk_top, top_inf_eq] at hn
  intro Z U
  have hr := S.rk_map_eq_sub (q ▷ₐ Z) (S.ten.lcyl X U)
  rw [epiTensor, S.rk_lcyl, S.rk_lcyl, hn] at hr
  rw [TensorPP.rect, S.ten.cyl_pre, S.ten.cyl_bot, inf_comm]
  linarith

theorem flat_pull (F : TFun N C) {X : N} (x : S.pred (F X)) (h : S.Flat x) :
    (S.pull F).Flat (X := X) x := by
  intro Y y
  rw [S.pull_rect]
  exact (S.rk_map_hom _ _).trans (h y)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
