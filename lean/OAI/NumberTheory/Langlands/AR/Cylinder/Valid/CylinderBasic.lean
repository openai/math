module

public import OAI.NumberTheory.Langlands.AR.Cylinder
public import OAI.NumberTheory.Langlands.AR.Basic
public import OAI.NumberTheory.Langlands.RankHom.RankHomMeet
import OAI.NumberTheory.Langlands.AR.Hom.HomBasic

/-!
# Right cylinder homomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Cylinder.Valid

variable {I : Type} {n : I → ℝ} {T R S : AR n} {P : T.C}
  {c : Cylinder P R S} (h : c.Valid)

def rightHom (X : R.C) : RankHom (Sb (T.gen P)) (Sb (S.gen (c.left.row X))) :=
  RankHom.ofMeet (c.right X) (h.right_inf X) _ (Length.nonneg _ _) (h.sb_right X)
    (by rw [Sb.rk_top, h.scales.gen_len, one_mul, Sb.rk_top, h.unit, mul_one])
    (by simp)

def rightWinHom (v : I) (X : R.C) (a b : ℝ) :
    RankHom (Sb (T.win v P a b)) (Sb (S.win v (c.left.row X) a b)) :=
  RankHom.ofMeet (c.rightWin v X) (h.rightWin_inf v X) _ (Length.nonneg _ _) (h.sb_rightWin v X)
    (by
      rw [Sb.rk_top, len_win, h.scales.gen_len, one_mul, Sb.rk_top, len_win, h.unit,
          mul_one, mul_comm])
    (by simp)

include h

theorem rightHom_apply (X) (U : Sb (T.gen P)) :
    (h.rightHom X) U = c.right X U := rfl

theorem right_mono (X) :
    Monotone (c.right X : Sb (T.gen P) → _) :=
  (h.rightHom X).monotone

theorem right_bot (X) : c.right X (⊥ : Sb (T.gen P)) = ⊥ :=
  (h.rightHom X).map_bot'

theorem right_top (X) : c.right X (⊤ : Sb (T.gen P)) = ⊤ :=
  (h.rightHom X).map_top'

theorem right_sup (X) (U V : Sb (T.gen P)) :
    c.right X (U ⊔ V) = c.right X U ⊔ c.right X V :=
  (h.rightHom X).map_sup' U V

theorem right_isCompl (X) {U V : Sb (T.gen P)} (huv : IsCompl U V) :
    IsCompl (c.right X U) (c.right X V) :=
  huv.map (h.rightHom X).toBoundedLatticeHom

theorem rightWinHom_apply (v X) {a b : ℝ} (U : Sb (T.win v P a b)) :
    (h.rightWinHom v X a b) U = c.rightWin v X U := rfl

theorem rightWin_mono (v X) {a b : ℝ} :
    Monotone (c.rightWin v X : Sb (T.win v P a b) → _) :=
  (h.rightWinHom v X a b).monotone

theorem rightWin_bot (v X) {a b : ℝ} : c.rightWin v X (⊥ : Sb (T.win v P a b)) = ⊥ :=
  (h.rightWinHom v X a b).map_bot'

theorem rightWin_top (v X) {a b : ℝ} : c.rightWin v X (⊤ : Sb (T.win v P a b)) = ⊤ :=
  (h.rightWinHom v X a b).map_top'

theorem rightWin_sup (v X) {a b : ℝ} (U V : Sb (T.win v P a b)) :
    c.rightWin v X (U ⊔ V) = c.rightWin v X U ⊔ c.rightWin v X V :=
  (h.rightWinHom v X a b).map_sup' U V

theorem rightWin_isCompl (v X) {a b : ℝ} {U V : Sb (T.win v P a b)} (huv : IsCompl U V) :
    IsCompl (c.rightWin v X U) (c.rightWin v X V) :=
  huv.map (h.rightWinHom v X a b).toBoundedLatticeHom

theorem d_right (hr : R.Flat) (hs : S.Flat) (X : R.C) {V} (hv : T.d P V = 0) :
    S.d _ (c.right X V) = 0 := by
  apply le_antisymm (hs.d_nonpos ..)
  simpa [hr.d_top] using h.d_rect (⊤ : Sb (R.gen X)) hv

end OAI.NumberTheory.Langlands.AR.Cylinder.Valid
