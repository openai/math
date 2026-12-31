module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Haberdash
public import OAI.NumberTheory.Langlands.RibbonAPI

/-!
# Prescribed exact ribbon rank normalization in the scalar fixed restriction theorem

Even though the method doesn't require it, one may insist on using a
given neutral ribbon for every normalization in the crops, achieving
the target rank *already at every stage*.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Geometry.Langlands
open Arith

variable {R : Arith} {X : Row R.B}

structure Satin (L : Ribbon R.B) (c : Crop X) (b : ℝ) : Prop where
  twist : c.tensor.bdl = L.bun (-Real.log (b / c.row.bdl.rank))
  rank : c.out.bdl.rank = b

def SatinLaw : Prop :=
  ∀ B : Base, ∀ [B.Valid], (∃ L : Ribbon B.R.B, L.Valid) ∧
    ∀ [HaveSun] [Fire] [RecognitionAPI.{0}]
      {D : Base} [D.R.Full] {r : Base.Relay dockU (fun _ => B) D},
      LiteralPower r →
      ∀ {o : OrdFrame} {T C} {N : Sky o.kit B.R}
        [N.Good] [N.Mirror] (P : Plate N T C) (G : GLift N) [G.Good]
        (k : ℕ) (m : o.Axes) (W : o.Width), 0 < m.ρ → 0 < W.w →
        ∀ ratio : ℝ, 0 < ratio →
        ∀ L : Ribbon B.R.B, L.Valid →
        ∃ A : Register P G r k m W, A.Valid ratio ∧ A.Dry ∧
          ∀ i, Satin L (A.c i) (ratio * (m.r (T.K k) * W.w))

lemma satinLaw [Ribbon.API] [HaberdashAPI] : SatinLaw := by
  intro B _
  constructor
  · obtain ⟨_,h⟩ := B.exists_ec
    exact h.ribbon
  intro _ _ _ D _ r literal o T C N _ _ P G _ k m W hm hw ratio hr L hL
  have : r.p.T.IsDense := by
    obtain ⟨_,_,_,h⟩ := literal
    rw [h]
    exact (inferInstance : D.R.IsDense)
  let τ (x : ℝ) := L.bun (-Real.log x)
  have hτ : Tailor τ := by
    intro x hx
    dsimp [τ]
    rw [hL.rank, neg_neg, Real.exp_log hx]
    exact ⟨hL.neutral _,le_rfl,le_add_of_nonneg_right zero_le_one⟩
  obtain ⟨A,hA,dry,t⟩ := (HaberdashAPI.mount P G k hm hw hr).2 D r τ hτ
  let b := ratio * (m.r (T.K k) * W.w)
  have hb : 0 < b := mul_pos hr (mul_pos (m.r_pos hm _) hw)
  refine ⟨A,hA,dry,fun i => ?_⟩
  have tag : Tagged (A.c i) τ b := by simpa only [Search.den, P.machine.mass] using t i
  refine ⟨tag,?_⟩
  have pos := (A.c i).row.rank_pos_bdl
  have : (A.c i).out.bdl.rank = (A.c i).row.bdl.rank * (A.c i).tensor.bdl.rank :=
    B.R.rank_tensor ..
  unfold Tagged at tag
  unfold τ at tag
  rw [this, tag, hL.rank, neg_neg, Real.exp_log (div_pos hb pos)]
  exact mul_div_cancel₀ b pos.ne'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
