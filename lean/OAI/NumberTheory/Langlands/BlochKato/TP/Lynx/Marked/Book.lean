module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Plain
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Marked.Sticker
public import OAI.NumberTheory.Langlands.Tensor.Law
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Marked.Flow
import OAI.NumberTheory.Langlands.Tensor.Tariff.Vec
import OAI.NumberTheory.Langlands.Tensor.Wlog
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Booking an unscored operator price

Represent operators on a positive-length object. Take sticker prices,
normalize, take logs. Use only scalar price law and the fact that a
full array of ones costs at most zero (here supplied as hypothesis).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price
open Tensor

variable {X I J : Type} {p : Tensor.Price X ℚ} {D : Room k (Set.univ : Set X)}

open scoped Ac

namespace Marked
variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [QLinear C]
variable {x y : X} {w : ℝ} (m : Marked C w D x y) (s : Seal p D)

open Peak

private lemma free (hp : p.Law .trivial)
    [Finite I] [Finite J] (x : X) (a : I → ℚ) (F : Format X J)
    (h : p.eval F (fun _ => 1) ≤ 0) :
    wexp (p.eval ((Format.single x).prod F) (fun z => a z.1)) ≤ 1 := by
  rw [← wexp_zero, wexp_le_wexp]
  have ha : Tariff.trivial.vec a ≤ 0 := by
    by_cases hz : a = 0
    · rw [hz, Tariff.vec_zero]
      exact bot_le
    · exact (Tariff.vec_trivial hz).le
  have H := hp.prod (Format.single x) F a (fun _ => 1)
  rw [hp.single] at H
  simp only [mul_one] at H
  rw [H]
  exact add_nonpos ha h

include m s
public theorem plain (hp : p.Law .trivial)
    (h : ∀ {I : Type} [Finite I] (F : Format X I),
      F.IsFull → p.eval F (fun _ => 1) ≤ 0)
    {A : Type} [Ring A] [Algebra ℚ A]
    {Z : C} (pos : 0 < len C Z) (ρ : A →+* Mor Z Z) :
    Nonempty (Plain x y p A) := by
  have base : 0 < len C Z ^ w := Real.rpow_pos_of_pos pos _
  refine ⟨{
    eval := fun F f => wlog (m.sticker s F.fmt (fun i => ρ (f i)) / len C Z ^ w)
    wire := ?_
    scalar_eq := ?_
    product := ?_ }⟩
  · intro I J F f G g δ R _ _ _ u
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    let := Fintype.ofFinite R
    apply monotone_wlog
    refine div_le_div_of_nonneg_right ?_ base.le
    exact (m.wire_le_mul s u ρ).trans (mul_le_of_le_one_right (m.sticker_nn ..)
      (free hp _ _ _ (h _ G.full)))
  · intro I _ F a
    let := Fintype.ofFinite I
    simp only [Peak.scalar, map_rat_smul, map_one]
    rw [m.scalar, show (1 : Mor Z Z) = aid Z from rfl, Length.rk_aid,
      mul_div_cancel_right₀ _ base.ne', wlog_wexp]
  · intro I J _ _ F G f a
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    simp only [times, map_rat_smul]
    rw [m.product s _ _ (fun i => ρ (f i)) a, mul_div_right_comm,
      wlog_mul (div_nonneg (m.sticker_nn ..) base.le) (wexp_nonneg _), wlog_wexp]

end Marked
end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
