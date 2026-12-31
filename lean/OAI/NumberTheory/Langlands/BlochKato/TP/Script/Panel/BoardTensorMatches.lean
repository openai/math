module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.BoardTensorValid
import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.PolesExtend
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.PigmentView
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Board consistency on subconfigurations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED Poles
open scoped Scalar

variable {α P V : Type} [AddCommGroup P] [Lattice P]
variable {C : Ac.{0}} [Abel C]

variable [Module ℝ P] [Poles P]
variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]
variable [Scalar C] [Measured C] [Tensor C] [TensorMeasured C] [TensorScalar C]

namespace Panel

open CategoryTheory.Langlands

variable (s : Shape) (e : s.pos ≃ α) (m : α → Panel C P V)
  {β : Type} (t : Shape) (d : t.pos ≃ β) (n : β → Panel C P V)
  {h : V → ℝ} (hn : ∀ k, (n k).Valid h)
  (i : α ↪ β) (hi : ∀ k, m k = n (i k))

include hn hi

theorem board_matches : (board s e m).Matches (board t d n) i := by
  have hmn : m = n ∘ i := funext hi
  subst m
  intro q
  let a := board s e (n ∘ i)
  let b := board t d n
  let j (p) := Function.extend i p q
  obtain ⟨S, v, hv⟩ := pigment_view d (fun k => (n k).grid) (fun k => (n k).ink) e i
    (q := q) (ℓ := j)
    (fun p k => (i.injective.extend_apply ..).symm)
    (fun p k hk => (Function.extend_apply' _ _ _ hk).symm)
  refine ⟨tRight S, ?_, Scalar.pres_tRight S, v, fun k l p => hv p k l⟩
  let p : α → P := fun _ => H P
  have ha : a.grid.Rect := board_rect s e _ (fun k => hn (i k))
  have hb : b.grid.Rect := board_rect t d n hn
  have hl : len C ((tRight S) (a.grid.obj p)) = len C (b.grid.obj (j p)) :=
    (len C).iso (v.frame p)
  have : Finite α := Finite.of_equiv _ e
  rw [(tRight_scales S).len_mul, ha.length, hb.length, show vol p = 1 from vol_const_H,
    mul_one] at hl
  exact hl ▸ tRight_scales S

theorem left_matches {T : C} (ht : len C T = 1) :
    (board s e m).Matches ((board t d n).left T) i :=
  (board_matches s e m t d n hn i hi).map (tLeft T)
    (ht ▸ tLeft_scales T) (Scalar.pres_tLeft T)

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
