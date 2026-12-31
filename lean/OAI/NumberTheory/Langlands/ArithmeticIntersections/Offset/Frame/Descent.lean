module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Frame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Koszul
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Descent from a good frame to a fitting frame
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

open scoped Ac
open Arith

variable {R : Arith}

namespace Frame

open Filter

variable {X Y Z : Frame R} {v : Bool → R.Place}
  {f f' : X.Fam Y} {g g' : Mor X.V.obj Y.V.obj}

theorem Good.descend (h : X.Good v) (k : Y.Fits) (hf : X.Natural Y f) :
    X.Maps Y f (X.descend Y f) := by
  apply maps_descend
  obtain ⟨a, ha, hx, hy, hx', hy', hs, hl, hn⟩ :=
    ((eventually_ge_atTop 0).and (h.same.and (k.same.and
      (h.swap.and (k.swap.and (h.step.and (h.leg.and hf))))))).exists
  have he : X.step false a (a+a) ≫ₐ f a ≫ₐ Y.leg true a =
      X.step true a (a+a) ≫ₐ f a ≫ₐ Y.leg false a := by
    rw [← Mor.seq_assoc, hn _ (le_add_of_nonneg_right ha),
      ← Mor.seq_assoc _ _ (Y.leg false a), hn _ (le_add_of_nonneg_right ha),
      Mor.seq_assoc, Mor.seq_assoc, hy']
  obtain ⟨d, hd, hd'⟩ := koszul_desc h.cp (hs _) (hs _) (hl _) (hl _) hx' he
  refine ⟨d, (eventually_ge_atTop a).mono fun b hb i => ?_⟩
  have eq : X.leg i a ≫ₐ d = f a ≫ₐ Y.leg i a := by cases i <;> assumption
  rw [← hx b hb, Mor.seq_assoc, eq, ← Mor.seq_assoc, hn b hb, Mor.seq_assoc, hy b hb]

theorem maps_id (X : Frame R) : X.Maps X (fun _ => aid _) (aid _) :=
  Eventually.of_forall fun a i => by simp

theorem Maps.seq {f₂ : Y.Fam Z} {g₂ : Mor Y.V.obj Z.V.obj}
    (h : X.Maps Y f g) (k : Y.Maps Z f₂ g₂) :
    X.Maps Z (fun a => f a ≫ₐ f₂ a) (g ≫ₐ g₂) := by
  filter_upwards [h, k] with a ha ka i
  rw [← Mor.seq_assoc, ha, Mor.seq_assoc, ka, Mor.seq_assoc]

theorem Good.eq (h : X.Good v) (hf : X.Maps Y f g) (hf' : X.Maps Y f' g')
    (he : ∀ᶠ a in atTop, f a = f' a) : g = g' := by
  obtain ⟨a, hl, h1, h2, h3⟩ := (h.leg.and (Eventually.and hf (Eventually.and hf' he))).exists
  apply sub_eq_zero.mp
  apply IsBundle.detect
  rw [AF.map_sub, sub_eq_zero, ← (hl false).generic.cancel_left,
    ← AF.map_seq, ← AF.map_seq, h1, h2, h3]

end Frame

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset
