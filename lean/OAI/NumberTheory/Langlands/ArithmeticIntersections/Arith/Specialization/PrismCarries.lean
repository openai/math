module

public import OAI.NumberTheory.Langlands.BTProduct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadDeficit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.PrismModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ClearRank

/-!
# Clear grids are carried by prism models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good] {A : R.Bundle}
    {a b : ℝ} {x y : A.Cut}

lemma zero_excess_iff_inf :
    s.excess a b A x y = 0 ↔ s.sp a b A (x ⊓ y) = s.sp a b A x ⊓ s.sp a b A y := by
  rw [excess, ← s.len_sp, sub_eq_zero]
  constructor
  · intro h
    apply eq_of_le_of_rk_ge ((s.sp_mono a b A).map_inf_le x y)
    exact (div_left_inj' v.weight_pos.ne' |>.mp h).le
  · intro h; rw [h]

lemma zero_excess_iff_sup :
    s.excess a b A x y = 0 ↔ s.sp a b A (x ⊔ y) = s.sp a b A x ⊔ s.sp a b A y := by
  rw [excess_eq, ← s.len_sp, sub_eq_zero]
  constructor
  · intro h
    symm
    apply eq_of_le_of_rk_ge ((s.sp_mono a b A).le_map_sup x y)
    exact (div_left_inj' v.weight_pos.ne' |>.mp h).le
  · intro h; rw [h]

variable [R.Coherent] [R.Excess]

lemma zero_excess_clear (h : A.Neutral) (hx : A.Clear x) (hy : A.Clear y) :
    s.excess a b A x y = 0 := by
  have hs : A.d (x ⊔ y) = 0 := h.isRankSub_clear.sup_mem hx hy
  have hi : A.d (x ⊓ y) = 0 := h.isRankSub_clear.inf_mem hx hy
  unfold Bundle.Clear at hx hy
  apply le_antisymm _ (s.excess_nonneg ..)
  refine nonpos_of_mul_nonpos_right ?_ v.weight_pos
  have h₁ : A.Rational x := Bundle.d_ne_bot.mp (by simp [hx])
  have h₂ : A.Rational y := Bundle.d_ne_bot.mp (by simp [hy])

  simpa [hx, hy, hs, hi] using sum_weight_mul_excess_le
    (v := fun _ : Unit => v) (fun _ _ h => (h (Subsingleton.elim ..)).elim)
    (fun _ => s) {()} (fun _ => a) (fun _ => b) h₁ h₂

variable {s} {len} {Z : Type} [Lattice Z] [Ranked Z] [BT Z]
    {o : Z} {P : Prism A.Cut o}

lemma PrismModel.rect_inf_clear (h : s.PrismModel len A P) (hn : A.Neutral)
    (hx : A.Clear x) (hy : A.Clear y) (w) :
    P.rect w (x ⊓ y) = P.rect w x ⊓ P.rect w y := by
  obtain ⟨f, _, hf⟩ := (h w).2
  dsimp only at hf
  rw [hf, hf x, hf y, s.zero_excess_iff_inf.mp (s.zero_excess_clear hn hx hy), map_inf]

lemma PrismModel.carries (h : s.PrismModel len A P) (hn : A.Neutral)
    {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω A.Cut}
    (hc : A.ClearGrid G) : P.Carries G where
  inter w _ _ h₁ h₂ := by rw [G.cut_inter h₁ h₂, h.rect_inf_clear hn (hc _ h₁) (hc _ h₂)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
