module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import Mathlib.Tactic.LinearCombination

/-!
# Quota excess lemmas

With primal kernel orientation the excess is an upper call on the
slope variable.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Filter Sheet OAI.NumberTheory.HeckeWeil.AR

/-- Slope inputs to the excess API. -/
class Quota : Prop where
  bound {W : Coh} [W.Core] {A X T c} :
    W.Reg A X →
      (excess A T X ≤ c ↔ ∀ D, W.Reg A D → X ≤ D →
        W.qdeg A X - W.qdeg A D - T * (len D - len X) ≤ c)
  tensor {W : Coh} [W.Core] {A B X Y} :
    W.Reg A X → W.Reg B Y → ∀ u v,
    excess (A*B) (u+v) ((W.η.ob A).qprod X (W.η.ob B) Y) ≤
      (W.η.ob B).codim Y * excess A u X + (W.η.ob A).codim X * excess B v Y

variable {W : Coh} [W.Core] [Quota] {A B : W.C.Ob} {X Y D : W.G.Cut} {T : ℝ}

theorem le_excess (hx : W.Reg A X) (hd : W.Reg A D) (h : X ≤ D) (T : ℝ) :
    W.qdeg A X - W.qdeg A D - T * (len D - len X) ≤ excess A T X :=
  (Quota.bound hx).mp le_rfl D hd h

theorem excess_nonneg (hx : W.Reg A X) (T : ℝ) : 0 ≤ excess A T X := by
  simpa using le_excess hx hx le_rfl T

theorem excess_anti (hx : W.Reg A X) {u v : ℝ} (huv : u ≤ v) :
    excess A v X ≤ excess A u X :=
  (Quota.bound hx).mpr fun _ hd h =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right huv
      (sub_nonneg.mpr (len_mono h))) _).trans (le_excess hx hd h u)

theorem excess_full (ha : W.Bundle A) (T : ℝ) :
    excess A T (W.η.ob A).full = 0 := by
  refine le_antisymm ((Quota.bound ha.reg_full).mpr ?_) (excess_nonneg ha.reg_full T)
  intro D hd h
  simp [hd.le.antisymm h]

/-- Bound the increment by testing only on an interval. -/
theorem excess_incr (hx : W.Reg A X) (hy : W.Reg A Y) (h : X ≤ Y) {c}
    (htest : ∀ D, W.Reg A D → X ≤ D → D ≤ Y →
      W.qdeg A X - W.qdeg A D - T * (len D - len X) ≤ c) :
    excess A T X - excess A T Y ≤ c := by
  refine sub_le_iff_le_add.mpr ((Quota.bound hx).mpr ?_)
  intro D hd hl
  have h₁ := htest (Y ⊓ D) (hy.inf hd) (le_inf h hl) inf_le_left
  have h₂ := le_excess hy (hy.sup hd) le_sup_left T
  unfold Coh.qdeg at *
  linear_combination h₁ + h₂ + W.supermod hy hd + T * len_val Y D

theorem excess_inf (hx : W.Reg A X) (hy : W.Reg A Y) (T : ℝ) :
    excess A T (X ⊓ Y) ≤ excess A T X + excess A T Y := by
  refine sub_le_iff_le_add.mp (excess_incr (hx.inf hy) hy inf_le_right ?_)
  intro D hd hl hu
  have hc := le_excess hx (hx.sup hd) le_sup_left T
  have hi := W.supermod hx hd
  have hv := len_val X D
  have he : X ⊓ D = X ⊓ Y :=
    le_antisymm (inf_le_inf le_rfl hu) (le_inf inf_le_left hl)
  rw [he] at hi hv
  unfold Coh.qdeg at *
  linear_combination hc + hi + T * hv

theorem excess_comap (ha : W.Bundle A) (hy : W.Reg B Y)
    {f : W.C.Arr} (hf : f :ₒ A ⟶ B) (T : ℝ) :
    excess A T ((W.η.arr f).comap Y) ≤ excess B T Y := by
  refine (Quota.bound (hy.comap ha hf)).mpr ?_
  intro D hd h
  have hc := le_excess hy (hy.sup (hd.map hy.bundle hf)) le_sup_left T
  have hi := W.map_supermod hf hd hy
  rw [inf_of_le_right h] at hi
  have hv := (W.η.arr f).gap_map (show D ≤ _ by simpa [hf.src] using hd.le) Y
  rw [gap_eq_sup, sup_comm, gap_eq, inf_of_le_right h] at hv
  unfold Coh.qdeg at *
  linear_combination hc + hi + T * hv

open Topology

variable {E : Curve} {m : Move E} {c d : ℝ}

theorem Light.comap {Y : ℕ → W.G.Cut} (h : Light B c m Y)
    (ha : W.Bundle A) (hy : ∀ n, W.Reg B (Y n))
    {f : W.C.Arr} (hf : f :ₒ A ⟶ B) :
    Light A c m (fun n => (W.η.arr f).comap (Y n)) := by
  -- height nonnegative
  have nn n : 0 ≤ m.height n := by unfold Move.height; have := E.seed_pos; positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => div_nonneg (excess_nonneg ((hy n).comap ha hf) _) (nn n))
    (fun n => div_le_div_of_nonneg_right (excess_comap ha (hy n) hf _) (nn n))

theorem Light.tensor {X Y : ℕ → W.G.Cut}
    (h : Light A c m X) (k : Light B d m Y)
    (hx : ∀ n, W.Reg A (X n)) (hy : ∀ n, W.Reg B (Y n))
    (hreg : ∀ n, W.Reg (A*B) ((W.η.ob A).qprod (X n) (W.η.ob B) (Y n))) :
    Light (A*B) (c+d) m (fun n => (W.η.ob A).qprod (X n) (W.η.ob B) (Y n)) := by
  have nn n : 0 ≤ m.height n := by unfold Move.height; have := E.seed_pos; positivity
  unfold Light at *
  have hi := (h.const_mul (W.r B)).add (k.const_mul (W.r A))
  rw [mul_zero, mul_zero, add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun n => div_nonneg (excess_nonneg (hreg n) _) (nn n)) ?_
  intro n
  dsimp only
  rw [add_mul, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right
    ((Quota.tensor (hx n) (hy n) _ _).trans ?_) (nn n)
  exact add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_self _ (Y n).len_nonneg)
      (excess_nonneg (hx n) _))
    (mul_le_mul_of_nonneg_right (sub_le_self _ (X n).len_nonneg)
      (excess_nonneg (hy n) _))

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
