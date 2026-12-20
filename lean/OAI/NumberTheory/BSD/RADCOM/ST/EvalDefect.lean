module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defect
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic

import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable [EvalTheory] {W : Coh} [W.Strict] {A B : W.C.Ob}
  {f : W.C.Arr} {X Y : W.G.Cut} (v : W.Place)
  (hf : f :ₒ A ⟶ B) (x : v.Dom A X) (y : v.Dom B Y)
include hf x y

public theorem integral_le_cutDefect {D : ℝ} (hD : 0 ≤ D)
    {g : v.Ev → ℝ} (ig : Integrable g v.law) (b : ∀ ω, g ω ≤ D)
    (van : ∀ ω, 0 < g ω →
      ω.len.gap ((v.redArr (g ω) f).map (v.spec (g ω) A X)) (v.spec (g ω) B Y) ≤ 0) :
    (∫ ω, g ω ∂v.law) * gap ((W.η.arr f).map X) Y ≤ v.cutDefect D f X Y / v.weight := by
  have z := (x.map y.bundle hf).sup y
  have le := v.cutDefect_sup_le hD hf x y
  have l := v.local_red hD B
  rw [v.cutDefect_eq_sup hD hf x y, sub_div,
    ← v.integral_len l (z.spec_le hD), ← v.integral_len l (le.trans (z.spec_le hD)),
    ← integral_mul_const]
  have i (U) : Integrable (fun ω : v.Ev => ω.len U) v.law :=
    (v.continuous_len U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (i _) (i _)]
  refine integral_mono (ig.mul_const _) ((i _).sub (i _)) (fun ω => ?_)
  dsimp only
  rw [← ω.len.gap_of_ge le]
  have lz := (ω.local_full l).of_le (z.spec_le hD)
  rcases le_or_gt (g ω) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (gap_nonneg ..)).trans (ω.len.gap_nonneg lz _)
  apply le_trans _ (ω.len.gap_map_le (v.down D (g ω) B) lz _)
  rw [z.down_spec h.le (b ω), Arr.map_sup, v.down_map_red_spec h.le (b ω) hf x,
    y.down_spec h.le (b ω), ω.len.gap_of_ge (v.cutDefect_sup_le h.le hf x y),
    ω.len_spec h.le z, gap_eq_sup, mul_sub, sub_le_sub_iff_left,
    ← ω.len_spec h.le y]
  have hl := ω.local_full (v.local_red h.le B)
  rw [← sub_nonpos, ← ω.len.gap_eq_sup (hl.of_le (by wt)) (hl.of_le (y.spec_le h.le))]
  exact van ω h

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
