module
public import OAI.NumberTheory.BSD.MRP.Shear.Gauge
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.MRP.Shear.GroupInverse
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Preparing full-rank separators

Iterate an augmentation property to nearly separate, then use
a correction property to attain exact separation. This gives the
cheap inner inverse via the triangular estimate. Here we package
just the needed properties; geometrical implementations separate.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MRP.Shear
open ShaFiniteness

section
variable {C : Stage} [C.Tensor] {ι : Type} {B : Bank C ι}

/-- `t` separates the image of `x` from the kernel, at this pair,
to within this normalized rank defect. -/
noncomputable def defect (x t : B.End) (i j : ι) : ℝ :=
  ((x i j).rk - (x i j * t i j * x i j).rk) / (B.pair i j).vol

/-- Geometric separator inputs (for internal use). -/
structure Inputs (C : Stage) [C.Tensor] (ι : Type) : Prop where
  compose {B B' B'' : Bank C ι} (e : Enlarge B B') (f : Enlarge B' B'') (x : B.End) :
    (e.trans f).push x = f.push (e.push x)
  /-- Augment by a simple tensor (through a new enlargement). -/
  augment {B : Bank C ι} (x t : B.End) :
    ∃ (B' : Bank C ι) (e : Enlarge B B') (l : B'.EndL) (r : B'.EndR),
      ∀ i j, defect (e.push x) (e.push t + B'.inL l * B'.inR r) i j ≤
        defect x t i j - (defect x t i j)^2/2
  /-- Correct exactly at cost of the defect (through a new enlargement). -/
  correct {B : Bank C ι} (x t : B.End) :
    ∃ (B' : Bank C ι) (e : Enlarge B B') (s : B'.End),
      (∀ i j, (e.push x i j * s i j * e.push x i j).rk = (e.push x i j).rk) ∧
      (∀ i j, (s i j - e.push t i j).rk ≤ defect x t i j * (B'.pair i j).vol)

private theorem initial [C.TensorVol] (x t : B.End) (i j : ι) :
    defect x t i j ≤ 1 :=
  div_le_one_of_le₀
    ((sub_le_self _ (x i j * t i j * x i j).rk_nonneg).trans (x i j).rk_le_src)
    (B.pair_pos i j).le

private theorem decay {n d : ℝ} (hn : 0 ≤ n) (h : d ≤ 2/(n+2)) :
    d - d^2/2 ≤ 2/(n+1+2) := by
  let a := 2/(n+2)
  calc
    _ ≤ a - a^2/2 := by
      have ha : a ≤ 1 := div_le_one_of_le₀ (by cash) (by cash)
      cash only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-a-d by cash)]
    _ ≤ _ := by dsimp [a]; field_simp; cash

variable [C.TensorVol] [C.Strict] [C.TensorFlat] [DoublingRules]

private theorem approximate (H : Inputs C ι) (T : Toll C ι) (x : B.End) (n : ℕ) :
    ∃ (B' : Bank C ι) (e : Enlarge B B') (t : B'.End),
      (∀ i j, defect (e.push x) t i j ≤ 2/((n:ℝ)+2)) ∧ T.gauge t ≤ n * (32 * T.bit) := by
  induction n with
  | zero =>
    refine ⟨_, Enlarge.refl B, 0, fun i j => ?_, by simp [T.gauge_zero]⟩
    exact (initial _ _ _ _).trans (by norm_num)
  | succ n ih =>
    obtain ⟨B', e, t, hd, hg⟩ := ih
    obtain ⟨B'', f, l, r, hd'⟩ := H.augment (e.push x) t
    rw [Nat.cast_succ]
    refine ⟨_, e.trans f, f.push t + B''.inL l * B''.inR r, fun i j => ?_, ?_⟩
    · rw [H.compose]
      exact (hd' i j).trans (decay (by positivity) (hd i j))
    · refine (T.gauge_add _ _).trans ?_
      cash only [hg, T.gauge_push f t, T.gauge_mul (B''.inL l) (B''.inR r),
        T.gauge_inL l, T.gauge_inR r]

end

theorem inner [DoublingRules] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {C : Stage} [C.Tensor] [C.TensorVol] [C.Strict] [C.TensorFlat]
        {ι : Type} {B : Bank C ι} (_ : Inputs C ι) (T : Toll C ι) (x : B.End),
        T.bit ≤ δ → T.gauge x ≤ δ →
        ∃ (B' : Bank C ι) (e : Enlarge B B') (y : B'.End),
          e.push x * y * e.push x = e.push x ∧ T.gauge y ≤ ε := by
  obtain ⟨η, hη, hh⟩ := Toll.inner_of_separator hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2/(η/8)^2)
  have hn' : √(2/((n:ℝ)+2)) ≤ η/8 := by
    apply (Real.sqrt_le_sqrt _).trans (le_of_eq (Real.sqrt_sq (by positivity)))
    cash
  refine ⟨η / (1+64*n), by positivity, ?_⟩
  intro C _ _ _ _ ι B H T x hb hx
  obtain ⟨B', e, t, hd, hg⟩ := approximate H T x n
  obtain ⟨B'', f, s, hs, hr⟩ := H.correct (e.push x) t
  have hdiff : (s - f.push t).RankLE (2/((n:ℝ)+2)) := fun i j =>
    (hr i j).trans (mul_le_mul_of_nonneg_right (hd i j) (B''.pair i j).vol_nonneg)
  refine ⟨_, e.trans f, ?_⟩
  rw [H.compose]
  apply hh T _ s hs
  · rw [T.gauge_push, T.gauge_push]
    cash only [hx, hη]
  · have hs' := T.gauge_add (s - f.push t) (f.push t)
    rw [sub_add_cancel, T.gauge_push] at hs'
    cash only [hs', hn', hg, T.gauge_rank (by positivity) hdiff, hb, T.bit_nonneg]

end OAI.NumberTheory.BSD.MRP.Shear
