module

public import OAI.NumberTheory.BSD.C04.D.Triangle
import OAI.NumberTheory.BSD.C04.Herm.RankOne

/-!
# Tape rank calculations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

variable {pr : Set Nat.Primes}

section
variable {ι : Type} {u v w : Wall ι}

theorem TapeTriangle.ne_uv {A : Herm ι ℚ} (h : TapeTriangle A u v w) : u ≠ v := by
  rcases h with ⟨y, z, j, hne, _, _, rfl, hor⟩
  intro he
  have := congrArg (fun r => r.sq ℚ z z) he
  rcases hor with ⟨rfl, _⟩|⟨rfl, _⟩
  · simp [Col.sq_apply, Col.axis_of_ne hne.symm] at this
  · simp [Col.sq_apply, Col.pair_apply hne, Col.axis_of_ne hne.symm] at this

end

variable {ι : Type*}

section
variable {u v : Wall ι}

theorem TIndex.wall_sup (h : u ≠ v) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    TIndex.wall (pr := pr) u x ⊔ TIndex.wall v y = TIndex.wall u x + TIndex.wall v y := by
  apply Prod.ext
  · ext z
    simp only [Prod.fst_sup, Prod.fst_add, TIndex.wall_fst, Finsupp.sup_apply,
      Finsupp.add_apply]
    classical
    simp only [Finsupp.single_apply]
    rcases eq_or_ne u z with rfl|hne
    · simp [h.symm, hx]
    · rcases eq_or_ne v z with rfl|hne'
      · simp [hne, hy]
      · simp [hne, hne']
  · simp

theorem TIndex.wall_mono (r : Wall ι) :
    Monotone (TIndex.wall (pr := pr) r) := by
  intro x y h
  rw [← sub_nonneg, ← map_sub, TIndex.wall_nonneg]
  exact sub_nonneg.mpr h

end

section
variable [Finite ι]

lemma State.rank_nonneg (X : State ι) : 0 ≤ X.rank :=
  mul_nonneg (Rat.cast_nonneg.mpr (Herm.delta_nonneg X.1)) (le_max_right ..)

lemma State.Ok.rank_pos {X : State ι} (h : X.Ok) : 0 < X.rank :=
  mul_pos (Rat.cast_pos.mpr h.1.delta_pos) (h.2.trans_le (le_max_left ..))

lemma State.rank_mono : Monotone (State.rank (ι := ι)) := by
  intro _ _ h
  exact mul_le_mul (Rat.cast_le.mpr (Herm.delta_mono h.1)) (max_le_max h.2 le_rfl)
    (le_max_right ..) (Rat.cast_nonneg.mpr (Herm.delta_nonneg _))

private lemma clip_formula {x : ℝ} (hx : 0 < x) (t : ℝ) :
    max (x-t) 0 = x * (1 - min 1 (t / x)) := by
  rcases le_total x t with h | h
  · rw [min_eq_left ((one_le_div hx).mpr h), sub_self, mul_zero,
      max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right ((div_le_one hx).mpr h), mul_sub, mul_one,
      mul_div_cancel₀ _ hx.ne', max_eq_left (sub_nonneg.mpr h)]

lemma State.Ok.rank_scalar {X : State ι} (h : X.Ok) (t : ℝ) :
    X.rank - (X - (0, t)).rank = X.rank * min 1 (t / X.2) := by
  simp only [State.rank, Prod.fst_sub, sub_zero, Prod.snd_sub]
  rw [max_eq_left h.2.le, clip_formula h.2, ← mul_assoc, mul_sub]
  simp

end

namespace State.Ok

variable {J : Type} [Finite J] {X : State J}

lemma boxRank_pos (h : X.Ok) (B : Box) : 0 < X.boxRank B :=
  mul_pos (Rat.cast_pos.mpr h.1.delta_pos) B.m_pos

lemma span_pos (h : X.Ok) (v : Col J) : 0 < X.span v :=
  Rat.cast_pos.mpr (h.1.span_pos (v.vec_ne_zero ℚ))

lemma rank_wall (h : X.Ok) (v : Col J) (j : ℤ) (t : ℚ) :
    X.rank - (X - (t • (v.wall j).sq ℚ, 0)).rank =
      X.rank * min 1 ((t : ℝ) / X.span v) := by
  simp only [State.rank, State.span, Prod.fst_sub, Prod.snd_sub, sub_zero, Wall.sq_wall,
    Col.sq_eq]
  rw [h.1.delta_sub_outer (v.vec_ne_zero ℚ)]
  have hx := Rat.cast_pos (K := ℝ) |>.mpr (h.1.span_pos (v.vec_ne_zero ℚ))
  push_cast
  rw [clip_formula hx, ← mul_assoc, div_mul_cancel₀ _ hx.ne', mul_right_comm _ (1 - _),
    mul_sub]
  simp

end State.Ok

namespace GRW

lemma base_ok (b : GRW) : b.base.Ok :=
  ⟨Herm.pd_one.smul (Nat.cast_pos.mpr b.R_pos), Nat.cast_pos.mpr b.W_pos⟩

lemma rank_base (b : GRW) : b.base.rank = (b.R : ℝ)^b.g * b.W := by
  rw [State.rank, b.base_ok.1.delta, max_eq_left b.base_ok.2.le]
  simp [base, Herm.det_smul, Herm.det_one]

end GRW

end OAI.NumberTheory.BSD.C04
