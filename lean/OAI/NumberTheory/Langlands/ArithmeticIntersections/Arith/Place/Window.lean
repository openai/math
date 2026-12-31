module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Window basics

The sequences with `windowProj` (`proj`), window length.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Place

variable (v : Place R) {a b : ℝ}

@[simp] theorem rk_line (a : ℝ) : R.rk (v.line a) = 1 :=
  (R.rank_iso (v.lineBundle a).iso).trans R.rank_unit

@[simp] theorem deg_line (a : ℝ) : R.deg (v.line a) = v.weight * a := v.path_deg a

@[simp] theorem rk_shift (a : ℝ) (X : R.C) : R.rk (v.shift a X) = R.rk X := by
  simp [v.shift_obj]

@[simp] theorem deg_shift (a : ℝ) (X : R.C) :
    R.deg (v.shift a X) = R.deg X + R.rk X * (v.weight * a) := by
  rw [v.shift_obj, R.deg_tensor_right, rk_line, deg_line, mul_one, add_comm]

theorem step_monic (h : a ≤ b) : (v.step a b).Monic :=
  (R.η_monic_iff _).mp (v.isIso_generic_step h).monic

theorem windowProj_epic (a b : ℝ) : (v.windowProj a b).Epic := (v.relation a b).proj_epic

theorem ker_windowProj (a b : ℝ) : (v.windowProj a b).ker = v.relation a b :=
  (v.relation a b).ker_proj

theorem windowProj_short (h : a ≤ b) : ShortExactA (v.step a b) (v.windowProj a b) :=
  ⟨v.step_monic h, ExactA.iff_range.mpr (by rw [ker_windowProj, relation, ite_eq_left h]),
    v.windowProj_epic a b⟩

theorem window_isZero (h : b ≤ a) : IsZeroA (v.window a b) := by
  have e : (v.windowProj a b).ker = ⊤ := by
    rw [ker_windowProj, relation]
    rcases h.eq_or_lt with (rfl | h)
    · rw [ite_eq_left le_rfl, step_self, Mor.epic_iff_range.mp (Mor.IsIso.aid _).epic]
    rw [ite_eq_right h.not_ge]
  apply IsZeroA.iff_elements.mpr
  intro x
  obtain ⟨y, rfl⟩ := v.windowProj_epic a b x
  change y ∈ (v.windowProj a b).ker
  rw [e]
  exact Sb.mem_top y

instance (a b : ℝ) : IsTorsion (v.window a b) := by
  rcases le_total b a with h | h
  · exact IsTorsion.of_isZero (v.window_isZero h)
  · apply R.rk_eq_zero.mp
    simpa using (R.rk_exact (v.windowProj_short h)).symm

@[simp] theorem deg_window (a b : ℝ) :
    R.deg (v.window a b) = v.weight * width a b := by
  rcases le_total b a with h | h
  · rw [width, max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact R.deg_eq_zero_of (v.window_isZero h)
  · rw [width, max_eq_left (sub_nonneg.mpr h), mul_sub, ← v.deg_line, ← v.deg_line]
    exact eq_sub_of_add_eq' (R.deg_exact (v.windowProj_short h)).symm

theorem trans_monic (h : a ≤ b) (X : R.C) [IsBundle X] : (v.trans a b X).Monic :=
  (R.exact_left X).map_monic (v.step_monic h)

theorem reduce_obj (a b : ℝ) (X : R.C) :
    v.reduce a b X = X ⊗ₒ v.window a b := rfl

theorem reduce_map (a b : ℝ) {X Y : R.C} (f : Mor X Y) :
    (v.reduce a b).map f = f ▷ₐ v.window a b := rfl

theorem reduce_rightExact (a b : ℝ) : (v.reduce a b).RightExact :=
  R.rightExact_right _

@[simp] theorem deg_reduce (a b : ℝ) (X : R.C) [IsBundle X] :
    R.deg (v.reduce a b X) = v.weight * width a b * R.rk X := by
  rw [reduce_obj, R.deg_tensor, deg_window, IsTorsion.rk_eq (v.window ..),
    mul_zero, add_zero, mul_comm]

theorem proj_nat (a b : ℝ) {X Y : R.C} (f : Mor X Y) :
    (v.shift b).map f ≫ₐ v.proj a b Y = v.proj a b X ≫ₐ (v.reduce a b).map f :=
  (wr_seq_wl f _).trans (wl_seq_wr f _).symm

theorem proj_epic (a b : ℝ) (X : R.C) : (v.proj a b X).Epic :=
  (R.rightExact_left X).map_epic (v.windowProj_epic a b)

theorem proj_exact (h : a ≤ b) (X : R.C) : ExactA (v.trans a b X) (v.proj a b X) :=
  (R.rightExact_left X (v.windowProj_short h).exact (v.windowProj_epic a b)).1

theorem proj_short (h : a ≤ b) (X : R.C) [IsBundle X] :
    ShortExactA (v.trans a b X) (v.proj a b X) :=
  R.exact_left X (v.windowProj_short h)

theorem reduce_isZero (h : b ≤ a) (X : R.C) : IsZeroA (v.reduce a b X) :=
  (tLeft X).map_isZero (v.window_isZero h)

@[simp] theorem trans_proj (a b : ℝ) (X : R.C) :
    v.trans a b X ≫ₐ v.proj a b X = 0 :=
  (le_total a b).elim (fun h => (v.proj_exact h X).seq_eq_zero)
    (fun h => (v.reduce_isZero h X).eq_to _)

instance (a : ℝ) (X : R.C) [IsBundle X] : IsBundle (v.shift a X) := by
  rw [shift_obj]; infer_instance

instance (a : ℝ) (X : R.C) [IsTorsion X] : IsTorsion (v.shift a X) := by
  rw [shift_obj]; infer_instance

instance (a b : ℝ) (X : R.C) : IsTorsion (v.reduce a b X) := by
  rw [reduce_obj]; infer_instance

theorem killed_reduce (a b : ℝ) (X : R.C) : v.Killed (width a b) (v.reduce a b X) := by
  rcases le_total b a with h | h
  · exact v.killed_of_isZero (le_max_right _ _) (v.reduce_isZero h X)
  rw [width, max_eq_left (sub_nonneg.mpr h), v.killed_diff_iff h]
  apply ((v.shift_exact a).map_epic (v.proj_epic a b X)).cancel.mp
  rw [v.trans_nat, Mor.seq_zero]
  have e : v.trans a b (v.shift b X) =
      (v.shiftMul (add_comm b a) X).hom ≫ₐ
      (v.shiftMul (show a + b = _ from rfl) X).inv ≫ₐ
      (v.shift b).map (v.trans a b X) := by
    apply (v.shiftMul (show b + b = _ from rfl) X).hom_monic.cancel.mp
    rw [v.trans_shift (add_comm b a) rfl h, Mor.seq_assoc, Mor.seq_assoc, v.shift_trans rfl rfl h,
      IsoA.inv_hom_seq]
  rw [e, Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, trans_proj]
  simp

theorem killed_window (a b : ℝ) : v.Killed (width a b) (v.window a b) :=
  (v.killed_reduce a b (tUnit R.C)).of_epic (tLUnit (v.window a b)).hom_epic

theorem isLocal_reduce (a b : ℝ) (X : R.C) : v.IsLocal (v.reduce a b X) :=
  (v.killed_reduce a b X).isLocal

theorem isLocal_window (a b : ℝ) : v.IsLocal (v.window a b) :=
  (v.killed_window a b).isLocal

end Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
