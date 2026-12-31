module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.Apart.TintCRT
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-! # Windows and unit-form action -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint

open scoped Ac
open Form

variable {R : Arith} (v : R.Place) {X : R.C} {a b : ℝ}

theorem line (ha : a ≤ 0) : v.path a ≤ 0 :=
  (v.path_mono ha).trans_eq v.path_zero

/-- The negative line for a window. -/
def bar (a b : ℝ) : R.UnitForm := v.path (-width a b)

theorem bar_le (a b) : bar v a b ≤ 0 :=
  line v (neg_nonpos.mpr (le_max_right _ _))

theorem bar_self (ha : a ≤ 0) : bar v a 0 = v.path a := by
  rw [bar, width, max_eq_left (sub_nonneg.mpr ha), zero_sub, neg_neg]

theorem range_step (h : a ≤ b) : (v.step a b).range = eclipse (bar v a b) ⊤ := by
  rw [(v.lineBundle b).eclipse_top (bar_le v a b), Bundle.dark,
    ← ((v.lineBundle b).shadow_reframe (v.lineBundle a) (.refl _) _ (v.map_step h)).2]
  congr 1
  rw [Form.reframe_refl, v.form_lineBundle, v.form_lineBundle, bar, width,
    max_eq_left (sub_nonneg.mpr h)]
  simpa using! v.path_add (-(b-a)) b


theorem ker_windowProj (a b) : (v.windowProj a b).ker = eclipse (bar v a b) ⊤ := by
  rw [v.ker_windowProj, Place.relation]
  split_ifs with h
  · exact range_step v h
  rw [bar, width, max_eq_right (sub_nonpos.mpr (not_le.mp h).le), neg_zero, v.path_zero]
  exact (zero_eclipse _).symm

theorem shift (c : R.UnitForm) (b : ℝ) (U : Sb X) :
    (v.shift b).sub (eclipse c U) = eclipse c ((v.shift b).sub U) := by
  simp_rw [Place.shift, ← Sb.tensor_top]
  exact (eclipse_tensor _ _ _).symm

theorem ker_proj (a b) (X : R.C) :
    (v.proj a b X).ker = (v.shift b).sub (eclipse (bar v a b) ⊤) := by
  refine ((R.rightExact_left X).sub_eq_ker_proj (v.relation a b)).symm.trans ?_
  rw [← v.ker_windowProj, ker_windowProj, ← Sb.top_tensor, ← eclipse_tensor',
    Sb.top_tensor_top, shift, AF.sub_top]

theorem reduce (a b) (U : Sb X) :
    (v.reduce a b).sub U = (v.proj a b X).push ((v.shift b).sub U) := by
  rw [AF.sub, AF.sub, ← Mor.range_seq, v.proj_nat, Mor.range_seq,
    (v.proj_epic a b _).range, Mor.push_top]

theorem pull_reduce (a b) (U : Sb X) :
    (v.proj a b X).pull ((v.reduce a b).sub U) =
      (v.shift b).sub (U ⊔ eclipse (bar v a b) ⊤) := by
  rw [reduce, Mor.pull_push, ker_proj, (v.shift_exact b).sub_sup]

theorem reduce_le (a b) (U V : Sb X) :
    (v.reduce a b).sub U ≤ (v.reduce a b).sub V ↔ U ≤ V ⊔ eclipse (bar v a b) ⊤ := by
  rw [reduce, Mor.push_le_iff, pull_reduce, (v.shift_faithful b).sub_le_sub]

private theorem zero_iff : IsZeroA X ↔ (⊤ : Sb X) ≤ ⊥ := by
  rw [IsZeroA.iff_elements]
  constructor
  · intro h x _
    exact h x
  · intro h x
    exact h (Sb.mem_top x)


theorem reduce_zero_iff (a b) (X : R.C) :
    IsZeroA (X ⊗ₒ v.window a b) ↔ eclipse (bar v a b) (⊤ : Sb X) = ⊤ := by
  change IsZeroA (v.reduce a b X) ↔ _
  rw [zero_iff, ← (v.reduce a b).sub_top (X := X),
    ← (v.reduce a b).sub_bot (X := X), reduce_le, bot_sup_eq, top_le_iff]

theorem reduce_eclipse (a b) (c : R.UnitForm) (U : Sb X) :
    (v.reduce a b).sub (eclipse c U) = eclipse c ((v.reduce a b).sub U) := by
  rw [reduce, shift, ← eclipse_push, ← reduce]

theorem apart_iff (w : R.Place) (a b c d) :
    IsZeroA (v.window a b ⊗ₒ w.window c d) ↔ Apart (bar v a b) (bar w c d) := by
  let i : IsoA (v.reduce a b R.unit.obj ⊗ₒ w.window c d) (v.window a b ⊗ₒ w.window c d) :=
    (tLUnit (v.window a b)).tensor (.refl _)
  trans IsZeroA (v.reduce a b R.unit.obj ⊗ₒ w.window c d)
  · exact ⟨(·.of_iso i), (·.of_iso i.symm)⟩
  rw [reduce_zero_iff, ← top_le_iff, ← AF.sub_top, ← reduce_eclipse,
      reduce_le, top_le_iff, unit, unit, Apart,
      R.unit.isLUB_iff_shadow (bar_le v a b) (bar_le w c d)
        (show (0 : R.UnitForm) ≤ R.unit.form from le_rfl),
      ← unit (0 : R.UnitForm), zero_eclipse, eq_comm, sup_comm]

theorem coprime_iff (w : R.Place) :
    v.Coprime w ↔ ∀ a b, a ≤ 0 → b ≤ 0 → Apart (v.path a) (w.path b) := by
  constructor
  · intro h a b ha hb
    rw [← bar_self v ha, ← bar_self w hb, ← apart_iff]
    exact h a 0 b 0
  · intro h a b c d
    rw [apart_iff]
    exact h _ _ (neg_nonpos.mpr (le_max_right _ _)) (neg_nonpos.mpr (le_max_right _ _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint
