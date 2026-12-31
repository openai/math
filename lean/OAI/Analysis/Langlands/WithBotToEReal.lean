module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Set.Finite.Lattice

/-! The inclusion of `WithBot ℝ` in `EReal`. -/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands

def wExtend : WithBot ℝ → EReal := WithBot.map WithTop.some

@[simp] theorem wExtend_bot : wExtend ⊥ = ⊥ := rfl
@[simp] theorem wExtend_coe (x : ℝ) : wExtend x = x := rfl
@[simp] theorem wExtend_zero : wExtend 0 = 0 := rfl

@[simp] theorem wExtend_add (x y : WithBot ℝ) :
    wExtend (x + y) = wExtend x + wExtend y := by
  cases x <;> cases y <;> simp [← WithBot.coe_add]

@[simp] theorem wExtend_ne_top (x) : wExtend x ≠ ⊤ := by cases x <;> simp

@[simp] theorem wExtend_lt_top (x) : wExtend x < ⊤ :=
  lt_top_iff_ne_top.mpr (wExtend_ne_top x)

theorem wExtend_strictMono : StrictMono wExtend := by
  intro x y; cases x <;> cases y <;> simp

@[gcongr] theorem wExtend_mono : Monotone wExtend :=
  wExtend_strictMono.monotone

@[simp] theorem wExtend_lt {x y} : wExtend x < wExtend y ↔ x < y :=
  wExtend_strictMono.lt_iff_lt

@[simp] theorem wExtend_le {x y} : wExtend x ≤ wExtend y ↔ x ≤ y :=
  wExtend_strictMono.le_iff_le

@[simp] theorem wExtend_inj {x y} : wExtend x = wExtend y ↔ x = y :=
  wExtend_strictMono.injective.eq_iff

theorem exists_wExtend {y : EReal} (h : y ≠ ⊤) : ∃ x, wExtend x = y := by
  induction y with
  | top => contradiction
  | bot => exact ⟨⊥, rfl⟩
  | coe x => exact ⟨x, rfl⟩

@[simp] theorem wExtend_eq_bot {x} : wExtend x = ⊥ ↔ x = ⊥ :=
  wExtend_inj (y := ⊥)

theorem wExtend_ciSup {ι : Sort*} (f : ι → WithBot ℝ) (h : BddAbove (Set.range f)) :
    wExtend (⨆ i, f i) = ⨆ i, wExtend (f i) := by
  refine le_antisymm ?_ (iSup_le fun i => wExtend_mono (le_ciSup h i))
  apply le_of_not_gt
  intro lt
  obtain ⟨x, hx⟩ := exists_wExtend (lt_of_lt_of_le lt le_top).ne
  rw [← hx, wExtend_lt] at lt
  exact lt.not_ge <| ciSup_le' fun i =>
    wExtend_le.mp (by rw [hx]; exact le_iSup (fun j => wExtend (f j)) i)

@[simp] theorem wExtend_iSup {ι : Sort*} [Finite ι] (f : ι → WithBot ℝ) :
    wExtend (⨆ i, f i) = ⨆ i, wExtend (f i) :=
  wExtend_ciSup _ (Set.finite_range _).bddAbove

end OAI.Analysis.Langlands
