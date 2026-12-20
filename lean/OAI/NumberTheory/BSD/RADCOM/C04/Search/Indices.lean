module
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Iterated choice of scales (and size index innermost) for common restriction. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Find

open Filter

/-- Ordered ultrafilter for the `D` scale indices. Axis zero is *outermost*. -/
noncomputable def axisUF : (D : ℕ) → Ultrafilter (Fin D → ℕ)
  | 0 => pure (fun _ => 0)
  | D + 1 => (axisUF D).bind fun j => (hyperfilter ℕ).map fun k => Fin.snoc j k

variable {D : ℕ}

lemma eventually_axisUF_zero {p : (Fin 0 → ℕ) → Prop} :
    (∀ᶠ j in (axisUF 0).toFilter, p j) ↔ p (fun _ => 0) := by
  rw [axisUF]
  rfl

lemma eventually_axisUF_succ {p : (Fin (D + 1) → ℕ) → Prop} :
    (∀ᶠ j in (axisUF (D + 1)).toFilter, p j) ↔ ∀ᶠ j in (axisUF D).toFilter, ∀ᶠ k in hyperfilter ℕ, p (Fin.snoc j k) := by
  rw [axisUF]
  rfl

lemma eventually_axisUF_ge (a : ℕ) :
    ∀ᶠ j in (axisUF D).toFilter, ∀ i, a ≤ j i := by
  induction D with
  | zero => exact eventually_axisUF_zero.mpr fun i => Fin.elim0 i
  | succ D ih =>
    apply eventually_axisUF_succ.mpr
    filter_upwards [ih] with j hj
    apply ((eventually_ge_atTop a).filter_mono Nat.hyperfilter_le_atTop).mono
    intro k hk i
    induction i using Fin.lastCases <;> simp [hj, hk]

/-- Axis scales chosen first; size index sent to infinity inside, at *fixed* scales. -/
noncomputable def findUF (D : ℕ) : Ultrafilter ((Fin D → ℕ) × ℕ) :=
  (axisUF D).bind fun j => (hyperfilter ℕ).map (Prod.mk j)

variable {p : (Fin D → ℕ) × ℕ → Prop}

lemma eventually_findUF :
    (∀ᶠ x in (findUF D).toFilter, p x) ↔ ∀ᶠ j in axisUF D, ∀ᶠ n in hyperfilter ℕ, p (j, n) :=
  Iff.rfl

lemma eventually_findUF_of_forall (h : ∀ j, ∀ᶠ n in atTop, p (j, n)) :
    ∀ᶠ x in (findUF D).toFilter, p x :=
  eventually_findUF.mpr (Eventually.of_forall fun j => (h j).filter_mono Nat.hyperfilter_le_atTop)

lemma eventually_findUF_of_pos (h : ∀ j : Fin D → ℕ, (∀ i, 0 < j i) → ∀ᶠ n in atTop, p (j, n)) :
    ∀ᶠ x in (findUF D).toFilter, p x := by
  apply eventually_findUF.mpr
  filter_upwards [eventually_axisUF_ge 1] with j hj
  exact (h j hj).filter_mono Nat.hyperfilter_le_atTop

lemma tendsto_snd_findUF_hyper :
    Tendsto Prod.snd (findUF D).toFilter (hyperfilter ℕ) := by
  intro s hs
  exact eventually_findUF.mpr (Eventually.of_forall fun _ => hs)

lemma tendsto_snd_findUF : Tendsto Prod.snd (findUF D).toFilter atTop :=
  tendsto_snd_findUF_hyper.mono_right Nat.hyperfilter_le_atTop

end OAI.NumberTheory.BSD.RADCOM.Find
