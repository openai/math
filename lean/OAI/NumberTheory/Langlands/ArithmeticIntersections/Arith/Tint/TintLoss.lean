module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.Apart.TintCRT
public import Mathlib.Topology.Instances.Real.Lemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-! # Degree lost under a tint -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint

open scoped Ac Topology
open Form
open Filter

variable {R : Arith} {X Y : R.C} {a b : R.UnitForm}

/-- Degree lost to a negative unit form. -/
def loss (a : R.UnitForm) (X : R.C) :=
  R.deg X - R.deg (eclipse a (⊤ : Sb X)).obj

@[simp] theorem loss_zero (X : R.C) : loss 0 X = 0 := by simp [loss]

theorem Apart.loss (h : Apart a b) (X : R.C) : loss (a + b) X = loss a X + loss b X := by
  dsimp [Tint.loss]
  have d := R.deg_sup_add_deg_inf (eclipse a (⊤ : Sb X)) (eclipse b ⊤)
  rw [h.join, ← h.meet, R.deg_top] at d
  linarith

theorem loss_of_epic (a : R.UnitForm) {f : Mor X Y} (hf : f.Epic) :
    loss a Y = R.deg X - R.deg (eclipse a ⊤ ⊔ f.ker).obj := by
  rw [loss, ← Mor.pull_push, ← eclipse_push, Mor.push_top, hf.range, R.deg_pull_of_epic hf]
  have h := R.deg_pull_of_epic hf ⊤
  simp only [Mor.pull_top, R.deg_top] at h
  linarith


section
variable (X : R.C) [IsTorsion X]

theorem loss_nonneg (a : R.UnitForm) : 0 ≤ loss a X := by
  rw [loss, ← R.deg_quot]
  exact R.deg_nonneg _

theorem loss_le (a : R.UnitForm) : loss a X ≤ R.deg X :=
  sub_le_self _ (R.deg_nonneg _)

theorem loss_zero_iff (a : R.UnitForm) :
    loss a X = 0 ↔ eclipse a (⊤ : Sb X) = ⊤ := by
  rw [loss, sub_eq_zero]
  rcases (le_top : eclipse a (⊤ : Sb X) ≤ ⊤).eq_or_lt with h|h
  · simp [h]
  · have e := R.deg_strictMono h
    dsimp only at e
    rw [R.deg_top] at e
    exact iff_of_false e.ne' h.ne

/-- Unit lines wandering off have negligible impact on any fixed torsion. -/
theorem loss_tendsto {ι : Type*} (f : ι → R.UnitForm) (l : Filter ι)
    (h : ∀ᶠ i in l, ∀ᶠ j in l, Apart (f i) (f j)) :
    Tendsto (fun i => loss (f i) X) l (𝓝 0) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact tendsto_bot
  let S := {a | ∀ᶠ j in l, Apart a (f j)}
  have hs : S.Nonempty := by obtain ⟨i, hi⟩ := h.exists; exact ⟨f i, hi⟩
  let T := (loss · X) '' S
  have hb : BddAbove T := ⟨R.deg X, by rintro _ ⟨a, _, rfl⟩; exact loss_le X a⟩
  refine tendsto_order.2
    ⟨fun u hu => Eventually.of_forall fun i => hu.trans_le (loss_nonneg X _), ?_⟩
  intro ε he
  obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := exists_lt_of_lt_csSup (show T.Nonempty from hs.image _)
    (show sSup T - ε < _ from sub_lt_self _ he)
  change ∀ᶠ j in l, Apart a (f j) at ha
  filter_upwards [ha, h] with i hai hi
  have hg : a + f i ∈ S := (ha.and hi).mono fun _ k => (k.1.symm.add_right k.2.symm).symm
  have hle : loss (a + f i) X ≤ sSup T := le_csSup hb ⟨_, hg, rfl⟩
  rw [hai.loss] at hle
  linarith
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint
