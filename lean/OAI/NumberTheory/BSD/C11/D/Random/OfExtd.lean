module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic

/-! A constructor of degrees taking extended-real values directly. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {L : Type*} [RankLat L] (d : L → WithBot ℝ)

lemma coe_unbot_zero {a : WithBot ℝ} (ha : a ≠ ⊥) : ↑(a.unbotD 0) = a := by
  lift a to ℝ using ha
  rfl

/-- A constructor: taking a degree as a function valued in `WithBot ℝ`. -/
def ofExtd (hb : d ⊥ = 0) (ht : d ⊤ ≠ ⊥)
    (hs : ∀ x y, d x + d y ≤ d (x ⊓ y) + d (x ⊔ y))
    (hc : ∃ c : ℝ, ∀ x, d x ≤ ↑c) : Degree L where
  reg x := d x ≠ ⊥
  d x := (d x).unbotD 0
  reg_bot := hb.symm ▸ WithBot.zero_ne_bot
  reg_top := ht
  reg_inf hx hy := (WithBot.add_ne_bot.mp
    (ne_bot_of_le_ne_bot (WithBot.add_ne_bot.mpr ⟨hx, hy⟩) (hs _ _))).1
  reg_sup hx hy := (WithBot.add_ne_bot.mp
    (ne_bot_of_le_ne_bot (WithBot.add_ne_bot.mpr ⟨hx, hy⟩) (hs _ _))).2
  d_bot := by rw [hb, WithBot.unbotD_zero]
  supermod {x y} hx hy := by
    rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add,
      coe_unbot_zero hx, coe_unbot_zero hy]
    exact (hs x y).trans (add_le_add (WithBot.le_coe_unbotD ..) (WithBot.le_coe_unbotD ..))
  bdd := by
    obtain ⟨c,h⟩ := hc
    refine ⟨c, fun x hx => ?_⟩
    rw [← WithBot.coe_le_coe, coe_unbot_zero hx]
    exact h x
  d_eq_zero {x} hx := by rw [not_ne_iff.mp hx, WithBot.unbotD_bot]

@[simp] lemma reg_ofExtd (hb ht hs hc) (x : L) :
    (ofExtd d hb ht hs hc).reg x ↔ d x ≠ ⊥ := Iff.rfl

@[simp] lemma d_ofExtd (hb ht hs hc) (x : L) :
    (ofExtd d hb ht hs hc).d x = (d x).unbotD 0 := rfl

@[simp] lemma extd_ofExtd (hb ht hs hc) :
    (ofExtd d hb ht hs hc).extd = d := by
  ext x
  by_cases h : d x ≠ ⊥
  · rw [extd_eq _ h, d_ofExtd, coe_unbot_zero h]
  · rw [extd_not _ h, not_ne_iff.mp h]

end OAI.NumberTheory.BSD.Degree
