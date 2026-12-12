module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System
import OAI.NumberTheory.Transcendence.Groups.Group.Localization
import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-!
# LevelFour

Quarter-level condition rewritten as identity reduction.
In particular, preserved under all tensor constructions.

Credits as throughout (compare also the level arguments for iterated periods).
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open scoped Matrix.Norms.Elementwise

variable {H J : Hall}
variable {n r k : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  [Fintype k] [DecidableEq k]

namespace LevelFour

variable {V : ArithmeticSystem 2 H n}

lemma pull (h : LevelFour V) (f : Pass J H) : LevelFour (V.pull f) :=
  fun _ _ _ => h _ _ _

lemma norm (h : LevelFour V) (s t p) (i j : n) :
    ‖(V.tr s t p).val i j‖ ≤ 1 := by
  let b := (1 : Matrix n n ℚ_[2]) i j
  rw [← sub_add_cancel ((V.tr s t p).val i j) b]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact ((Matrix.norm_le_iff (by norm_num)).mp (h s t p) i j).trans (by norm_num)
  · simp only [b, one_apply]; split <;> simp

lemma integral (h : LevelFour V) : V.Integral := by
  intro s t p
  apply exists_GL_map _ Subtype.val_injective
  rintro (⟨(_|_),i,j⟩)
  · exact ⟨⟨_, h.norm s t p i j⟩, rfl⟩
  · have a := h.norm t s p.symm i j
    rw [V.tr_symm] at a
    exact ⟨⟨_, a⟩, rfl⟩

local notation "red" => GeneralLinearGroup.map (PadicInt.toZModPow 2)
local notation "inc" => GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])

private lemma conversion (g h : GL n ℤ_[2]) :
    red g = red h ↔ ‖(inc g).val - (inc h).val‖ ≤ 1/4 := by
  rw [Units.ext_iff, ← Matrix.ext_iff, Matrix.norm_le_iff (by norm_num)]
  refine forall₂_congr fun i j => ?_
  rw [show (1 : ℝ)/4 = ((2 : ℕ) : ℝ)⁻¹ ^ 2 by norm_num]
  exact PadicInt.toZModPow_eq_iff_norm 2 (g.val i j) (h.val i j)

lemma red_eq_one (g : GL n ℤ_[2]) :
    red g = 1 ↔ ‖(inc g).val - 1‖ ≤ 1/4 := by simpa using conversion g 1

lemma iff_red :
    LevelFour V ↔ ∀ s t p, ∃ g : GL n ℤ_[2],
      inc g = V.tr s t p ∧ red g = 1 := by
  constructor
  · intro h s t p
    obtain ⟨g,e⟩ := h.integral s t p
    refine ⟨g,e,(red_eq_one _).mpr ?_⟩
    rw [e]; exact h s t p
  · intro h s t p
    obtain ⟨g,e,f⟩ := h s t p
    rw [← e]
    exact (red_eq_one g).mp f

variable {W : ArithmeticSystem 2 H r}

lemma tool (f : Tool n r k) (h : LevelFour V) (h' : LevelFour W) : LevelFour (f.rod V W) := by
  apply iff_red.mpr
  intro s t p
  obtain ⟨v,hv,hv'⟩ := iff_red.mp h s t p
  obtain ⟨w,hw,hw'⟩ := iff_red.mp h' s t p
  exact ⟨f.mul (v,w), by rw [f.map, hv, hw]; rfl,
    by rw [f.map, hv', hw', Prod.mk_one_one, _root_.map_one]⟩

lemma sum (h : LevelFour V) (h' : LevelFour W) : LevelFour (V.sum W) :=
  tool .sum h h'

lemma tensor (h : LevelFour V) (h' : LevelFour W) : LevelFour (V.tensor W) :=
  tool .tensor h h'

lemma dual (h : LevelFour V) : LevelFour V.dual := tool .dual h h

lemma powers_zero : LevelFour (ArithmeticSystem.powers 2 H n 0) := by
  intro s t p
  rw [ArithmeticSystem.powers_tr, zpow_zero, _root_.map_one, Units.val_one, sub_self]
  simp

end LevelFour
end OAI.AlgebraicGeometry.ZilberPink.Period
