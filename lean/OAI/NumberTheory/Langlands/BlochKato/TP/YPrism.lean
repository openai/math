module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.RadCore
import Mathlib.Tactic.Linarith

/-!
# Nesting triangles with different depth scales

Bookkeeping lemmas for Y5: two cuts combine into the base-score
triangle. Its depth scale can then be changed and a wall triangle wrapped
around the result.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Shape
variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]
  [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U] {B : Budget R U}
variable {X Y S : Shape B ℝ} {G : Type} [AddCommGroup G]

/-- Score-wise domination. -/
def Dominated (X Y : Shape B ℝ) : Prop :=
  ∀ I p t, X.level I p t ≤ Y.level I p t

omit [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
theorem Dominated.family_le (h : X.Dominated Y) (I C v) : X.family I C v ≤ Y.family I C v :=
  fun _ hx => ⟨hx.1, fun J l p t a b => h _ _ _ (hx.2 J l p t a b)⟩

omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
theorem Dominated.pulse_le (h : X.Dominated Y) (a t) :
    X.pulse G a t ≤ Y.pulse G a t :=
  Shape.pulse_le (h.family_le ..)


theorem Regular.dom_tri_left (hx : X.Regular) (hy : Y.Regular) :
    X.Dominated (X.triangle Y) := by
  intro I p t
  rw [triangle_level]
  apply le_tri
  · rw [hx.zero]; exact hx.le_wire ..
  · rw [hy.zero]; exact hx.le_wire ..
  · intro i j _ hj lt
    exact (hx.mono le_rfl le_rfl ((le_add_of_nonneg_right hj).trans lt.le)).trans le_sup_left

theorem Regular.dom_tri_right (hx : X.Regular) (hy : Y.Regular) :
    Y.Dominated (X.triangle Y) := by
  intro I p t
  rw [triangle_level, tri_comm]
  exact hy.dom_tri_left hx I p t

theorem Regular.dom_sharp (hx : X.Regular) : (sharp B).Dominated X := by
  intro I p t
  rcases le_or_gt t 0 with h|h
  · rw [hx.nonpos h]; exact le_of_eq (ite_eq_left h)
  · exact (show (sharp B).level I p t = ⊥ from ite_eq_right h.not_ge) ▸ bot_le

theorem Regular.triangle_sharp (hx : X.Regular) (hc : B.Closed) :
    X.triangle (sharp B) = X := by
  refine Shape.ext (funext fun I => funext fun p => funext fun t =>
    le_antisymm ?_ (hx.dom_tri_left (sharp_regular hc) I p t))
  rw [triangle_level]
  intro x h
  apply hx.closed (d := 0) (e := 1) le_rfl zero_le_one
  intro ε he
  rw [smul_zero, add_zero, smul_eq_mul, mul_one]
  by_cases hi : t - ε ≤ 0
  · rw [hx.nonpos hi, ← hx.zero]
    exact (mem_tri.mp h).1
  · have hε : 0 < ε / 2 := half_pos he
    have := (mem_tri.mp h).2.2 _ _ (le_of_not_ge hi) hε.le (by linarith only [he])
    rwa [show (sharp B).level I p (ε/2) = ⊥ from ite_eq_right hε.not_ge, sup_bot_eq] at this

end Shape

namespace Y

open Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]

/-- Two base cuts (pad with `sharp` when absent). -/
structure Prism (B : Budget R U) where
  first : Shape B ℝ
  second : Shape B ℝ

namespace Prism

variable {B : Budget R U} (P : Prism B)

/-- Base-score triangle. -/
abbrev score := P.first.triangle P.second

/-- Strengthen the base depth by a factor `S`. -/
abbrev deep (S : ℝ) : Shape B ℝ := P.score.change (· • S)

/-- Combined score with a wall. -/
abbrev combined (S : ℝ) (wall : Shape B ℝ) :=
  (P.deep S).triangle wall

variable [Module ℝ U]

/-- Sum-of-kernels test, measuring simultaneous base vanishing.
Distinct from triangle-score vanishing! -/
def slot (G : Type) [AddCommGroup G] (u : U) (s : ℝ) : AddSubgroup (Pulse B G) :=
  P.first.pulse G u s ⊔ P.second.pulse G u s

/-- The test on a band. -/
def band (I : Band) (u : U) (s : ℝ) : AddSubgroup R :=
  P.first.cone I u s ⊔ P.second.cone I u s

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

structure Regular : Prop where
  left : P.first.Regular
  right : P.second.Regular
  score : P.score.Regular

variable {P}
variable (h : P.Regular)
variable {S : ℝ} {wall : Shape B ℝ} {G : Type} [AddCommGroup G]

namespace Regular
include h

theorem deep (hs : 0 ≤ S) : (P.deep S).Regular :=
  h.score.change (rate_smul hs)

theorem slot (u s) : P.slot G u s ≤ P.score.pulse G u s :=
  sup_le ((h.left.dom_tri_left h.right).pulse_le ..)
    ((h.left.dom_tri_right h.right).pulse_le ..)

theorem band (I u s) : P.band I u s ≤ P.score.cone I u s :=
  sup_le ((h.left.dom_tri_left h.right).family_le ..)
    ((h.left.dom_tri_right h.right).family_le ..)

theorem wall_dominated (hs : 0 ≤ S) (hw : wall.Regular) :
    wall.Dominated (P.combined S wall) :=
  (h.deep hs).dom_tri_right hw

theorem slot_wall (hs : 0 ≤ S) (hw : wall.Regular) (u) :
    P.slot G u S ⊔ wall.pulse G u 1 ≤ (P.combined S wall).pulse G u 1 := by
  refine sup_le ((h.slot u S).trans ?_) ((h.wall_dominated hs hw).pulse_le ..)
  have e := h.score.change_pulse (G := G) (rate_smul hs) u 1
  rw [posPart_of_nonneg zero_le_one, one_smul] at e
  rw [← e]
  exact ((h.deep hs).dom_tri_left hw).pulse_le ..

theorem band_wall (hs : 0 ≤ S) (hw : wall.Regular) (I u) :
    P.band I u S ⊔ wall.cone I u 1 ≤ (P.combined S wall).cone I u 1 := by
  refine sup_le ((h.band I u S).trans ?_) ((h.wall_dominated hs hw).family_le ..)
  have e := h.score.change_cone (rate_smul hs) I u 1
  rw [posPart_of_nonneg zero_le_one, one_smul] at e
  rw [← e]
  exact ((h.deep hs).dom_tri_left hw).family_le ..

theorem high_band (hs : 8 ≤ S) {A : ℝ} (lt : S ≤ A) (I u)
    (ht : ∀ r, P.score.cone I u r =
      tri (P.first.cone I u) (P.second.cone I u) r)
    (hc : ∀ r, (P.combined A wall).cone I u r =
      tri ((P.deep A).cone I u) (wall.cone I u) r) :
    (P.combined A wall).cone I u (1 - 1/S) ≤
      P.band I u 2 ⊔ wall.cone I u (1 - 8/S) := by
  have sp : 0 < S := by linarith
  have w : 0 ≤ 1 - 8/S :=
    sub_nonneg.mpr ((div_le_iff₀ sp).mpr (by linarith))
  have i : 0 ≤ 5/S := div_nonneg (by norm_num) sp.le
  have j : 5/S + (1 - 8/S) < 1 - 1/S := by
    have e : 5/S + 1/S < 8/S := by
      rw [← add_div]
      exact div_lt_div_of_pos_right (by norm_num) sp
    linarith
  rw [hc]
  refine (tri_le_split i w j).trans (sup_le_sup ?_ le_rfl)
  have e := h.score.change_cone (rate_smul (sp.le.trans lt)) I u (5/S)
  change (P.deep A).cone _ _ _ = _ at e
  rw [e, posPart_of_nonneg i, smul_eq_mul, ht]
  have enough := mul_le_mul_of_nonneg_left lt i
  rw [div_mul_cancel₀ _ sp.ne'] at enough
  exact tri_le_split (by norm_num) (by norm_num) (by linarith)

end Regular

end Prism

end Y

end OAI.NumberTheory.Langlands.BlochKato.TP
