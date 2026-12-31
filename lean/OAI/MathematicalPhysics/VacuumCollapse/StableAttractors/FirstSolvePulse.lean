module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolvePace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Elementary asymptotic estimates

The solver often pairs Gear prices (`Pace`) with scalar costs. Here,
conveniences for scalar little-o (`Soft`) and some more `Pace` lemmas,
particularly for differences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace First
open scoped Dominance

variable {x y a b d : ℋ ℝ}

/-- Little-o with denominator eventually nonzero. -/
abbrev Soft (x d : ℋ ℝ) := ¬ ordinary.Dom d x

lemma Soft.dom (h : Soft x d) : ordinary.Dom x d := by dominance
lemma Soft.cv (h : Soft x 1) : Cv x 0 := by rw [cv_zero_iff]; dominance
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cv.soft (h : Cv x 0) : Soft x 1 := by rw [cv_zero_iff] at h; dominance
lemma Soft.add (h : Soft x d) (g : Soft y d) : Soft (x + y) d := by dominance
lemma Soft.neg (h : Soft x d) : Soft (-x) d := by dominance
lemma Soft.sub (h : Soft x d) (g : Soft y d) : Soft (x - y) d := by dominance
lemma Soft.abs (h : Soft x d) : Soft |x| d := by dominance

lemma Soft.prod (h : Soft x a) (g : ordinary.Dom y b) (hb : Ev (b ≠ 0)) :
    Soft (x * y) (a * b) := by dominance

lemma Soft.left (h : Soft y d) (g : ordinary.Dom x y) : Soft x d := by dominance
lemma Soft.right (h : Soft x d) (g : ordinary.Dom d y) : Soft x y := by dominance
lemma Soft.lt (h : Soft x d) (hd : Ev (0 ≤ d)) : Ev (x < d) := by dominance
lemma Soft.le (h : Soft x d) (hd : Ev (0 ≤ d)) : Ev (x ≤ d) := by dominance
lemma Soft.pos (h : Soft x d) (hd : Ev (0 ≤ d)) : Ev (0 < d) := by dominance
lemma Soft.ne (h : Soft x d) : Ev (d ≠ 0) := by dominance
lemma soft_zero (hd : Ev (0 < d)) : Soft 0 d := by dominance

lemma Soft.eps (h : Soft x d) (hd : Ev (0 ≤ d)) (ε : ℝ) (he : 0 < ε) :
    Ev (x ≤ ε * d) := by dominance

lemma Soft.cv_zero (h : Soft x d) {c : ℝ} (hd : Cv d c) : Cv x 0 :=
  (h.right hd.dom).cv

lemma Soft.congr (h : Soft x d) (e : Ev (x = y)) : Soft y d := by dominance

lemma Soft.smaller (h : Soft x d) (e : Ev (y ≤ x)) (nn : Ev (0 ≤ y)) :
    Soft y d := by dominance

lemma soft_times {x : ℋ ℝ} (hx : Cv x 0) (hd : Ev (0 < d)) :
    Soft (x * d) d := by dominance only [hx.soft, hd]

lemma Huge.soft (h : Huge d) : Soft 1 d := by
  dominance only [h.inv_cv.soft, h.pos]

lemma Huge.bound {E : Type} [SeminormedAddCommGroup E] {c : ℋ ℝ} {f : ℋ E}
    (h : Huge c) (f0 : ordinary.Dom f d) (nn : Ev (0 ≤ d)) :
    Ev (‖f‖ ≤ c * d) := by
  dominance only [h.soft, h.pos, f0, nn]

lemma Huge.apply {C : ℋ ℝ} (hc : Huge C) {E : Type} [Gear E]
    [AddCommGroup E] [Module ℝ E] [Gear.Lawful E] {k : ℋ ℕ} {s : ℝ} {g : ℋ E}
    (h : Gear.O k s g d) : Ev (Gear.Bd k s g (C * d)) := h.huge hc

namespace Gear

variable {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]
  {T B : Bool} {k : ℋ ℕ} {s : ℝ} {f g u : ℋ F}

lemma Pace.soft (h : Pace T B k s f x) (l : Soft x d) (hd : Ev (0 ≤ d)) :
    Pace T false k s f d := h.small (l.eps hd)

lemma Pace.norm_soft (h : o k s f d) (hd : Ev (0 < d)) :
    Soft (norm k s f) d := by
  obtain ⟨_, c, _, a⟩ := h.factor
  exact (soft_times c hd).left (pace_big a).norm_dom

lemma little (h : Ev (Has k s f)) (l : Soft (norm k s f) d) (hd : Ev (0 ≤ d)) :
    o k s f d := (big_norm h).soft l hd

/-- Symmetry of difference bounds. -/
lemma Pace.flip (h : Pace T B k s (f - g) d) :
    Pace T B k s (g - f) d := h.neg.congr (Ev.all (neg_sub ..))

lemma Pace.trans (h : Pace T B k s (f - g) d) (hu : Pace T B k s (g - u) d) :
    Pace T B k s (f - u) d :=
  (h.add hu).congr (Ev.all (sub_add_sub_cancel ..))

lemma Pace.trans' (h : Pace T B k s (f - g) d) (hu : Pace T B k s (u - g) d) :
    Pace T B k s (f - u) d := h.trans hu.flip

lemma Pace.rhs (h : Pace T B k s (f - g) d) (hu : Pace T B k s f d) :
    Pace T B k s g d :=
  (h.flip.add hu).congr (Ev.all (sub_add_cancel ..))

lemma Pace.lhs (h : Pace T B k s (f - g) d) (hu : Pace T B k s g d) :
    Pace T B k s f d := h.flip.rhs hu

lemma Pace.reg (h : Pace T B k s (f - g) d) (hu : Ev (Has k s g)) : Ev (Has k s f) := by
  evt [h.has, hu] with a hu
  simpa only [sub_add_cancel] using a.add hu

lemma Has.bounded {k : ℕ} {f : F} (h : Has k s f) : O k s f 1 :=
  (big_norm (Ev.all h)).dom cv_const.dom (Ev.all zero_le_one)

/-- Globalize freely for standard period. -/
lemma Pace.global {k : ℕ} (h : Pace false B k s f d) : Pace true B k s f d := by
  refine h.globalize.relax (C := √k + 1) (by positivity) ?_
  evt [h.nn] with p
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) p

lemma Pace.smul_one (h : Pace T B k s f 1) (d : ℋ ℝ) :
    Pace T B k s (d • f) |d| :=
  (h.smul d).rcongr (Ev.all (mul_one _))

lemma Pace.changePeriod (h : Pace false B k s f d) {j : ℋ ℕ}
    (hp : Ev (Periodic j f)) : Pace false B j s f d := by
  refine h.map fun _ _ l => ?_
  evt [l, hp]
  exact ⟨l.has.period hp, l.2⟩

lemma pace_vanish (h : Ev (f = 0)) (hd : Ev (0 ≤ d)) :
    Pace T B k s f d :=
  (pace_zero hd).congr (h.mono fun a => a.symm)

lemma pace_nil (h : Ev (f = g)) (hd : Ev (0 ≤ d)) :
    Pace T B k s (f - g) d :=
  pace_vanish (h.mono sub_eq_zero.mpr) hd

lemma pace_refl (hd : Ev (0 ≤ d)) : Pace T B k s (f - f) d :=
  pace_nil (Ev.all rfl) hd

end Gear

end First

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
