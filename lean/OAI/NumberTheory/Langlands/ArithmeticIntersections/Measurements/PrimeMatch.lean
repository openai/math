module

public import OAI.NumberTheory.Langlands.PrimeAct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Arrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalBudget

/-!
# Pricing a prime incarnation

Compatibility criterion for the local literal reader, and comparison of local scene
tokens across a scalar on an evaluation sample. Both use simple numerical calibration
assumptions on wires and instantaneous arrows.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Analysis.Langlands

open OC Filter Oscillator Literal _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

lemma localBudget_matrix_iff {s : Scale} {p : ℕ} [Fact p.Prime] (f : Frame s)
    {X Y : Space s} {M : Mat X Y (QpBar p)} :
    (localBudget f p).Matrix M ↔ M.Small := by
  constructor
  · rintro ⟨g, fixd, c, cost⟩
    refine ⟨⟨g, c, ?_⟩, ?_⟩
    · intro d h
      filter_upwards [cost] with i hi y x
      specialize hi (M i y x) ⟨_, _, rfl⟩
      simp only [Grade, neg_mul, neg_neg] at hi
      exact hi.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg _)))
    · filter_upwards [fixd] with E e
      filter_upwards [e] with i hi y x
      exact hi ⟨_, _, rfl⟩
  · rintro ⟨⟨g, c, cost⟩, fixd⟩
    refine ⟨g, ?_, c + 1, ?_⟩
    · filter_upwards [fixd] with E e
      filter_upwards [e] with i hi
      rintro _ ⟨_, _, rfl⟩
      exact hi ..
    · filter_upwards [cost _ (lt_add_one c)] with i hi
      rintro _ ⟨_, _, rfl⟩
      simp only [Grade, neg_mul, neg_neg]
      exact hi ..

open scoped Ac

lemma Scene.token_of_tensor {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type} [Zero H]
    (q : Scene C H good) {I L : Type} [Finite I] [Finite L]
    {A B : Ports C} {F : Tensor.Format (H × ℝ) I} {s f g}
    (h : Legal good A B F s (L := L) f) (k : Legal good A B F s g)
    (a) (ha : q.scalar a ≠ ⊥)
    (hfg : ∀ l i, a ⊗ₐ f l i = a ⊗ₐ g l i) :
    q.token A B F s f = q.token A B F s g := by
  have r := Runnable.scalar good (fun _ : Unit => a)
  have z : q.arrow .one .one (fun _ : L => a) = Probe.scalar (wExtend (q.scalar a)) := by
    rw [← q.pull_arrow r (fun _ : L => ()), Probe.pull_const, q.point_arrow r]
  have hh : Probe.scalar (wExtend (q.scalar a)) * q.token A B F s f =
      Probe.scalar (wExtend (q.scalar a)) * q.token A B F s g := by
    rw [← z, q.arrow_token (Runnable.scalar ..) h, q.arrow_token (Runnable.scalar ..) k]
    simp only [hfg]
  obtain ⟨x, e⟩ := WithBot.ne_bot_iff_exists.mp ha
  rw [← e] at hh
  have hh' := congrArg (Probe.scalar ↑(-x) * ·) hh
  simpa only [← mul_assoc, wExtend_coe, ← Probe.scalar_add, ← EReal.coe_add,
    neg_add_cancel, EReal.coe_zero, Probe.scalar_zero, one_mul] using hh'

open Arith

variable {B : Base} {s : Scale} {H : Type} {p : Nat.Primes}
  [SlopeTensor B.R] [(B.prime p).Central] [Zero H]
  {good : (B.prime p).L → Prop}

/-- Calibration requirements for a local scene, keeping assumptions to just
objects attached to literal coordinates. Uses factor m on price sizes. -/
structure PrimeCalibration (d : Realization s B)
    (q : Scene _ H good) (e : (B.prime p).Eval) (f : Frame s) : Prop where
  good_atom : ∀ X, good (d.atom X)
  seeks : ∀ a, e.Seeks a → q.scalar a ≠ ⊥
  bound (A C : Wire s)
    (u : Mor ((B.prime p).atL (d.toData.obj A)) ((B.prime p).atL (d.toData.obj C)))
    (t : ℝ) : (B.prime p).HasBound u t → q.size 0 0 u ≤ ↑((f.m : ℝ) * t)
  wire (X : Space s) (t : ℝ) : 0 < t →
    q.cost (.leaf (d.atom X) 0) (.leaf (d.atom X) t) (aid _) =
      if X.rank = 0 then ⊥ else ↑(t * Real.log X.rank)

namespace PrimeCalibration

variable {d : Realization s B} {q : Scene _ H good} {e : (B.prime p).Eval} {f : Frame s}
  (h : PrimeCalibration d q e f) {I : PrimeAct d p} {T : PlaceTower} (w : I.Law T)

include h w

theorem compatible : Compatible q.toPrice good (localBudget f p) I.inc where
  good := h.good_atom
  wire := h.wire
  incarnation := by
    have e : @(localBudget f p).Matrix = @Mat.Small _ _ _ := by
      funext _ _ _
      exact propext (localBudget_matrix_iff f)
    rw [e]
    exact w.inc
  size A C M hm c cost := by
    have hm' : 0 < (f.m : ℝ) := Nat.cast_pos.mpr f.m_pos
    have H : M.AtMost (c / f.m) := by
      intro t ht
      filter_upwards [cost _ ((div_lt_iff₀ hm').mp ht), f.mul_k] with i v i_eq y x
      specialize v y x
      change Grade (M i y x) (-(t * (f.m : ℝ)) * (f.k i : ℝ)) at v
      rwa [Grade, neg_mul, neg_neg, mul_assoc, ← Nat.cast_mul, i_eq] at v
    have b := h.bound _ _ _ _ (w.bound _ _ _ ((localBudget_matrix_iff f).mp hm) _ H)
    rwa [mul_div_cancel₀ _ hm'.ne'] at b

theorem matches_field {v : T.Path p} (hv : v.Picked e) (F : LField) :
    ∃ a, q.scalar a ≠ ⊥ ∧ ∀ A C M, Mat.Admissible M →
      a ⊗ₐ I.map A C (M.map (v.placeMap F)) =
      a ⊗ₐ Rendering.showArrow (B.prime p).atL _ _ (d.map A C M) := by
  obtain ⟨a, ha, hb⟩ := w.agreement _ _ hv F
  exact ⟨a, h.seeks a ha, hb⟩

end PrimeCalibration

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
