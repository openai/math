module

public import OAI.NumberTheory.Langlands.EN.EraseDefs
public import OAI.NumberTheory.Langlands.EN.SplitDefs
import OAI.NumberTheory.Langlands.EntropySplit
import Mathlib.Analysis.SpecificLimits.Basic
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Midpoint erasure

Uniform, geometric convergence via split projection.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter
open scoped Topology

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K}

namespace Erase

public lemma dist_step (x y : State G (A.prod B)) : dist (step x) (step y) ≤ dist x y := by
  apply (dist_interp_interp_le _ _ _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).trans
  simp only [dist_push, dist_tens_tens_right]
  apply le_of_eq
  ring

public lemma dist_iter (x y : State G (A.prod B)) (n : ℕ) :
    dist (iter x n) (iter y n) ≤ dist x y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (dist_step ..).trans ih

private def l (x : State G (A.prod B)) := push (.assoc A B B) (x ⊗ₑ 0)
private def r (x : State G (A.prod B)) := push ((Gate.refl A).prod (.swap B B)) (l x)

private lemma l_cold (B : Lab K) (x : State G A) :
    l (x ⊗ₑ (0 : State G B)) = x ⊗ₑ 0 := by
  rw [l, push_assoc, zero_tens_zero]

private lemma r_cold (B : Lab K) (x : State G A) :
    r (x ⊗ₑ (0 : State G B)) = x ⊗ₑ 0 := by
  rw [r, l_cold, push_prod, push_zero, push_refl]

public lemma step_cold (B : Lab K) (x : State G A) :
    step (x ⊗ₑ (0 : State G B)) = x ⊗ₑ 0 := by
  change interp (l _) (r _) _ = _
  rw [l_cold, r_cold, interp_self]

public lemma dist_iter_antitone (x : State G (A.prod B)) (y : State G A) :
    Antitone fun n => dist (iter x n) (y ⊗ₑ 0) :=
  antitone_nat_of_succ_le fun n => by
    simpa only [step_cold] using! dist_step (iter x n) (y ⊗ₑ 0)

variable [Split G]

private lemma gap (x : State G (A.prod B)) :
    dist x ((split x).1 ⊗ₑ 0) ≤ dist (l x) (r x) := by
  let e := (Gate.assoc A B B).symm.trans ((Gate.refl _).prod (Gate.prodUnit B).symm)
  have hl : push e (l x) = x ⊗ₑ 0 := by
    rw [l, push_trans, push_symm_push, push_prod, push_refl, push_zero]
  have hr : push e (r x) =
      push (.shuffle A B B K.unit) (x ⊗ₑ 0) := by
    rw [r, l, ← push_trans, ← push_trans]
    have g := push_prod (Gate.refl (A.prod B)) (Gate.prodUnit B).symm x 0
    rw [push_zero, push_refl] at g
    rw [← g, ← push_trans]
    rfl
  have hz : split (0 : State G (B.prod K.unit)) = (0, 0) := by
    rw [← zero_tens_zero, split_tens]
  rw [← dist_push e, hl, hr]
  apply le_trans _ (dist_split_fst_le ..)
  rw [Split.grouped, split_tens, hz]

private lemma improve (x : State G (A.prod B)) (y : State G A) :
    ∃ w, dist (step x) (w ⊗ₑ 0) ≤ 9 / 10 * dist x (y ⊗ₑ 0) := by
  rcases le_total (dist (l x) (r x)) (9 / 10 * dist x (y ⊗ₑ 0)) with h|h
  · exact ⟨_, by rw [← step_cold]; exact (dist_step ..).trans ((gap x).trans h)⟩
  refine ⟨y, (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  have hr : dist (r x) (y ⊗ₑ 0) = dist x (y ⊗ₑ 0) := by
    rw [← r_cold, r, r, dist_push, l, l, dist_push, dist_tens_tens_right]
  have hl : dist (l x) (y ⊗ₑ 0) = dist x (y ⊗ₑ 0) := by
    rw [← l_cold, l, l, dist_push, dist_tens_tens_right]
  apply (dist_interp_sq_le (l x) (r x) _ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).trans
  rw [hl, hr]
  nlinarith only [(sq_le_sq₀ (by positivity) dist_nonneg).mpr h, sq_nonneg (dist x (y ⊗ₑ 0))]

private lemma approx (x : State G (A.prod B)) (n : ℕ) :
    ∃ y, dist (iter x n) (y ⊗ₑ 0) ≤ (9 / 10)^n * dist x 0 := by
  induction n with
  | zero =>
    exact ⟨0, by rw [zero_tens_zero, pow_zero, one_mul]; exact le_rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨w, hw⟩ := improve (iter x n) y
    rw [pow_succ', mul_assoc]
    exact ⟨w, hw.trans (mul_le_mul_of_nonneg_left hy (by norm_num))⟩

public lemma tendsto (x : State G (A.prod B)) :
    Tendsto (fun n => dist (iter x n) (erase x ⊗ₑ 0)) atTop (𝓝 0) := by
  choose y hy using approx x
  have h : Tendsto (fun n : ℕ => (9 / 10)^n * dist x 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num)).mul_const (dist x 0)
  have hc : CauchySeq y := by
    have h' := h.add h
    rw [zero_add] at h'
    refine cauchySeq_of_le_tendsto_0' _ (fun n m le => ?_) h'
    rw [← dist_tens_tens_right _ _ (0 : State G (copies B m))]
    apply (dist_triangle _ (iter x m) _).trans
    rw [dist_comm _ (iter x m)]
    exact add_le_add ((dist_iter_antitone x (y n) le).trans (hy n)) ((hy m).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) le) dist_nonneg))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  have h' := h.add (tendsto_iff_dist_tendsto_zero.mp hz)
  rw [zero_add] at h'
  have ex : ∃ w, Tendsto (fun n => dist (iter x n) (w ⊗ₑ 0)) atTop (𝓝 0) := by
    refine ⟨z, squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h'⟩
    refine (dist_triangle _ (y n ⊗ₑ 0) _).trans (add_le_add (hy n) ?_)
    exact le_of_eq (dist_tens_tens_right ..)
  exact Classical.epsilon_spec ex

public lemma dist_le (x : State G (A.prod B)) (n : ℕ) (y : State G A) :
    dist (erase x) y ≤ dist (iter x n) (y ⊗ₑ 0) := by
  rw [← zero_add (dist _ (y ⊗ₑ 0))]
  refine ge_of_tendsto ((tendsto x).add_const _) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← dist_tens_tens_right _ _ (0 : State G (copies B m))]
  apply (dist_triangle _ (iter x m) _).trans
  exact add_le_add (dist_comm ..).le (dist_iter_antitone x y hm)

public lemma error (x : State G (A.prod B)) (n : ℕ) :
    dist (iter x n) (erase x ⊗ₑ 0) ≤ 2 * ((9 / 10)^n * dist x 0) := by
  obtain ⟨y,h⟩ := approx x n
  rw [two_mul]
  apply (dist_triangle _ (y ⊗ₑ 0) _).trans
  rw [dist_tens_tens_right, dist_comm y]
  exact add_le_add h ((dist_le x n y).trans h)

public lemma eq_of_tendsto (x : State G (A.prod B)) (y : State G A)
    (h : Tendsto (fun n => dist (iter x n) (y ⊗ₑ 0)) atTop (𝓝 0)) :
    erase x = y :=
  dist_le_zero.mp (ge_of_tendsto h (Eventually.of_forall fun n => dist_le x n y))

end Erase

public lemma dist_erase [Split G] (x y : State G (A.prod B)) :
    dist (erase x) (erase y) ≤ dist x y := by
  rw [← add_zero (dist x y)]
  refine ge_of_tendsto ((Erase.tendsto y).const_add _) (Eventually.of_forall fun n => ?_)
  exact ((Erase.dist_le x n _).trans (dist_triangle _ (Erase.iter y n) _)).trans
    (add_le_add (Erase.dist_iter ..) le_rfl)

public lemma erase_cold [Split G] (B : Lab K) (x : State G A) :
    erase (x ⊗ₑ (0 : State G B)) = x := by
  apply dist_le_zero.mp
  exact (Erase.dist_le _ 0 x).trans (le_of_eq (dist_self (x ⊗ₑ (0 : State G B))))

public lemma erase_zero (G' : Geo K) [Split G'] (A B : Lab K) :
    erase (0 : State G' (A.prod B)) = 0 := by
  rw [← zero_tens_zero, erase_cold]

namespace Erase

open Langlands

private lemma push_interp (e : Gate A B) (x y : State G A) (t : ℝ) :
    push e (interp x y t) = interp (push e x) (push e y) t :=
  (Isometry.of_dist_eq (dist_push e)).interp ..

private lemma push_l (e : Gate A C) (f : Gate B D) (x : State G (A.prod B)) :
    push (e.prod (f.prod f)) (l x) = l (push (e.prod f) x) := by
  have h := push_prod (e.prod f) f x 0
  rw [push_zero] at h
  rw [l, l, ← h, ← push_trans, ← push_trans]
  rfl

private lemma push_step (e : Gate A C) (f : Gate B D) (x : State G (A.prod B)) :
    push (e.prod (f.prod f)) (step x) = step (push (e.prod f) x) := by
  have hr : push (e.prod (f.prod f)) (r x) = r (push (e.prod f) x) := by
    rw [r, r, ← push_l, ← push_trans, ← push_trans]
    rfl
  change push _ (interp (l _) (r _) _) = _
  rw [push_interp, hr, push_l]
  rfl

private lemma push_iter (e : Gate A C) (f : Gate B D) (x : State G (A.prod B)) (n : ℕ) :
    ∃ g : Gate (copies B n) (copies D n),
      push (e.prod g) (iter x n) = iter (push (e.prod f) x) n := by
  induction n with
  | zero => exact ⟨f,rfl⟩
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨g.prod g, (push_step ..).trans (congrArg step hg)⟩

end Erase

public lemma erase_push [Split G] (e : Gate A C) (f : Gate B D) (x : State G (A.prod B)) :
    erase (push (e.prod f) x) = push e (erase x) := by
  refine Erase.eq_of_tendsto _ _ ((Erase.tendsto x).congr' (Eventually.of_forall fun n => ?_))
  obtain ⟨g,hg⟩ := Erase.push_iter e f x n
  dsimp only
  rw [← dist_push (e.prod g), hg, push_prod, push_zero]

namespace Erase

private def box (x : State G (A.prod B)) (y : State G (C.prod D)) :=
  push (.shuffle A B C D) (x ⊗ₑ y)

private lemma box_l (x : State G (A.prod B)) (y : State G (C.prod D)) :
    push ((Gate.refl _).prod (.shuffle B B D D)) (box (l x) (l y)) = l (box x y) := by
  unfold box l
  have h := push_shuffle x (0 : State G B) y (0 : State G D)
  rw [zero_tens_zero] at h
  have h' := push_prod (Gate.shuffle A B C D) (Gate.refl (B.prod D)) (x ⊗ₑ y) 0
  rw [push_zero] at h'
  rw [← h', ← h, ← push_prod]
  simp only [← push_trans]
  rfl

private lemma box_r (x : State G (A.prod B)) (y : State G (C.prod D)) :
    push ((Gate.refl _).prod (.shuffle B B D D)) (box (r x) (r y)) = r (box x y) := by
  rw [r, r, r, ← box_l, box, box, ← push_prod]
  simp only [← push_trans]
  rfl

private lemma box_step (x : State G (A.prod B)) (y : State G (C.prod D)) :
    push ((Gate.refl _).prod (.shuffle B B D D)) (box (step x) (step y)) =
      step (box x y) := by
  change push _ (box (interp (l _) (r _) _) (interp (l _) (r _) _)) =
    interp (l _) (r _) _
  rw [box, ← interp_tens, push_interp, push_interp, ← box_l, ← box_r]
  rfl

private lemma box_iter (x : State G (A.prod B)) (y : State G (C.prod D)) (n : ℕ) :
    ∃ g : Gate ((copies B n).prod (copies D n)) (copies (B.prod D) n),
      push ((Gate.refl _).prod g) (box (iter x n) (iter y n)) = iter (box x y) n := by
  induction n with
  | zero => exact ⟨Gate.refl (B.prod D), push_refl (box x y)⟩
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨(Gate.shuffle ..).trans (g.prod g), ?_⟩
    dsimp only [iter]
    rw [← hg, ← push_step, ← box_step, ← push_trans]
    rfl

private lemma box_dist (x x' : State G (A.prod B)) (y y' : State G (C.prod D)) :
    dist (box x y) (box x' y') ≤ dist x x' + dist y y' := by
  rw [box, box, dist_push]
  simpa using dist_triangle (x ⊗ₑ y) (x' ⊗ₑ y) (x' ⊗ₑ y')

end Erase

open Erase

public lemma erase_shuffle [Split G] (x : State G (A.prod B)) (y : State G (C.prod D)) :
    erase (push (.shuffle A B C D) (x ⊗ₑ y)) = erase x ⊗ₑ erase y := by
  have h := (Erase.tendsto x).add (Erase.tendsto y)
  rw [zero_add] at h
  refine eq_of_tendsto (box x y) _ (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  obtain ⟨g,hg⟩ := box_iter x y n
  have h' := box_dist (iter x n) (erase x ⊗ₑ 0) (iter y n) (erase y ⊗ₑ 0)
  rw [← dist_push ((Gate.refl _).prod g), hg, box, box, push_shuffle, zero_tens_zero,
    push_prod, push_zero, push_refl] at h'
  exact h'

public lemma erase_assoc [Split G] (x : State G (A.prod B)) (y : State G C) :
    erase (push (.assoc A B C) (x ⊗ₑ y)) = erase x := by
  have h := erase_push (Gate.prodUnit A) (Gate.refl _) (box x ((0 : State G K.unit) ⊗ₑ y))
  rw [box, erase_shuffle, Subsingleton.elim (erase _) (0 : State G K.unit), push_prodUnit,
    ← push_unitProd_symm] at h
  have h' := push_prod (Gate.refl _) (Gate.unitProd C).symm x y
  rw [push_refl] at h'
  rw [← h', ← push_trans, ← push_trans] at h
  exact h

public lemma erase_tens [Split G] (x : State G A) (y : State G B) :
    erase (x ⊗ₑ y) = x := by
  have h := erase_push (Gate.refl A) (Gate.unitProd B)
    (push (.assoc A K.unit B) ((x ⊗ₑ 0) ⊗ₑ y))
  rw [erase_assoc, erase_cold, push_assoc, push_prod, push_unitProd, push_refl] at h
  exact h

end OAI.NumberTheory.Langlands.EN
