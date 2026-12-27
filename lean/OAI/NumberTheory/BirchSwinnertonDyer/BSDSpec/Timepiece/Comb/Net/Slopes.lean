module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mix

/-!
# Nets and linear forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Radial
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}
variable {I J : Type} [Fintype I] {f : Form I}

namespace Net

variable (N : Net I X) {e : Edge I}

/-- Rewrite preserves levels on all spectator variables together. -/
lemma level_wr (hi : coeff f e.i = 0) (hj : coeff f e.j = 0) (r a) :
    N.Level (N.wr e r a) f :=
  Geometry.level_of_ax (fun _ hn =>
    N.spec ⟨by rintro rfl; contradiction, by rintro rfl; contradiction⟩ r a)

/-- Rewrite is filtered in the edge sum (plus arbitrary spectator terms). -/
lemma raises_wr (hi : coeff f e.i = 1) (hj : coeff f e.j = 1) (r a) :
    N.Raises (N.wr e r a) f 0 :=
  (N.filtered _ _ _).of_diff (N.level_wr (by simp [hi]) (by simp [hj]) r a)

/-- Graded rewrite preserves levels in any form balanced on this edge. -/
lemma Graded.level_wr {N : Net I X} (h : N.Graded)
    (bal : coeff f e.i = coeff f e.j) (r a) :
    N.Level (N.wr e r a) f :=
  ((h _ _ _).smul (coeff f e.i)).of_diff (N.level_wr (by simp) (by simp [bal]) r a)

/-- Any expression on a subconfiguration preserves spectator levels. -/
lemma level_eval_onAxes {e : J ↪ I} (hz : ∀ i, coeff f (e i) = 0) (t : Term J) :
    N.Level (N.eval (Term.onAxes e t)) f := by
  induction t with
  | negOne => simp only [map_neg, map_one]; exact N.level_one.neg
  | cut => rw [Term.onAxes_cut, eval_cut]; exact N.level_cut _ _
  | wr => rw [Term.onAxes_wr, eval_wr]; exact N.level_wr (hz _) (hz _) _ _
  | add _ _ h k => rw [map_add, map_add]; exact h.add k
  | mul _ _ h k => rw [map_mul, map_mul]; exact h.mul k

lemma level_eval_off {e : J ↪ I} {k : I} (hk : k ∉ Set.range e) (t : Term J) :
    N.Level (N.eval (Term.onAxes e t)) (ax k) :=
  N.level_eval_onAxes (fun i => coeff_ax_ne (fun h => hk ⟨i, h.symm⟩)) t

lemma filtered_eval (t : Term I) : N.Raises (N.eval t) total 0 := by
  induction t with
  | negOne => rw [map_neg, map_one]; exact N.raises_one.neg
  | cut => rw [eval_cut]; exact N.raises_cut _ _
  | wr => rw [eval_wr]; exact N.filtered _ _ _
  | add _ _ h k => rw [map_add]; exact h.add k
  | mul _ _ h k => rw [map_mul]; exact h.mul_zero k

lemma raises_eval_onAxes {e : J ↪ I} (hz : ∀ i, coeff f (e i) = 1) (t : Term J) :
    N.Raises (N.eval (Term.onAxes e t)) f 0 :=
  (N.filtered_eval _).of_diff (N.level_eval_onAxes (by simp [hz]) t)

variable {N}

lemma Graded.level_eval (h : N.Graded) (t : Term I) : N.Level (N.eval t) total := by
  induction t with
  | negOne => rw [map_neg, map_one]; exact N.level_one.neg
  | cut => rw [eval_cut]; exact N.level_cut _ _
  | wr => rw [eval_wr]; exact h _ _ _
  | add _ _ h k => rw [map_add]; exact h.add k
  | mul _ _ h k => rw [map_mul]; exact h.mul k

lemma Graded.level_eval_onAxes (h : N.Graded) {e : J ↪ I} {c : ℝ}
    (hz : ∀ i, coeff f (e i) = c) (t : Term J) :
    N.Level (N.eval (Term.onAxes e t)) f :=
  ((h.level_eval _).smul c).of_diff (N.level_eval_onAxes (by simp [hz]) t)

end Net

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
