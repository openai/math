module

public import OAI.NumberTheory.BSD.AG.Widths.Basic
import OAI.NumberTheory.BSD.AG.Grade.PatternBasic

/-!
# Generation by pure rows

Expanding each entry as an integral combination of squares in the same
way as for the construction of matrix lines gives a useful induction
principle `RawWidth.outer_induction`.

We can use only forms with coefficientwise pure value (imaginary or
real). At ordinary levels we use primitive forms; and for real matrices
we use only real forms.
-/

noncomputable section

namespace OAI.NumberTheory.BSD
namespace AG.Grade

open Finsupp (single)

private def probe (k l : Axis) (_ : Color) (x : MarkRow) : ℂ :=
  star (x k) * x l

private lemma polar_probe (k l : Axis) (c : Color) (x y : MarkRow) :
    polar (probe k l c) x y = star (x k) * y l + star (y k) * x l := by
  simp only [polar, probe, Finsupp.add_apply, star_add]
  ring

private lemma cell_probe_vanish {i j k l : Axis} (h : ¬ (i = k ∧ j = l))
    (h' : ¬ (i = l ∧ j = k)) (t : Bool) (z : ℂ) :
    cell (probe k l) t i j z = 0 := by
  have hpol (a b : ℂ) :
      polar (probe k l i.color) (single i a) (single j b) = 0 := by
    rw [polar_probe]
    refine Eq.trans (b := 0 + 0) (congrArg₂ (· + ·) ?_ ?_) (add_zero _)
    · rcases not_and_or.mp h with h | h
      · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
      · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
    · rcases not_and_or.mp h' with h | h
      · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
      · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
  have htile (w : ℂ) : tile (probe k l) i j w = 0 := by
    unfold tile
    split
    · subst j
      rcases not_and_or.mp h with h | h <;>
        simp [probe, Finsupp.single_eq_of_ne (Ne.symm h)]
    · exact hpol ..
  simp [cell, pixel, htile, tail, hpol]

private lemma pixel_probe {t : Bool} {i j : Axis} {r : ℝ}
    (hr : ∃ q : ℚ, r = q) (hint : i.isDiv t = false → ∃ n : ℤ, r = n)
    (w : ℂ) (hw : i = j → w = 1) :
    pixel (probe i j) t i j w r = r * w := by
  have ht : tile (probe i j) i j w = w := by
    unfold tile
    split
    · subst j
      simp [probe, hw rfl]
    · rename_i e
      simp [polar_probe, Finsupp.single_eq_of_ne e]
  have hs (q : ℚ) : tail (probe i j) i j w q = q * w := by
    by_cases e : i = j
    · subst j
      simp [tail, polar_probe, hw rfl]
    · simp [tail, polar_probe, e, Finsupp.single_eq_of_ne e]
  cases h : i.isDiv t with
  | false =>
    obtain ⟨n, rfl⟩ := hint h
    rw [pixel_intCast, ht]
    simp
  | true =>
    have e : ((⌊r⌋ : ℤ) : ℂ) + (frac r : ℂ) = (r : ℂ) := by
      obtain ⟨q, rfl⟩ := hr
      rw [frac_ratCast]
      push_cast
      ring
    rw [pixel, ht, ← e, add_mul, zsmul_eq_mul]
    by_cases hz : frac r = 0
    · simp [hz]
    · rw [ite_eq_left ⟨h,hz⟩, hs]

variable {W : Width} {t : Bool}

private lemma diag_im (hw : RawWidth t W) (i : Axis) : (W i i).im = 0 := by
  have h : star (W i i) = W i i :=
    congrArg (fun M : Width => M i i) hw.herm
  have h' : -(W i i).im = (W i i).im := congrArg Complex.im h
  exact neg_eq_self.mp h'

private lemma cell_probe (hw : RawWidth t W) {k l : Axis} (ha : Active k l) :
    cell (probe k l) t k l (W k l) = W k l := by
  have hi (h : k.isDiv t = false) : W k l ∈ ZI := by
    refine hw.int h ?_
    cases e : l.isDiv t
    · rfl
    · exact Bool.noConfusion ((ha.div e).symm.trans h)
  rw [cell, ite_eq_left ha,
    pixel_probe (hw.rat k l).1 (fun h => (hi h).1) _ (fun _ => rfl), mul_one]
  split
  · rename_i h
    rw [pixel_probe (hw.rat k l).2 (fun h => (hi h).2) _ (fun e => (h.1 e).elim)]
    exact Complex.re_add_im _
  · rename_i h
    have him : (W k l).im = 0 := by
      by_cases e : k = l
      · subst l
        exact diag_im hw _
      apply hw.real
      cases hc : k.color
      · rfl
      · exact (h ⟨e, hc⟩).elim
    simpa [him] using Complex.re_add_im (W k l)

private lemma cell_probe_ite (hw : RawWidth t W) {k l : Axis}
    (ha : Active k l ∨ k.color ≠ l.color) (i j : Axis) :
    cell (probe k l) t i j (W i j) = if i = k ∧ j = l then W k l else 0 := by
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rcases ha with ha | ha
    · exact cell_probe hw ha
    · rw [hw.cross ha, cell_zero]
  · rename_i h
    by_cases e : Active i j
    · refine cell_probe_vanish h ?_ _ _
      rintro ⟨rfl,rfl⟩
      rcases ha with ha | ha
      · exact h ⟨e.antisymm ha, ha.antisymm e⟩
      · exact ha e.color.symm
    · rw [cell, ite_eq_right e]

private lemma probe_pattern (hw : RawWidth t W) {J : Scope} (hj : W.In J)
    {k l : Axis} (ha : Active k l ∨ k.color ≠ l.color) :
    pattern (probe k l) t J W = W k l := by
  simp only [pattern, cell_probe_ite hw ha]
  by_cases hk : k ∈ J
  · by_cases hl : l ∈ J
    · rw [Finset.sum_eq_single_of_mem k hk]
      · simp [hl]
      · intro i _ hi
        simp [hi]
    · simp [hj.2 hl]
  · simp [hj.1 hk]

private lemma pattern_probe_all (hw : RawWidth t W) {J : Scope} (hj : W.In J)
    (k l : Axis) : pattern (probe k l) t J W = W k l := by
  by_cases hc : k.color = l.color
  · rcases Active.total hc with h | h
    · exact probe_pattern hw hj (.inl h)
    · let f : ℂ →+ ℂ := { toFun := star, map_zero' := star_zero _, map_add' := star_add }
      have hf : (fun c x => f (probe l k c x)) = probe k l := by
        funext c x
        change star (star (x l) * x k) = _
        rw [star_mul, star_star]
        rfl
      rw [← hf, ← map_pattern, probe_pattern hw hj (.inl h)]
      exact congrArg (fun M : Width => M k l) hw.herm
  · exact probe_pattern hw hj (.inr hc)

private lemma pattern_outer (hw : RawWidth t W) {J : Scope} (hj : W.In J) :
    pattern (fun _ => FMat.outer) t J W = W := by
  ext k l : 1
  let e : Width →+ ℂ := { toFun := fun M => M k l, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have he : (fun (_ : Color) x => e (FMat.outer x)) = probe k l := by
    funext c x
    exact FMat.outer_apply x k l
  change e (pattern _ _ _ _) = _
  rw [map_pattern, he, pattern_probe_all hw hj]

private lemma outer_imag (i : Axis) :
    FMat.outer (single i Complex.I) = FMat.outer i.row := by
  ext j k : 1
  rw [FMat.outer_apply, FMat.outer_apply, Axis.row]
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp
    · simp [Finsupp.single_eq_of_ne hk]
  · simp [Finsupp.single_eq_of_ne hj]

private lemma pure_axis (i : Axis) (t : Bool) : AGRow t i.color i.row where
  cross := by
    intro j hj
    exact Finsupp.single_eq_of_ne (fun e => hj (congrArg _ e))
  real := by
    intro _ j
    by_cases h : j = i <;> simp [Axis.row, h]
  rat j := by
    by_cases h : j = i
    · subst j; simp [Axis.row]
    · simp [Axis.row, Finsupp.single_eq_of_ne h]
  int := by
    intro j _
    by_cases h : j = i
    · subst j; simp [Axis.row]
    · simp [Axis.row, Finsupp.single_eq_of_ne h]

end AG.Grade

open AG.Grade

/-- Induction principle to prove an additive property of a raw width
by checking squares of pure rows. If `W` is real, real rows suffice.
In all-ordinary mode, primitive rows suffice. -/
public theorem RawWidth.outer_induction {t : Bool} {W : Width} {J : Scope}
    (hw : RawWidth t W) (hj : W.In J) (P : Width → Prop)
    (zero : P 0) (add : ∀ A B, P A → P B → P (A+B)) (neg : ∀ A, P A → P (-A))
    (outer : ∀ c x, AGRow t c x → x.support ⊆ J →
      (∀ i, (x i).re = 0 ∨ (x i).im = 0) →
      (RealMatrix W → ∀ i, (x i).im = 0) →
      (t = false → ∃ i, x i = 1) →
      P (FMat.outer x)) :
    P W := by
  let S : AddSubgroup Width := {
    carrier := {A | P A}
    zero_mem' := zero
    add_mem' := add _ _
    neg_mem' := neg _
  }
  rw [← pattern_outer hw hj]
  refine pattern_mem _ S (fun c x h => ?_)
  change P (FMat.outer x)
  by_cases hpr : t = false → ∃ i, x i = 1
  · exact outer c x h.row h.supp h.pure_coeff h.real hpr
  obtain ⟨ht, hn⟩ := Classical.not_imp.mp hpr
  obtain ⟨i, rfl⟩ := (h.prim ht).resolve_left hn
  have hi : i ∈ J := h.supp (by simp)
  have hr (j) : (i.row j).im = 0 := by
    by_cases e : j = i <;> simp [Axis.row, e]
  rw [outer_imag]
  exact outer _ _ (pure_axis i t) (by simp [Axis.row, hi])
    (fun j => .inr (hr j)) (fun _ => hr) (fun _ => ⟨i, by simp [Axis.row]⟩)

end OAI.NumberTheory.BSD
