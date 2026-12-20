module

public import OAI.NumberTheory.BSD.AG.Grade.Pattern

/-!
# Strict properties of the matrix-width pattern

These use no cube identities. They hold already at the level of literal
lines (not isomorphism classes). Additivity works strictly for shifts by
integral widths, thanks to splitting off fractional parts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Grade

open Finsupp (single)

namespace Active

lemma color {i j : Axis} (h : Active i j) : i.color = j.color := h.1

lemma div {i j : Axis} {t : Bool} (h : Active i j)
    (hj : j.isDiv t = true) : i.isDiv t = true := by
  cases t
  · simp at hj
  · simp only [Axis.isDiv_true] at hj ⊢
    by_cases e : i.div = j.div
    · rw [e, hj]
    simpa only [ite_eq_right e] using h.2

lemma refl (i : Axis) : Active i i :=
  ⟨rfl, by simp⟩

lemma total {i j : Axis} (h : i.color = j.color) : Active i j ∨ Active j i := by
  simp only [Active, h, true_and]
  by_cases e : i.div = j.div
  · rw [ite_eq_left e, ite_eq_left e.symm]
    exact le_total _ _
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
    revert e
    cases i.div <;> cases j.div <;> simp

lemma antisymm {i j : Axis} (h : Active i j) (h' : Active j i) : i = j := by
  by_cases e : i.div = j.div
  · exact Axis.ext h.color e (le_antisymm (by simpa [e] using h.2) (by simpa [e] using h'.2))
  · have hi := h.2
    have hj := h'.2
    rw [ite_eq_right e] at hi
    rw [ite_eq_right (Ne.symm e)] at hj
    exact False.elim (e (hi.trans hj.symm))

end Active

lemma frac_add_intCast (r : ℝ) (n : ℤ) :
    frac (r + (n : ℝ)) = frac r := by
  simp [frac]

lemma frac_ratCast (q : ℚ) :
    frac (q : ℝ) = q - (⌊(q : ℝ)⌋ : ℚ) := by
  have : Int.fract (q : ℝ) = ((q - (⌊(q : ℝ)⌋ : ℚ) : ℚ) : ℝ) := by
    simp
  rw [frac, this]
  exact Function.leftInverse_invFun (Rat.cast_injective (α := ℝ)) _

lemma frac_zero : frac 0 = 0 := by
  simpa using frac_ratCast 0

lemma frac_intCast (n : ℤ) : frac (n : ℝ) = 0 := by
  simpa only [zero_add, frac_zero] using frac_add_intCast 0 n

variable {G : Type*} [AddCommGroup G] (Q : Color → MarkRow → G)

lemma pixel_intCast (t : Bool) (i j : Axis) (w : ℂ) (n : ℤ) :
    pixel Q t i j w n = n • tile Q i j w := by
  simp [pixel, frac_intCast]

lemma pixel_zero (t : Bool) (i j : Axis) (w : ℂ) :
    pixel Q t i j w 0 = 0 := by
  simp [pixel, frac_zero]

lemma cell_zero (t : Bool) (i j : Axis) :
    cell Q t i j 0 = 0 := by
  simp [cell, pixel_zero]

lemma pattern_zero (t : Bool) (J : Scope) :
    pattern Q t J 0 = 0 := by
  simp [pattern, cell_zero]

lemma pixel_add_intCast (t : Bool) (i j : Axis) (w : ℂ) (r : ℝ) (n : ℤ) :
    pixel Q t i j w (r + n) = pixel Q t i j w r + pixel Q t i j w n := by
  rw [pixel_intCast]
  simp only [pixel, frac_add_intCast, Int.floor_add_intCast, add_zsmul]
  exact add_right_comm ..

lemma cell_add (t : Bool) (i j : Axis) (z : ℂ) {z' : ℂ} (h : z' ∈ ZI) :
    cell Q t i j (z + z') = cell Q t i j z + cell Q t i j z' := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  by_cases h : Active i j
  · simp only [cell, ite_eq_left h, Complex.add_re, Complex.add_im, ha, hb, pixel_add_intCast]
    split
    · exact add_add_add_comm ..
    · simp
  · simp [cell, h]

lemma pattern_add_right (t : Bool) (J : Scope) (W : Width)
    {V : Width} (hv : RawWidth false V) :
    pattern Q t J (W + V) = pattern Q t J W + pattern Q t J V := by
  simp only [pattern, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact cell_add Q t i j _ (hv.int rfl rfl)

lemma pattern_add_disjoint (t : Bool) (J : Scope) {W V : Width}
    (h : ∀ i j, W i j = 0 ∨ V i j = 0) :
    pattern Q t J (W + V) = pattern Q t J W + pattern Q t J V := by
  simp only [pattern, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases h i j with h | h <;> simp [h, cell_zero]

lemma pattern_congr (t : Bool) {J : Scope} {W V : Width}
    (h : ∀ i ∈ J, ∀ j ∈ J, W i j = V i j) :
    pattern Q t J W = pattern Q t J V :=
  Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => congrArg _ (h i hi j hj)

lemma pattern_single (t : Bool) (J : Scope) (i : Axis) (n : ℤ) :
    pattern Q t J (FMat.single i i n) =
      if i ∈ J then n • Q i.color i.row else 0 := by
  classical
  by_cases hi : i ∈ J
  · simp only [ite_eq_left hi, pattern]
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Finset.sum_eq_single_of_mem i hi]
      · simp [cell, Active.refl, pixel_intCast, tile, Axis.row]
      · intro j _ hj
        simp [FMat.single_apply, hj, cell_zero]
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [FMat.single_apply, hj, cell_zero]
  · rw [ite_eq_right hi, ← pattern_zero Q t J]
    apply pattern_congr
    intro j hj k _
    have hji : j ≠ i := by rintro rfl; contradiction
    simp [FMat.single_apply, hji]

variable {H : Type*} [AddCommGroup H]

lemma map_pixel (f : G →+ H) (t : Bool) (i j : Axis) (w : ℂ) (r : ℝ) :
    f (pixel Q t i j w r) = pixel (fun c x => f (Q c x)) t i j w r := by
  simp only [pixel, tile, tail, polar, map_add, map_zsmul]
  split <;> split <;> simp

lemma map_cell (f : G →+ H) (t : Bool) (i j : Axis) (z : ℂ) :
    f (cell Q t i j z) = cell (fun c x => f (Q c x)) t i j z := by
  by_cases h : Active i j
  · simp only [cell, ite_eq_left h, map_add, map_pixel]
    split <;> simp [map_pixel]
  · simp [cell, h]

lemma map_pattern (f : G →+ H) (t : Bool) (J : Scope) (W : Width) :
    f (pattern Q t J W) = pattern (fun c x => f (Q c x)) t J W := by
  simp only [pattern, map_sum, map_cell]

lemma pattern_t_integral (t : Bool) (J : Scope) {W : Width}
    (hw : RawWidth false W) :
    pattern Q t J W = pattern Q false J W := by
  unfold pattern
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hw.int (i := i) (j := j) rfl rfl
  simp only [cell, ha, hb, pixel_intCast]

/-- For induction: it suffices to consider these sparse-ish rows. In the
ordinary case we also retain primitivity. -/
structure Test (t : Bool) (J : Scope) (W : Width) (c : Color) (x : MarkRow) : Prop where
  row : AGRow t c x
  supp : x.support ⊆ J
  pure_coeff : ∀ i, (x i).re = 0 ∨ (x i).im = 0
  real : RealMatrix W → ∀ i, (x i).im = 0
  prim : t = false → (∃ i, x i = 1) ∨ (∃ i, x = single i Complex.I)

variable {t : Bool} {J : Scope} {W : Width}

private structure OK (t : Bool) (J : Scope) (W : Width) (c : Color)
    (i : Axis) (z : ℂ) : Prop where
  loc : z ≠ 0 → i ∈ J ∧ i.color = c
  rat : z ∈ QI
  int : i.isDiv t = false → z ∈ ZI
  re : z.re = 0 ∨ z.im = 0
  real : c = .E ∨ RealMatrix W → z.im = 0

private lemma test_of {c : Color} {x : MarkRow}
    (h : ∀ i, OK t J W c i (x i))
    (hp : t = false → (∃ i, x i = 1) ∨ (∃ i, x = single i Complex.I)) :
    Test t J W c x where
  row := {
    cross := fun {i} hi => by
      by_contra e
      exact hi ((h i).loc e).2
    real := fun hc i => (h i).real (.inl hc)
    rat := fun i => (h i).rat
    int := fun {i} => (h i).int
  }
  supp := fun i hi => ((h i).loc (Finsupp.mem_support_iff.mp hi)).1
  pure_coeff := fun i => (h i).re
  real := fun hr i => (h i).real (.inr hr)
  prim := hp

private lemma OK.zero {c : Color} {i : Axis} : OK t J W c i 0 where
  loc h := False.elim (h rfl)
  rat := QI.zero_mem
  int _ := ZI.zero_mem
  re := .inr rfl
  real _ := rfl

private lemma OK.one {c : Color} {i : Axis} (hi : i ∈ J) (hc : i.color = c) :
    OK t J W c i 1 where
  loc _ := ⟨hi, hc⟩
  rat := QI.one_mem
  int _ := ZI.one_mem
  re := .inr rfl
  real _ := rfl

private lemma OK.ratCast {i : Axis} (hi : i ∈ J) (hd : i.isDiv t = true) (q : ℚ) :
    OK t J W i.color i q where
  loc _ := ⟨hi, rfl⟩
  rat := ratCast_mem_QI q
  int h := Bool.noConfusion (hd.symm.trans h)
  re := .inr (by simp)
  real _ := by simp

private lemma OK.imag {c : Color} {i : Axis} (hi : i ∈ J) (hc : i.color = c)
    (hc' : c = .M) (hw : ¬ RealMatrix W) :
    OK t J W c i Complex.I where
  loc _ := ⟨hi, hc⟩
  rat := I_mem_QI
  int _ := I_mem_ZI
  re := .inl rfl
  real hr := by
    rcases hr with h | h
    · rw [hc'] at h; contradiction
    exact False.elim (hw h)

private lemma OK.test {c : Color} {i : Axis} {z : ℂ} (h : OK t J W c i z)
    (hp : t = false → z = 1 ∨ z = Complex.I) :
    Test t J W c (single i z) := by
  refine test_of (fun j => ?_) (fun ht => ?_)
  · by_cases e : i = j
    · subst j
      simpa
    · rw [Finsupp.single_eq_of_ne (Ne.symm e)]
      exact OK.zero
  · rcases hp ht with rfl | rfl
    · exact .inl ⟨i, Finsupp.single_eq_same⟩
    · exact .inr ⟨i, rfl⟩

private lemma OK.test_pair {c : Color} {i j : Axis} {z w : ℂ}
    (hne : i ≠ j) (hz : OK t J W c i z) (hw : OK t J W c j w)
    (hp : t = false → z = 1) :
    Test t J W c (single i z + single j w) := by
  refine test_of (fun k => ?_) (fun ht => ?_)
  · by_cases ei : i = k
    · subst k
      simpa [Finsupp.single_eq_of_ne hne]
    by_cases ej : j = k
    · subst k
      simpa [Finsupp.single_eq_of_ne hne.symm]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm ei),
        Finsupp.single_eq_of_ne (Ne.symm ej), add_zero]
      exact OK.zero
  · exact .inl ⟨i, by simp [hp ht, Finsupp.single_eq_of_ne hne]⟩

private lemma test_diag {i : Axis} (hi : i ∈ J) (hd : i.isDiv t = true)
    (q : ℚ) : Test t J W i.color (single i (q : ℂ) + single i 1) := by
  have h : OK t J W i.color i ((q+1 : ℚ) : ℂ) := OK.ratCast hi hd _
  simpa [Finsupp.single_add] using h.test (fun ht => by simp [ht] at hd)

private lemma pixel_mem (S : AddSubgroup G)
    (hQ : ∀ c x, Test t J W c x → Q c x ∈ S)
    {i j : Axis} (hi : i ∈ J) {w : ℂ} (hw : OK t J W i.color j w)
    (hw' : w = 1 ∨ (i ≠ j ∧ w = Complex.I)) (r : ℝ) :
    pixel Q t i j w r ∈ S := by
  have hz : OK t J W i.color i 1 := OK.one hi rfl
  have hiQ := hQ _ _ (hz.test (fun _ => .inl rfl))
  have hjQ := hQ _ _ (hw.test (fun _ => hw'.imp_right And.right))
  apply S.add_mem
  · apply S.zsmul_mem
    unfold tile
    split
    · exact hiQ
    · rename_i he
      exact S.sub_mem (S.sub_mem (hQ _ _ (OK.test_pair he hz hw (fun _ => rfl))) hiQ) hjQ
  · split
    · rename_i hd
      unfold tail
      let q : ℚ := if i = j then frac r / 2 else frac r
      have hz' : OK t J W i.color i q := OK.ratCast hi hd.1 _
      have ht : t ≠ false := by
        intro he
        have := hd.1
        simp [he] at this
      refine S.sub_mem (S.sub_mem (hQ _ _ ?_) (hQ _ _ (hz'.test (fun e => (ht e).elim)))) hjQ
      by_cases he : i = j
      · subst j
        have hw1 := hw'.resolve_right (fun h => h.1 rfl)
        rw [hw1]
        exact test_diag hi hd.1 q
      · exact OK.test_pair he hz' hw (fun e => (ht e).elim)
    · exact S.zero_mem

lemma pattern_mem (S : AddSubgroup G)
    (hQ : ∀ c x, Test t J W c x → Q c x ∈ S) :
    pattern Q t J W ∈ S := by
  refine S.sum_mem fun i hi => S.sum_mem fun j hj => ?_
  unfold cell
  split
  · rename_i ha
    have hc := ha.color.symm
    refine S.add_mem (pixel_mem Q S hQ hi (OK.one hj hc) (.inl rfl) _) ?_
    split
    · rename_i he
      by_cases hw : RealMatrix W
      · rw [hw i j, pixel_zero]
        exact S.zero_mem
      · exact pixel_mem Q S hQ hi (OK.imag hj hc he.2 hw) (.inr ⟨he.1,rfl⟩) _
    · exact S.zero_mem
  · exact S.zero_mem

lemma pattern_eq_of (Q' : Color → MarkRow → G)
    (hQ : ∀ c x, Test t J W c x → Q c x = Q' c x) :
    pattern Q t J W = pattern Q' t J W := by
  let F := AddMonoidHom.fst G G
  let G' := AddMonoidHom.snd G G
  let S : AddSubgroup (G × G) := (F-G').ker
  let Q'' := fun c x => (Q c x, Q' c x)
  have h : pattern Q'' t J W ∈ S := by
    apply pattern_mem
    intro c x hx
    exact sub_eq_zero.mpr (hQ c x hx)
  change F (pattern Q'' t J W) - G' (pattern Q'' t J W) = 0 at h
  rw [map_pattern, map_pattern] at h
  exact sub_eq_zero.mp h

section scope

variable (I : Scope) (hz : ∀ c, Q c 0 = 0)
  (hQ : ∀ c x y, (∀ k ∈ I, x k = y k) → Q c x = Q c y)
include hz hQ

private lemma cell_vanish (t : Bool) (i j : Axis) (z : ℂ) (h : i ∉ I ∨ j ∉ I) :
    cell Q t i j z = 0 := by
  have h0 (k : Axis) (hk : k ∉ I) (a : ℂ) :
      Q i.color (single k a) = 0 := by
    rw [← hz i.color]
    exact hQ _ _ _ fun l hl => Finsupp.single_eq_of_ne (fun e => hk (e ▸ hl))
  have hpol (r w : ℂ) :
      polar (Q i.color) (single i r) (single j w) = 0 := by
    rcases h with hi | hj
    · rw [polar, h0 i hi, sub_zero, sub_eq_zero]
      refine hQ _ _ _ fun k hk => ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun e : k = i => hi (e ▸ hk)), zero_add]
    · rw [polar, h0 j hj, sub_zero, sub_eq_zero]
      refine hQ _ _ _ fun k hk => ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (a := j) (fun e : k = j => hj (e ▸ hk)), add_zero]
  have htile (w : ℂ) : tile Q i j w = 0 := by
    unfold tile
    split
    · rename_i e
      subst j
      exact h0 i (or_self_iff.mp h) _
    · exact hpol ..
  simp [cell, pixel, htile, tail, hpol]

lemma pattern_scope (t : Bool) (hw : W.In J) :
    pattern Q t J W = pattern Q t I W := by
  let f := fun ij : Axis × Axis => cell Q t ij.1 ij.2 (W ij.1 ij.2)
  have hs (K : Scope) :
      pattern Q t K W = ∑ ij ∈ K ×ˢ K, f ij :=
    (Finset.sum_product _ _ f).symm
  rw [hs, hs]
  calc
    _ = ∑ ij ∈ J ×ˢ J ∪ I ×ˢ I, f ij := by
      refine Finset.sum_subset Finset.subset_union_left ?_
      rintro ⟨i,j⟩ _ h
      have e : W i j = 0 := by
        by_cases hi : i ∈ J
        · exact hw.2 (fun hj => h (Finset.mem_product.mpr ⟨hi,hj⟩))
        exact hw.1 hi
      simp [f, e, cell_zero]
    _ = _ := by
      symm
      refine Finset.sum_subset Finset.subset_union_right ?_
      rintro ⟨i,j⟩ _ h
      refine cell_vanish Q I hz hQ _ _ _ _ ?_
      exact not_and_or.mp (mt Finset.mem_product.mpr h)

end scope

end OAI.NumberTheory.BSD.AG.Grade
