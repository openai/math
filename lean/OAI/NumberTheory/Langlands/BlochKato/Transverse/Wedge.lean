module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Bands

/-! Thickness of a radial strip along a mesh polygon -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

variable {m : Mesh}

def InWedge (P : Curve m) (t x y : ℝ) :=
  0 < x ∧ 0 < y ∧ ∀ j : m.Index, t * P.eval j.val < x + j.val*y

private lemma edge (P : Curve m) (i : m.Index) {s : ℝ} (le : s ≤ i.val)
    (adj : ∀ j : m.Index, j < i → j.val ≤ s) :
    P.eval i.val - P.eval s = stop P i * (i.val - s) := by
  rw [Curve.eval, Curve.eval, ← Finset.sum_sub_distrib, stop, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases le_or_gt i j with h|h
  · have v : i.val ≤ j.val := h
    rw [min_eq_right v, min_eq_right (le.trans v), ite_eq_left h, mul_sub]
  · rw [min_eq_left ((adj j h).trans le), min_eq_left (adj j h),
      ite_eq_right h.not_ge, sub_self, zero_mul]

private lemma above (P : Curve m) (i : m.Index) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃u t x y⦄, InWedge P t x y →
      x+i.val*y < t * P.eval i.val + u → y < t * stop P i + c * u := by
  obtain ⟨s,lt,adj,test⟩ : ∃ s, s < i.val ∧ (∀ j : m.Index, j < i → j.val ≤ s) ∧
      ∀ ⦃t x y⦄, InWedge P t x y → t * P.eval s < x + s*y := by
    let d := Finset.univ.filter (· < i)
    by_cases hd : d.Nonempty
    · exact ⟨(d.max' hd).val, (Finset.mem_filter.mp (d.max'_mem hd)).2,
        fun j h => d.le_max' j (by simpa [d] using h), fun _ _ _ h => h.2.2 _⟩
    · have val : P.eval 0 = 0 := Finset.sum_eq_zero fun j _ => by rw [min_eq_right j.pos.le,mul_zero]
      exact ⟨0,i.pos, fun j h => (hd ⟨j,by simpa [d] using h⟩).elim,
        fun _ _ _ h => by simpa [val] using h.1⟩
  have pos := sub_pos.mpr lt
  refine ⟨_,inv_pos.mpr pos,?_⟩
  intro u t x y h hu
  rw [inv_mul_eq_div, ← sub_lt_iff_lt_add',lt_div_iff₀ pos]
  linarith only [hu,test h,congrArg (t * ·) (edge P i lt.le adj)]

private lemma below (P : Curve m) (i : m.Index) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ⦃u t x y⦄, InWedge P t x y →
      x+i.val*y < t * P.eval i.val + u → t * start P i - c * u < y := by
  let d := Finset.univ.filter (i < ·)
  by_cases hd : d.Nonempty
  · let j := d.min' hd
    have h : i < j := (Finset.mem_filter.mp (d.min'_mem hd)).2
    have v : i.val < j.val := h
    have adj (k) : i < k ↔ j ≤ k := ⟨fun w => d.min'_le _ (by simpa [d] using w),h.trans_le⟩
    have eq : stop P j = start P i := Finset.sum_congr rfl fun k _ => by simp only [adj]
    have e := edge P j v.le fun k w => le_of_not_gt (show ¬ i < k from mt (adj k).mp w.not_ge)
    rw [eq] at e
    have pos := sub_pos.mpr v
    refine ⟨_,(inv_pos.mpr pos).le,?_⟩
    intro u t x y hh hu
    rw [inv_mul_eq_div, sub_lt_comm, lt_div_iff₀ pos]
    linarith only [hu,hh.2.2 j,congrArg (t * ·) e]
  have v : start P i = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hd ⟨j,by simpa [d] using h⟩
  exact ⟨0,le_rfl,fun _ _ _ _ h _ => by simpa [v] using h.2.1⟩

lemma wedge (P : Curve m) (i : m.Index) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃u t x y δ⦄, InWedge P t x y →
      InWedge P t (x-i.val*δ) (y+δ) →
      x+i.val*y < t * P.eval i.val + u → δ < t * P.curv i + c * u := by
  obtain ⟨c,hc,l⟩ := below P i
  obtain ⟨d,hd,r⟩ := above P i
  refine ⟨c+d,by positivity,?_⟩
  intro u t x y δ h h' hu
  rw [← band_length]
  linarith only [l h hu, r (u := u) h' (by linarith)]
