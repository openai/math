module

public import OAI.NumberTheory.Langlands.BlochKato.CurveBasic

/-!
# Row bands of a concave mesh curve

For a polygon with facets x+s*y = P(s), the s-facet is active
when y is in a band. The bands laid end to end (largest s first)
have lengths given by the curvatures.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

variable {m : Mesh} (P : Curve m)

def extent := ∑ i, P.curv i

def start (i) := ∑ j, if i < j then P.curv j else 0

def stop (i) := ∑ j, if i ≤ j then P.curv j else 0

lemma band_length (i) : stop P i - start P i = P.curv i := by
  rw [stop,start, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    simp [le_iff_lt_or_eq,hne.symm]
  · simp

/-- Mesh second moment. -/
lemma bands_moment :
    (∑ i, P.curv i * (i.val * (start P i + stop P i))) = ‖P‖^2 := by
  rw [← P.pair_self, Curve.pair]
  simp only [start, stop, Curve.eval, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_or_ge j i with h|h
  · rw [ite_eq_left h, ite_eq_right h.not_ge, min_eq_left (show j.val ≤ i.val from h.le)]
    ring
  rw [ite_eq_right h.not_gt, ite_eq_left h, min_eq_right (show i.val ≤ j.val from h)]; ring

variable {P} (h : 0 ≤ P.curv)
include h

lemma start_nonneg (i) : 0 ≤ start P i :=
  Finset.sum_nonneg fun j _ => by split <;> [exact h j; exact le_rfl]

lemma start_le_stop (i) : start P i ≤ stop P i :=
  sub_nonneg.mp ((h i).trans_eq (band_length P i).symm)

lemma extent_nonneg : 0 ≤ extent P := Finset.sum_nonneg (fun i _ => h i)

lemma extent_support (s) : P.eval s ≤ s * extent P := by
  rw [extent, mul_comm, Finset.sum_mul, Curve.eval]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right ..) (h i)

/-- Facet control via supporting slopes. -/
lemma band_support (i) {v} (hva : start P i ≤ v) (hvb : v ≤ stop P i) (s : ℝ) :
    P.eval s ≤ P.eval i.val - i.val*v + s*v := by
  suffices P.eval s - P.eval i.val ≤ v * (s-i.val) by linarith only [this]
  rw [Curve.eval, Curve.eval, ← Finset.sum_sub_distrib]
  have aux (p : m.Index → Prop) [DecidablePred p]
      (ha : ∀ j, p j → i ≤ j) (hb : ∀ j, ¬p j → j ≤ i)
      (hle : (∑ j, if p j then P.curv j else 0) * (s-i.val) ≤ v * (s-i.val)) :
      (∑ j, (P.curv j * min j.val s - P.curv j * min j.val i.val)) ≤ v * (s-i.val) := by
    refine le_trans ?_ hle
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_sub]
    split
    · rename_i hp
      rw [min_eq_right (show i.val ≤ j.val from ha _ hp)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_right ..) _) (h j)
    · rename_i hp
      rw [min_eq_left (show j.val ≤ i.val from hb _ hp), zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (h j) (sub_nonpos.mpr (min_le_left ..))
  rcases le_total i.val s with le|le
  · exact aux (i < ·) (fun _ h => h.le) (fun _ => le_of_not_gt)
      (mul_le_mul_of_nonneg_right hva (sub_nonneg.mpr le))
  · exact aux (i ≤ ·) (fun _ => id) (fun _ => le_of_not_ge)
      (mul_le_mul_of_nonpos_right hvb (sub_nonpos.mpr le))

lemma band_nonneg (i) {v} (hva : start P i ≤ v) (hvb : v ≤ stop P i) :
    0 ≤ P.eval i.val - i.val*v := by
  have e : P.eval 0 = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [min_eq_right j.pos.le,mul_zero])
  simpa [e] using band_support h i hva hvb 0

/-- Telescope intervals along the bands. -/
lemma bands_chain {A : Type*} [AddCommMonoid A] (f : ℝ → ℝ → A) (hzero : f 0 0 = 0)
    (hadd : ∀ a b, 0 ≤ a → a ≤ b → f 0 b = f 0 a + f a b) :
    f 0 (extent P) = ∑ i, f (start P i) (stop P i) := by
  suffices ∀ s : Finset m.Index, (∀ i ∈ s, ∀ j, i < j → j ∈ s) →
      f 0 (∑ i ∈ s, P.curv i) = ∑ i ∈ s, f (start P i) (stop P i) from
    this _ (by simp)
  intro s
  induction s using Finset.induction_on_min with
  | empty => simp [hzero]
  | insert i s hlo ih =>
    intro hu
    have hi : i ∉ s := fun hi => lt_irrefl _ (hlo _ hi)
    have eq (j) : j ∈ s ↔ i < j :=
      ⟨hlo j, fun h =>
        (Finset.mem_insert.mp (hu i (Finset.mem_insert_self ..) j h)).resolve_left h.ne'⟩
    have hs : ∑ j ∈ s, P.curv j = start P i := by
      rw [start, ← Finset.sum_filter, show Finset.univ.filter (i < ·) = s by ext; simp [eq]]
    specialize ih (fun j hj k hjk => (eq k).mpr ((hlo j hj).trans hjk))
    rw [Finset.sum_insert hi, hs, ← band_length, sub_add_cancel, Finset.sum_insert hi, ← ih,
      hs, hadd _ _ (start_nonneg h i) (start_le_stop h i), add_comm]

end OAI.NumberTheory.Langlands.BlochKato.Transverse
