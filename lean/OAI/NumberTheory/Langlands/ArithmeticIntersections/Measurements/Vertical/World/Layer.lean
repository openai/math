module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Model
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost

/-!
# Local layer grade at zero time

Work with the spectral model of a stage. Read a grade threshold on
a cell about a frequency. As a predicate on thresholds this determines
the profile. No properness assumption.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Assembly.Model _root_.MeasureTheory Filter

variable [Engine] {p : ℕ} [Fact p.Prime] {N L : Type}
variable [Nontrivial N] [Finite L] {D : Stage p N (.fixed L)}
variable {u v w : World D} {a : Apt N} {c d : Cell Plane}
variable {x y : D.model.A w 0} {q : Plane} {b b' : ℝ}

/-- Grade at a frequency. -/
def Layer (a : Apt N) (x : D.model.A w 0) (q : Plane) (b : ℝ) : Prop :=
  ∀ d < b, ∃ c : Cell Plane, q ∈ c ∧ Grade ((D.model.cuts w 0 a).proj c x) d

lemma layer_of_grade (hx : Grade x b) : Layer a x q b :=
  fun _ hd => ⟨⊤,Cell.mem_top q,by rw [CellCuts.proj_top]; exact hx.mono hd.le⟩

lemma layer_zero : Layer (w := w) a 0 q b := layer_of_grade grade_zero

lemma grade_proj (hx : Grade x b) : Grade ((D.model.cuts w 0 a).proj c x) b :=
  hx.of_norm_le (SpectrumLaw.norm_proj_le ..)

lemma grade_piece (hx : Grade ((D.model.cuts w 0 a).proj c x) b)
    (h : d ≤ c) : Grade ((D.model.cuts w 0 a).proj d x) b := by
  rw [← inf_eq_left.mpr h,← CellCuts.proj_proj]
  exact grade_proj hx

lemma Layer.proj (h : Layer a x q b) : Layer a ((D.model.cuts w 0 a).proj c x) q b := by
  intro d hd
  obtain ⟨e,hq,he⟩ := h d hd
  refine ⟨e,hq,?_⟩
  rw [CellCuts.proj_comm]
  exact grade_proj he

lemma layer_proj_iff (hq : q ∈ c) :
    Layer a ((D.model.cuts w 0 a).proj c x) q b ↔ Layer a x q b := by
  refine ⟨fun h d hd => ?_, Layer.proj⟩
  obtain ⟨e,he,h⟩ := h d hd
  rw [CellCuts.proj_proj] at h
  exact ⟨e ⊓ c,⟨he,hq⟩,h⟩

lemma Layer.mono (h : Layer a x q b) (hb : b' ≤ b) : Layer a x q b' :=
  fun _ hd => h _ (hd.trans_le hb)

lemma Layer.max (h : Layer a x q b) (k : Layer a x q b') : Layer a x q (max b b') :=
  fun _ hd => (lt_max_iff.mp hd).elim (h _) (k _)

lemma layer_iSup {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (h : ∀ i, Layer a x q (f i)) : Layer a x q (⨆ i, f i) := by
  intro d hd
  obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup hd
  exact h i d hi

lemma Layer.neg (h : Layer a x q b) : Layer a (-x) q b := by
  simpa only [Layer, map_neg, grade_neg]

lemma Layer.add (h : Layer a x q b) (k : Layer a y q b) : Layer a (x+y) q b := by
  intro d hd
  obtain ⟨c,hc,h⟩ := h d hd
  obtain ⟨e,he,k⟩ := k d hd
  refine ⟨c ⊓ e,⟨hc,he⟩,?_⟩
  rw [map_add]
  exact (grade_piece h inf_le_left).add (grade_piece k inf_le_right)

lemma Layer.sub (h : Layer a x q b) (k : Layer a y q b) : Layer a (x-y) q b := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma layer_sum {ι : Type*} {s : Finset ι} {f : ι → D.model.A w 0}
    (h : ∀ i ∈ s, Layer a (f i) q b) : Layer a (∑ i ∈ s, f i) q b :=
  s.sum_induction f (Layer a · q b) (fun _ _ => Layer.add) layer_zero h

lemma Layer.map (h : Layer a x q b) (hle : w ≤ v) : Layer a (D.model.map hle x) q b := by
  intro d hd
  obtain ⟨c,hc,h⟩ := h d hd
  refine ⟨c,hc,?_⟩
  rw [← Good.map_cuts]
  exact h.of_norm_le (Good.norm_map_le ..)

lemma layer_map_free (hf : w.Free v) : Layer a (D.model.map hf.le x) q b ↔ Layer a x q b := by
  simp only [Layer, Grade, ← Good.map_cuts, Good.norm_map_free (M := D.model) hf]

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
