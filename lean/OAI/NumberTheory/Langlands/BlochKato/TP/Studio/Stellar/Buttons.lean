module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

/-!
# Small flat marker twists
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

namespace Stellar

variable {I : Batch} {W : HB I}

structure Gauge (W : HB I) : Prop where
  one : 1 ≤ W
  laid : Laid I.all W

structure Length (W b : HB I) : Prop where
  nonneg : 0 ≤ b
  laid : Laid I.all b
  small : b ≪ₙ W

lemma Length.add {a b : HB I} (ha : Length W a) (hb : Length W b) :
    Length W (a+b) :=
  ⟨add_nonneg ha.nonneg hb.nonneg, ha.laid.add hb.laid, ha.small.add_left hb.small⟩

lemma Gauge.nonneg (h : Gauge W) : 0 ≤ W := zero_le_one.trans h.one

lemma Gauge.zero (h : Gauge W) : Length W 0 := ⟨le_rfl, .zero, .of_le h.nonneg h.nonneg⟩

lemma Gauge.bound (h : Gauge W) {t : HB I} (ht : t ≪ₙ W) : ∃ a, Length W a ∧ t ≤ a := by
  obtain ⟨n, hn⟩ := ht.nat_bound
  refine ⟨_, ?_, hn⟩
  clear hn
  induction n with
  | zero => simpa using h.zero
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ih.add ⟨h.nonneg, h.laid, Nano.of_le le_rfl h.nonneg⟩

lemma Length.abs {a : HB I} (ha : Length W a) : |a| ≪ₙ W := by
  rw [abs_of_nonneg ha.nonneg]
  exact ha.small

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A simple-axis twist at a fixed rational place. -/
def button (x : ℕ) (v : Place ℚ) (a : HB I) : HD I K :=
  mark x (HP.tag (fun _ _ => v) a)

variable {x y z i : ℕ} {v : Place ℚ} {a : HB I}
variable {p : Panel K} {s : Finset ℕ} {d : HD I K}

lemma button_zero : (button x v 0 : HD I K) = 0 := by
  rw [button, HP.tag_zero, map_zero]

lemma button_add {b : HB I} : button x v (a+b) = button x v a + (button x v b : HD I K) := by
  simp only [button, HP.tag_add, map_add]

lemma button_stamp : (button x v a : HD I K) = mark x (HP.stamp {v} a) := by
  simp [button, HP.stamp]

lemma tag_laid (h : Laid I.all a) :
    Laid I.all (HP.tag (fun _ _ => v) a : HP I K) := by
  ultra [h] with n h i j e
  rw [h i j e]

lemma Length.button_laid (h : Length W a) :
    Laid I.all (button x v a : HD I K) :=
  Laid.mark (tag_laid h.laid) x

lemma Length.button_nonneg (h : Length W a) : 0 ≤ (button x v a : HD I K) :=
  mark_nonneg.mpr (HP.tag_nonneg _ h.nonneg)

lemma width_button :
    (p.bed I).w (d + button x v a) x = (p.bed I).w d x + a := by
  rw [Bed.w_add, button, Bed.shift_mark, Finsupp.single_eq_same]
  exact congrArg (_ + ·) (HP.width_tag ..)

lemma width_else (h : i ≠ x) :
    (p.bed I).w (d + button x v a) i = (p.bed I).w d i := by
  rw [Bed.w_add, button, Bed.shift_mark, Finsupp.single_eq_of_ne h, add_zero]

lemma laid_width (h : Angle p x y W s d) (i) :
    Laid I.all ((p.bed I).w d i) :=
  h.laid.image (fun v => (p.P.bed p.b).w v i) ((draw d).w p.P p.b i)

lemma adjust (h : Angle p x y W s d) (hz : z ∈ insert x s) (hy : y ≠ z)
    (hl : Laid I.all a) (ha : |a| ≪ₙ W) :
    Angle p x y W s (d + button z v a) :=
  h.adjust_axis hy hz (tag_laid hl) (by rwa [HP.width_tag])

lemma Length.center (ha : Length W a) (hxy : x ≠ y) (h : Angle p x y W s d) :
    Angle p x y W s (d + button x v a) :=
  adjust h (Finset.mem_insert_self ..) hxy.symm ha.laid ha.abs

lemma setWidth (v : Place ℚ) (hw : Gauge W) (h : Angle p x y W s d)
    (hz : z ∈ insert x s) (hy : y ≠ z) {t : HB I} (ht : Length W t) :
    ∃ d' a b, Angle p x y W s d' ∧ (p.bed I).w d' z = t ∧
      Length W a ∧ Length W b ∧ d + button z v a = d' + button z v b := by
  let f := t - (p.bed I).w d z
  have hf : |f| ≪ₙ W := ht.abs.sub_abs (h.bound z)
  have hl := ht.laid.sub (laid_width h z)
  obtain ⟨b, hb, hle⟩ := hw.bound hf.neg
  refine ⟨d + button z v f, f+b, b, adjust h hz hy hl hf, ?_,
    ⟨neg_le_iff_add_nonneg'.mp hle, hl.add hb.laid, hf.pos.add_left hb.small⟩, hb, ?_⟩
  · rw [width_button]; exact add_sub_cancel _ _
  · rw [button_add, add_assoc]

def High (p : Panel K) (x : ℕ) (s : Finset ℕ) (t : HB I) (d : HD I K) : Prop :=
  ∀ i ∈ insert x s, t ≤ (p.bed I).w d i

lemma High.mono {t u : HB I} (h : High p x s t d) (hle : u ≤ t) :
    High p x s u d :=
  fun i hi => hle.trans (h i hi)

lemma High.vertex {t : HB I} (h : High p x s t d) (ht : 0 ≤ t)
    (ha : Angle p x y W s d) : Angle p x y W ∅ d := by
  refine ⟨ha.laid, ha.unary, ha.cool, ha.bound, ?_⟩
  intro i hx hy _
  by_cases hi : i ∈ s
  · exact ht.trans (h i (Finset.mem_insert_of_mem hi))
  exact ha.watch hx hy hi

lemma High.root {t : HB I} (h : High p x s t d) : t ≤ (p.bed I).w d x :=
  h _ (Finset.mem_insert_self ..)

end Stellar

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
