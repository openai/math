module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Corollaries
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal.IdealPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealDepth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Place from a ray of ideals

Paper 2 `fc:O10:infinity`, general lemmas.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory
open scoped Ac ENNReal

variable {R : Arith}

lemma IdealLaw.place [LinesInvertible R] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {I : (X → ℝ) → R.Ideal} (l : IdealLaw μ I)
    {f} (hf : InCone μ f) (m : ∫ x, f x ∂μ = 1) :
    ∃ v : R.Place, v.weight = 1 ∧
      ∀ s : ℝ, 0 ≤ s → v.path (-s) = (I (s • f)).form := by
  refine Ideal.place (fun s => I (s • f)) one_pos ?_ ?_ ?_
  · simp [l.zero]
  · intro a ha
    rw [l.mass (hf.smul ha)]
    simp only [Pi.smul_apply]
    rw [integral_smul, m, smul_eq_mul]
  · intro a b ha hb
    rw [add_smul, l.add (hf.smul ha) (hf.smul hb)]

lemma Place.window_of_path (v : R.Place) (I : R.Ideal) {a b : ℝ} (h : a ≤ b)
    (s : v.path (-(b-a)) = I.form) :
    v.window a b = (I.act (v.lineBundle b).obj).quot := by
  have E : I.form +ᵥ (v.lineBundle b).form = (v.lineBundle a).form := by
    rw [v.form_lineBundle, v.form_lineBundle, ← s, Form.vadd_def, ← v.path_add]
    congr 1; ring
  have j := (v.lineBundle a).push_shadow le_rfl (v.lineBundle b) (.refl _)
    (v.step a b) (v.map_step h)
  rw [Bundle.shadow_self, Mor.push_top, Form.reframe_refl] at j
  rw [window, relation, ite_eq_left h, Ideal.act_shadow, E, j]

lemma Place.Eval.loss_of_path [TraceKit R] {v : R.Place} (e : v.Eval) (I : R.Ideal)
    {s : ℝ} (hs : 0 ≤ s) (h : v.path (-s) = I.form) :
    e.loss I.quot = ENNReal.ofReal s := by
  have r : (v.lineBundle s).rank = 1 := R.rank_unit
  have p : e.loss (v.window 0 s) = e.loss I.quot := by
    rw [v.window_of_path I hs (by rwa [sub_zero])]
    simp [Place.Eval.loss, Ideal.trace_act, r]
  rw [← p, e.loss_eq_len (v.isLocal_window ..), e.len_window, width, sub_zero, max_eq_left hs]

lemma Place.coprime_of_path [TotalKit R] (v w : R.Place)
    (h : ∀ s : ℝ, 0 ≤ s → ∃ I : R.Ideal, v.path (-s) = I.form ∧ w.total I.quot = 0) :
    v.Coprime w := by
  intro a b c d
  change IsZeroA (w.reduce c d (v.window a b))
  apply (R.deg_eq_zero).mp
  refine le_antisymm ((w.deg_reduce_le c d (v.window a b)).trans ?_) (R.deg_nonneg _)
  have k := w.isBoundedSize_total
  rcases le_total a b with p|p
  · obtain ⟨I,hI,e⟩ := h _ (sub_nonneg.mpr p)
    rw [v.window_of_path I p hI, k.toIsTorsionSize.ideal_act, e, mul_zero]
  exact (k.le_deg _).trans_eq (R.deg_eq_zero_of (v.window_isZero p))

lemma Place.total_of_path [TotalKit R] (v : R.Place) (I : R.Ideal)
    {s : ℝ} (hs : 0 ≤ s) (h : v.path (-s) = I.form) :
    v.total I.quot = R.deg I.quot := by
  have p := v.total_eq_deg (v.isLocal_window 0 s)
  rw [v.window_of_path I hs (by rwa [sub_zero]),
    v.isBoundedSize_total.toIsTorsionSize.ideal_act,
    isBoundedSize_deg.toIsTorsionSize.ideal_act,
    show (v.lineBundle s).rank = 1 from R.rank_unit, one_mul, one_mul] at p
  exact p

lemma Place.total_of_ideal_le [TotalKit R] (v : R.Place) {I J : R.Ideal} (h : I ≤ J)
    (e : v.total I.quot = R.deg I.quot) :
    v.total J.quot = R.deg J.quot := by
  have k := isBoundedSize_residual (v := fun _ : Unit => v)
    (fun _ _ ne => (ne (Subsingleton.elim ..)).elim)
  have p := k.toIsTorsionSize.ideal_le h
  simp [residual, tsum_fintype, e] at p
  exact (v.isBoundedSize_total.le_deg _).antisymm p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
