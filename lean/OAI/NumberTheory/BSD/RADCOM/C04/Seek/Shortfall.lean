module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Stage
public import OAI.NumberTheory.HeckeWeil.AR.GapSum

/-! # Shortfall: negative deviation after restricting a flag -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Set

variable {L : Type*} [RankLat L] (U : L) (f : F L)

/-- Integrated deficit below a threshold. -/
def shortfall (x : ℝ) : ℝ := gap (anchor x) (restr U f)

lemma shortfall_nonneg (x : ℝ) : 0 ≤ shortfall U f x := gap_nonneg ..

lemma shortfall_mono : Monotone (shortfall U f) :=
  fun _ _ h => gap_mono (anchor_mono h) le_rfl

lemma shortfall_shift {x y} (h : x ≤ y) :
    shortfall U f y ≤ shortfall U f x + len U * (y-x) := by
  rw [add_comm]
  apply (gap_triangle _ (anchor x) _).trans_eq
  rw [gap_of_ge (anchor_mono h), len_anchor, len_anchor, rate_F, mul_sub]
  rfl

lemma gap_top_restr (t : ℝ) :
    gap ⊤ (cut (restr U f) t) = gap U (cut f t) := by
  rw [gap_of_ge le_top, cut_restr, gap_eq]
  rfl

private lemma shortfall_aux (x : ℝ) :
    EqOn (fun t => gap (cut (anchor x) t) (cut (restr U f) t))
      (fun t => gap U (cut f t)) (Iic x) := by
  intro t ht
  dsimp only
  rw [cut_anchor, ite_eq_left (show t ≤ x from ht), gap_top_restr]

lemma shortfall_int (x : ℝ) :
    IntegrableOn (fun t => gap U (cut f t)) (Iic x) :=
  (integrable_gap_cut (anchor x) (restr U f)).integrableOn.congr_fun
    (shortfall_aux U f x) measurableSet_Iic

lemma shortfall_eq (x : ℝ) :
    shortfall U f x = ∫ t in Iic x, gap U (cut f t) := by
  rw [shortfall, ← integral_gap_cut,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic x)]
  · exact setIntegral_congr_fun measurableSet_Iic (shortfall_aux U f x)
  · intro t ht
    rw [cut_anchor, ite_eq_right (show ¬ t ≤ x from ht), gap_of_le bot_le]

lemma shortfall_sup {ι : Type*} (s : Finset ι) (r : ι → L) (x : ℝ) :
    shortfall (s.sup r) f x ≤ ∑ i ∈ s, shortfall (r i) f x := by
  simp_rw [shortfall_eq]
  rw [← integral_finsetSum s (fun i _ => shortfall_int (r i) f x)]
  exact integral_mono (shortfall_int ..)
    (integrable_finsetSum s fun i _ => shortfall_int (r i) f x)
    (fun _ => gap_sup_sum ..)

lemma shortfall_sub {U V : L} (h : U ≤ V) (x : ℝ) :
    shortfall U f x ≤ shortfall V f x := by
  rw [shortfall_eq, shortfall_eq]
  exact integral_mono (shortfall_int ..) (shortfall_int ..) (fun _ => gap_mono h le_rfl)

lemma shortfall_integral_le {l r} (lr : l ≤ r) :
    (∫ t in l..r, gap U (cut f t)) ≤ shortfall U f r := by
  rw [intervalIntegral.integral_of_le lr, shortfall_eq]
  exact setIntegral_mono_set (shortfall_int ..)
    (Filter.Eventually.of_forall fun _ => gap_nonneg ..)
    (Filter.Eventually.of_forall fun _ ht => ht.2)

lemma gap_integral_compare (g : F L) {l r} (lr : l ≤ r) :
    (∫ t in l..r, gap U (cut g t)) ≤
      (∫ t in l..r, gap U (cut f t)) + gap (restr U f) (restr U g) := by
  rw [intervalIntegral.integral_of_le lr, intervalIntegral.integral_of_le lr,
    ← integral_gap_cut (restr U f) (restr U g)]
  have i : Integrable (fun t => gap (cut (restr U f) t) (cut (restr U g) t)) :=
    integrable_gap_cut (restr U f) (restr U g)
  have int (a : F L) : IntegrableOn (fun t => gap U (cut a t)) (Ioc l r) :=
    (shortfall_int U a r).mono_set Ioc_subset_Iic_self
  apply le_trans _ (add_le_add le_rfl (setIntegral_le_integral (s := Ioc l r) i
    (Filter.Eventually.of_forall fun _ => gap_nonneg ..)))
  rw [← integral_add (int f) i.integrableOn]
  refine integral_mono (int g) ((int f).add i.integrableOn) ?_
  intro t
  simp only [← gap_top_restr U]
  exact gap_triangle ..

end OAI.NumberTheory.BSD.RADCOM.Find
